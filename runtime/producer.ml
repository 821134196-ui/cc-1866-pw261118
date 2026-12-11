(* -*- coding: utf-8 -*-
   producer.ml — 生产者实现（OCaml 侧算法，结论仍须经 Coq 核验器复核）。

   内存：节点邻接表与计数用哈希表，10 万条边规模下远低于 160 MiB；
   核验路径全部走抽取的 AVL 有限映射/集合（见 Checker.verify_*）。 *)

open Model
open Checker

(** 合并两份清单：约束与边原样拼接，不删除任何一项。 *)
let merge_manifest (m1 : manifest) (m2 : manifest) : manifest =
  { pins = m1.pins @ m2.pins;
    edges = m1.edges @ m2.edges }

(** 检出互斥版本：两条约束同名且区间不相交。
    在完整合并清单上扫描（含同批次内部），绝不因来源不同而漏检。
    origin 按该约束来自清单1(0) 还是清单2(1) 标注，便于独立追溯，
    但核验不依赖该标注。 *)
let detect_conflict (m1 : manifest) (m2 : manifest) : conflict_cert option =
  let merged = merge_manifest m1 m2 in
  let origin_of (p : pin) : int =
    if Stdlib.List.mem p m1.pins then 0 else 1 in
  let rec scan_pair (p : pin) (rest : pin list) : conflict_cert option =
    match rest with
    | [] -> None
    | q :: qs ->
      if q.target = p.target && not (Model.overlap p.rng q.rng) then
        Some { cf_p1 = p; cf_p2 = q;
               cf_origin1 = origin_of p; cf_origin2 = origin_of q }
      else scan_pair p qs in
  let rec scan (ps : pin list) : conflict_cert option =
    match ps with
    | [] -> None
    | p :: rest ->
      begin
        match scan_pair p rest with
        | Some c -> Some c
        | None -> scan rest
      end in
  scan merged.pins

(* ------------------------------------------------------------------ *)
(* 图工具：节点全集、邻接表、Kahn、环见证                              *)
(* ------------------------------------------------------------------ *)

type graph =
  { nodes : int list;
    dependents : (int, int list) Hashtbl.t;  (* v -> 依赖 v 的套件 u 列表 *)
    prereqs : (int, int list) Hashtbl.t;     (* u -> u 依赖的套件 v 列表 *)
    indeg : (int, int) Hashtbl.t }           (* u -> 尚未满足的前置数 *)

let build_graph (edges : (int * int) list) : graph =
  let node_set : (int, unit) Hashtbl.t = Hashtbl.create 256 in
  let dependents : (int, int list) Hashtbl.t = Hashtbl.create 256 in
  let prereqs : (int, int list) Hashtbl.t = Hashtbl.create 256 in
  let indeg : (int, int) Hashtbl.t = Hashtbl.create 256 in
  let touch n =
    if not (Hashtbl.mem node_set n) then begin
      Hashtbl.add node_set n ();
      Hashtbl.add dependents n [];
      Hashtbl.add prereqs n [];
      Hashtbl.add indeg n 0
    end in
  Stdlib.List.iter
    (fun (u, v) ->
       touch u; touch v;
       Hashtbl.replace indeg u (Hashtbl.find indeg u + 1);
       Hashtbl.replace dependents v (u :: Hashtbl.find dependents v);
       Hashtbl.replace prereqs u (v :: Hashtbl.find prereqs u))
    edges;
  { nodes = Stdlib.List.sort compare (Stdlib.List.of_seq (Hashtbl.to_seq_keys node_set));
    dependents; prereqs; indeg }

(** 清单中出现的全部套件：边端点 + 约束的请求方与被钉版方。 *)
let manifest_nodes (m : manifest) : int list =
  Stdlib.List.sort_uniq compare
    (Stdlib.List.concat
       [ Stdlib.List.map (fun p -> p.requester) m.pins;
         Stdlib.List.map (fun p -> p.target) m.pins;
         Stdlib.List.concat_map (fun (u, v) -> [u; v]) m.edges ])

(** 构图并把无边的孤立套件（仅出现在约束中的套件）补为零入度节点，
    使拓扑顺序覆盖成功证书要求的全部套件。 *)
let build_manifest_graph (m : manifest) : graph =
  let g = build_graph m.edges in
  Stdlib.List.iter
    (fun n ->
       if not (Hashtbl.mem g.indeg n) then begin
         Hashtbl.add g.dependents n [];
         Hashtbl.add g.prereqs n [];
         Hashtbl.add g.indeg n 0
       end)
    (manifest_nodes m);
  { g with
    nodes = Stdlib.List.sort compare
        (Stdlib.List.of_seq (Hashtbl.to_seq_keys g.indeg)) }

(** Kahn 拓扑排序。边 (u,v) 表示 u 依赖 v，因此 v 先输出。
    返回 (已输出顺序, 残留节点列表)；残留非空即存在环。 *)
let kahn (g : graph) : int list * int list =
  let indeg = Hashtbl.copy g.indeg in
  let queue = Queue.create () in
  Stdlib.List.iter (fun n -> if Hashtbl.find indeg n = 0 then Queue.add n queue) g.nodes;
  let order = ref [] in
  while not (Queue.is_empty queue) do
    let v = Queue.take queue in
    order := v :: !order;
    Stdlib.List.iter
      (fun u ->
         let d = Hashtbl.find indeg u - 1 in
         Hashtbl.replace indeg u d;
         if d = 0 then Queue.add u queue)
      (Hashtbl.find g.dependents v)
  done;
  let emitted = Stdlib.List.rev !order in
  let remaining = Stdlib.List.filter (fun n -> Hashtbl.find indeg n > 0) g.nodes in
  emitted, remaining

(** 在残留子图中沿出边行走，提取一条简单环。
    返回 (start, rest)，满足 (start,rest[0])...(last,start) 全部为图中边。 *)
let extract_cycle (g : graph) (remaining : int list) : cycle_cert =
  let in_remaining : (int, unit) Hashtbl.t = Hashtbl.create 16 in
  Stdlib.List.iter (fun n -> Hashtbl.add in_remaining n ()) remaining;
  let start = Stdlib.List.hd remaining in
  let pos : (int, int) Hashtbl.t = Hashtbl.create 16 in
  let path = ref [] in
  let cur = ref start in
  let found = ref None in
  while Option.is_none !found do
    if Hashtbl.mem pos !cur then begin
      let i = Hashtbl.find pos !cur in
      let full = Stdlib.List.rev !path in
      let cyc = Stdlib.List.filteri (fun j _ -> j >= i) full in
      found := Some cyc
    end else begin
      Hashtbl.add pos !cur (Stdlib.List.length !path);
      path := !cur :: !path;
      (* 环内每点至少有一条指向残留集的出边 (cur, nxt) *)
      let nxt =
        Stdlib.List.find
          (fun v -> Hashtbl.mem in_remaining v)
          (Hashtbl.find g.prereqs !cur) in
      cur := nxt
    end
  done;
  match Option.get !found with
  | s :: rest -> { cyc_start = s; cyc_rest = rest }
  | [] -> assert false

let detect_cycle (m1 : manifest) (m2 : manifest) : cycle_cert option =
  let merged = merge_manifest m1 m2 in
  let g = build_graph merged.edges in
  match kahn g with
  | _, [] -> None
  | _, remaining -> Some (extract_cycle g remaining)

(* ------------------------------------------------------------------ *)
(* 版本赋值：同名约束区间求交（一维区间 Helly 性质保证全局交非空）      *)
(* ------------------------------------------------------------------ *)

let pin_targets (m : manifest) : int list =
  Stdlib.List.sort_uniq compare (Stdlib.List.map (fun p -> p.target) m.pins)

let assign_versions (m : manifest) : (int * int) list =
  let all_nodes = manifest_nodes m in
  Stdlib.List.map
    (fun n ->
       let constraints = Stdlib.List.filter (fun p -> p.target = n) m.pins in
       match constraints with
       | [] -> (n, 0)  (* 无钉版约束的套件：任意版本均可，取 0 *)
       | ps ->
         let lo = Stdlib.List.fold_left max min_int (Stdlib.List.map (fun p -> p.rng.lo) ps) in
         let hi = Stdlib.List.fold_left min max_int (Stdlib.List.map (fun p -> p.rng.hi) ps) in
         assert (lo <= hi);  (* 无冲突结论下区间交非空 *)
         (n, lo))
    all_nodes

let build_plan (m : manifest) : plan =
  let g = build_manifest_graph m in
  let order, remaining = kahn g in
  assert (remaining = []);
  { order; ver_assign = assign_versions m }

let produce (m1 : manifest) (m2 : manifest) : verdict =
  let merged = merge_manifest m1 m2 in
  match detect_conflict m1 m2 with
  | Some c -> VConflict c
  | None ->
    begin
      match detect_cycle m1 m2 with
      | Some c -> VCycle c
      | None -> VOk (build_plan merged)
    end
