(* -*- coding: utf-8 -*-
   main.ml — 命令行入口

   子命令：
     check   <m1> <m2>            合并两份清单，产出并独立核验结论
     batch   <state_dir> <m>...   逐批追加清单，展示拒绝后仍保留的可用顺序
     rss     <graph>              对大规模合成图做 RSS 基准（≤160 MiB 预算）
     selftest                     不依赖文件的内置自检测试

   所有结论都经过抽取自 Coq 的 Checker.verify_verdict 独立复核。 *)

open Model
open Checker

let print_manifest_summary (tag : string) (m : manifest) : unit =
  Printf.printf "[%s] 钉版约束 %d 条，依赖边 %d 条\n"
    tag (Stdlib.List.length m.pins) (Stdlib.List.length m.edges)

let print_verdict_result (merged : manifest) (v : verdict) : int =
  let ok = Checker.verify_verdict merged v in
  begin
    match v with
    | VOk plan ->
      Printf.printf "结论：成功（VOk），独立核验 = %s\n"
        (if ok then "通过" else "失败");
      Printf.printf "安装顺序（共 %d 个套件）：%s\n"
        (Stdlib.List.length plan.order)
        (String.concat " " (Stdlib.List.map string_of_int plan.order));
      Printf.printf "版本赋值：\n";
      Stdlib.List.iter
        (fun (n, ver) -> Printf.printf "  套件 %d -> 版本 %d\n" n ver)
        plan.ver_assign
    | VConflict c ->
      Printf.printf "结论：版本冲突（VConflict），独立核验 = %s\n"
        (if ok then "通过" else "失败");
      Printf.printf "  约束1（来源清单%d）：requester=%d target=%d 区间[%d,%d]\n"
        c.cf_origin1 c.cf_p1.requester c.cf_p1.target
        c.cf_p1.rng.lo c.cf_p1.rng.hi;
      Printf.printf "  约束2（来源清单%d）：requester=%d target=%d 区间[%d,%d]\n"
        c.cf_origin2 c.cf_p2.requester c.cf_p2.target
        c.cf_p2.rng.lo c.cf_p2.rng.hi;
      Printf.printf "  两条约束均保留在合并清单中，未删除任何一项。\n"
    | VCycle c ->
      Printf.printf "结论：依赖环（VCycle），独立核验 = %s\n"
        (if ok then "通过" else "失败");
      Printf.printf "  环见证：%s 回到 %d，全部边均在合并图中，未删除任何边。\n"
        (String.concat " -> "
           (Stdlib.List.map string_of_int (c.cyc_start :: c.cyc_rest)))
        c.cyc_start
  end;
  if ok then 0 else 2

let cmd_check (paths : string list) : int =
  match paths with
  | [p1; p2] ->
    let m1 = Parser.parse_manifest p1 in
    let m2 = Parser.parse_manifest p2 in
    print_manifest_summary "清单1" m1;
    print_manifest_summary "清单2" m2;
    let merged = Producer.merge_manifest m1 m2 in
    print_manifest_summary "合并后" merged;
    let v = Producer.produce m1 m2 in
    print_verdict_result merged v
  | _ ->
    prerr_endline "用法：check <清单1> <清单2>"; 3

let cmd_batch (paths : string list) : int =
  match paths with
  | _ :: _ ->
    let st = ref Batch.initial_state in
    Stdlib.List.iteri
      (fun i path ->
         let m = Parser.parse_manifest path in
         Printf.printf "== 批次 %d：%s（约束%d 边%d）\n"
           (i + 1) path (Stdlib.List.length m.pins) (Stdlib.List.length m.edges);
         let accepted, st' = Batch.apply_batch !st m in
         st := st';
         if accepted then begin
           Printf.printf "  接受。";
           match Batch.last_good_plan !st with
           | Some plan ->
             Printf.printf "当前可用安装顺序：%s\n"
               (String.concat " " (Stdlib.List.map string_of_int plan.order))
           | None -> Printf.printf "\n"
         end else begin
           Printf.printf "  拒绝：%s\n" (Batch.last_reject_reason !st);
           match Batch.last_good_plan !st with
           | Some plan ->
             Printf.printf "  上一份可用安装顺序仍可查询：%s\n"
               (String.concat " " (Stdlib.List.map string_of_int plan.order))
           | None ->
             Printf.printf "  此前尚无成功批次，无可用顺序。\n"
         end)
      paths;
    Printf.printf "汇总：接受 %d 批，拒绝 %d 批。\n"
      (Stdlib.List.length paths - Batch.rejected_count !st)
      (Batch.rejected_count !st);
    0
  | [] ->
    prerr_endline "用法：batch <清单> [清单...]"; 3

(* ------------------------------------------------------------------ *)
(* RSS 基准：读取大规模合成图（仅 EDGE），核验其规模下的内存占用         *)
(* ------------------------------------------------------------------ *)

let current_rss_kib () : int =
  (* Linux /proc；其它平台返回 -1，不影响功能正确性。 *)
  try
    let ic = open_in "/proc/self/status" in
    let rss = ref (-1) in
    begin
      try
        while true do
          let line = input_line ic in
          if String.length line >= 6 && String.sub line 0 6 = "VmRSS:" then
            Scanf.sscanf line "VmRSS: %d kB" (fun k -> rss := k)
        done
      with End_of_file -> ()
    end;
    close_in ic; !rss
  with Sys_error _ -> -1

let peak_rss_kib () : int =
  (* VmHWM 为进程生命周期内 RSS 高水位，预算判定以它为准最保守。 *)
  try
    let ic = open_in "/proc/self/status" in
    let hwm = ref (-1) in
    begin
      try
        while true do
          let line = input_line ic in
          if String.length line >= 6 && String.sub line 0 6 = "VmHWM:" then
            Scanf.sscanf line "VmHWM: %d kB" (fun k -> hwm := k)
        done
      with End_of_file -> ()
    end;
    close_in ic; !hwm
  with Sys_error _ -> -1

let cmd_rss (paths : string list) : int =
  match paths with
  | [path] ->
    (* 基线在解析前采集，使最终读数包含解析边表与图结构的全部驻留内存 *)
    let baseline = current_rss_kib () in
    let m = Parser.parse_manifest path in
    let g = Producer.build_graph m.edges in
    let order, remaining = Producer.kahn g in
    Gc.minor (); Gc.major (); Gc.compact ();  (* 先压实，再读保守上界 *)
    let after = current_rss_kib () in
    let peak = peak_rss_kib () in
    Printf.printf "边数：%d，节点数：%d\n"
      (Stdlib.List.length m.edges) (Stdlib.List.length g.Producer.nodes);
    Printf.printf "Kahn 输出顺序长度：%d，残留（环）节点：%d\n"
      (Stdlib.List.length order) (Stdlib.List.length remaining);
    Printf.printf "RSS：解析前基线 %d KiB，压实后驻留 %d KiB，峰值 VmHWM %d KiB（预算 163840 KiB = 160 MiB）\n"
      baseline after peak;
    if peak >= 0 && peak > 160 * 1024 then begin
      Printf.printf "峰值 RSS 超出预算！\n"; 4
    end else begin
      Printf.printf "峰值 RSS 在预算内。\n"; 0
    end
  | _ ->
    prerr_endline "用法：rss <graph>"; 3

(* ------------------------------------------------------------------ *)
(* 内置自检测试：虚拟套件 + 整数版本，覆盖成功/冲突/环三类结论           *)
(* ------------------------------------------------------------------ *)

let pin r t lo hi : pin =
  { requester = r; target = t; rng = { lo; hi } }

let expect (name : string) (cond : bool) : unit =
  if cond then Printf.printf "  [通过] %s\n" name
  else failwith ("自检失败: " ^ name)

let selftest () : int =
  Printf.printf "内置自检测试（无包仓库访问、无真实安装）：\n";
  (* 1. 可成功的小清单 *)
  let ok1 = { pins = [pin 1 2 1 5]; edges = [(1, 2)] } in
  let ok2 = { pins = [pin 3 2 3 7]; edges = [(3, 1)] } in
  let merged_ok = Producer.merge_manifest ok1 ok2 in
  let vok = Producer.produce ok1 ok2 in
  expect "成功样本经独立核验通过"
    (Checker.verify_verdict merged_ok vok);
  (* 区间交为 [3,5]，版本必须落在其中 *)
  begin
    match vok with
    | VOk plan ->
      let (_, ver) =
        Stdlib.List.find (fun (n, _) -> n = 2) plan.ver_assign in
      expect "同名约束取区间交，版本落在 [3,5]" (ver >= 3 && ver <= 5);
      expect "安装顺序满足依赖（2 先于 1 先于 3）"
        (Checker.index0 2 plan.order < Checker.index0 1 plan.order
         && Checker.index0 1 plan.order < Checker.index0 3 plan.order)
    | _ -> failwith "成功样本未产出 VOk"
  end;
  (* 2. 版本冲突：同 target 互斥区间，且只在合并时出现 *)
  let cf1 = { pins = [pin 1 10 1 4]; edges = [] } in
  let cf2 = { pins = [pin 2 10 8 12]; edges = [] } in
  let vcf = Producer.produce cf1 cf2 in
  begin
    match vcf with
    | VConflict c ->
      let merged_cf = Producer.merge_manifest cf1 cf2 in
      expect "冲突证书经独立核验通过"
        (Checker.verify_conflict merged_cf c);
      expect "冲突约束仍完整保留在合并清单中"
        (Stdlib.List.mem c.cf_p1 merged_cf.pins && Stdlib.List.mem c.cf_p2 merged_cf.pins)
    | _ -> failwith "冲突样本未产出 VConflict"
  end;
  (* 3. 环：两份子图各自无环，合并后成环 *)
  let cy1 = { pins = []; edges = [(1, 2); (2, 3)] } in
  let cy2 = { pins = []; edges = [(3, 1)] } in
  let vcy = Producer.produce cy1 cy2 in
  begin
    match vcy with
    | VCycle c ->
      let merged_cy = Producer.merge_manifest cy1 cy2 in
      expect "环证书经独立核验通过"
        (Checker.verify_cycle merged_cy c);
      let g1 = Producer.build_graph cy1.edges in
      let g2 = Producer.build_graph cy2.edges in
      expect "两份子清单各自无环"
        (snd (Producer.kahn g1) = [] && snd (Producer.kahn g2) = [])
    | _ -> failwith "环样本未产出 VCycle"
  end;
  (* 4. 批处理：拒绝后保留上一份可用顺序 *)
  let st0 = Batch.initial_state in
  let accepted1, st1 = Batch.apply_batch st0 ok1 in
  expect "第一批被接受" accepted1;
  let accepted2, st2 = Batch.apply_batch st1 ok2 in
  expect "兼容批次被接受" accepted2;
  let prior_order =
    match Batch.last_good_plan st2 with
    | Some p -> p.order
    | None -> failwith "应已存在可用计划" in
  let bad_batch = Producer.merge_manifest cf1 cf2 in
  let accepted3, st3 = Batch.apply_batch st2 bad_batch in
  expect "冲突批次被拒绝" (not accepted3);
  let preserved =
    match Batch.last_good_plan st3 with
    | Some p -> p.order = prior_order
    | None -> false in
  expect "拒绝后上一份可用顺序仍可查询且内容不变" preserved;
  (* 5. 反篡改：伪造的证书必须被独立核验器拒绝（核验器不信任生产者） *)
  let forged_conflict : conflict_cert =
    (* 两条约束其实区间相交 [3,5]，却伪称互斥冲突 *)
    { cf_p1 = pin 1 2 1 5; cf_p2 = pin 3 2 3 7;
      cf_origin1 = 0; cf_origin2 = 1 } in
  expect "伪造的互斥冲突证书被独立核验拒绝"
    (not (Checker.verify_conflict merged_ok forged_conflict));
  let forged_cycle : cycle_cert =
    (* 闭链中 (9,8) 不是图中任何一条边 *)
    { cyc_start = 1; cyc_rest = [2; 3; 9; 8] } in
  expect "伪造的环证书（含不存在的边）被独立核验拒绝"
    (not (Checker.verify_cycle merged_ok forged_cycle));
  let bogus_verdict : verdict = VConflict forged_conflict in
  expect "顶层 verify_verdict 同样拒绝伪造结论"
    (not (Checker.verify_verdict merged_ok bogus_verdict));
  Printf.printf "全部自检通过。\n";
  0

let () =
  match Sys.argv |> Array.to_list |> Stdlib.List.tl with
  | "check" :: rest -> exit (cmd_check rest)
  | "batch" :: rest -> exit (cmd_batch rest)
  | "rss" :: rest -> exit (cmd_rss rest)
  | ["selftest"] -> exit (selftest ())
  | _ ->
    prerr_endline
      "用法：pkgmerge <check|batch|rss|selftest> 参数...";
    exit 3
