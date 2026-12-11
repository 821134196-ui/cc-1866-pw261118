(* -*- coding: utf-8 -*-
   batch.ml — 增量批处理（实现）。 *)

open Model
open Checker

type batch_state =
  { accepted : manifest;          (* 当前已接受的合并清单 *)
    good : plan option;           (* 上一份可用安装计划 *)
    rejected : int;               (* 被拒绝批次数 *)
    reason : string }

let empty_manifest : manifest = { pins = []; edges = [] }

let initial_state : batch_state =
  { accepted = empty_manifest; good = None; rejected = 0; reason = "" }

let current_manifest (st : batch_state) : manifest = st.accepted

let last_good_plan (st : batch_state) : plan option = st.good

let rejected_count (st : batch_state) : int = st.rejected

let last_reject_reason (st : batch_state) : string = st.reason

let apply_batch (st : batch_state) (batch : manifest) : bool * batch_state =
  let merged = Producer.merge_manifest st.accepted batch in
  (* 候选结论必须在“已接受清单 + 本批次”的完整合并图上构造，
     这样冲突/环证书引用的每条约束、每条边都在被核验的清单中。 *)
  let verdict = Producer.produce st.accepted merged in
  match Verifier.verify merged verdict with
  | false ->
    false,
    { st with
      rejected = st.rejected + 1;
      reason = "核验器拒绝该结论（候选证书未通过 Coq 抽取核验）" }
  | true ->
    match verdict with
    | VConflict c ->
      false,
      { st with
        rejected = st.rejected + 1;
        reason =
          Printf.sprintf
            "版本冲突：套件 %d 的两条约束区间 [%d,%d] 与 [%d,%d] 不相交（来源 %d / %d）"
            c.cf_p1.target
            c.cf_p1.rng.lo c.cf_p1.rng.hi
            c.cf_p2.rng.lo c.cf_p2.rng.hi
            c.cf_origin1 c.cf_origin2 }
    | VCycle c ->
      false,
      { st with
        rejected = st.rejected + 1;
        reason =
          Printf.sprintf "依赖环：从套件 %d 出发的闭链 %s"
            c.cyc_start
            (String.concat " -> "
               (Stdlib.List.map string_of_int (c.cyc_start :: c.cyc_rest))) }
    | VOk plan ->
      (* 整体合并清单上再独立复核一次，确保与逐批结论版本一致 *)
      let verdict2 = VOk plan in
      if not (Verifier.verify merged verdict2) then
        false,
        { st with
          rejected = st.rejected + 1;
          reason = "整体复核失败：增量与合并结果不一致" }
      else
        true,
        { accepted = merged;
          good = Some plan;
          rejected = st.rejected;
          reason = st.reason }
