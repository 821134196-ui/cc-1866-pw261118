(* -*- coding: utf-8 -*-
   batch.mli — 增量批处理：拒绝批次后保留上一份可用安装顺序

   每接收一个批次：
     * 与当前已接受的约束合并，独立产出并核验结论；
     * 成功：原子替换“当前清单”和“上一份可用计划”；
     * 冲突或环：拒绝整批，上一份可用计划保持可查询，约束不被删除。

   另外保证“增量核验”和“整体合并后核验”对同一套件给出相同版本：
   成功路径的版本号由区间交统一计算，并在整体清单上再次复核。 *)

open Model
open Checker

type batch_state

val initial_state : batch_state

(** 推入一个批次，返回是否接受；不修改输入顺序。 *)
val apply_batch : batch_state -> manifest -> bool * batch_state

(** 当前已接受的合并清单（拒绝的批次不在其中）。 *)
val current_manifest : batch_state -> manifest

(** 上一份可用计划；尚未成功过任何批次时为 None。
    批次被拒绝后该计划仍然有效且可查询。 *)
val last_good_plan : batch_state -> plan option

(** 被拒绝的批次数。 *)
val rejected_count : batch_state -> int

(** 最近一次拒绝的可读原因（冲突 / 环 / 核验失败）。 *)
val last_reject_reason : batch_state -> string
