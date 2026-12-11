(* -*- coding: utf-8 -*-
   producer.mli — 生产者侧：合并清单、构造三类结论

   生产者只负责“提出候选结论”。每个结论都会交给抽取自 Coq 的
   独立布尔核验器 Checker.verify_verdict 复核；核验不通过则直接
   报内部错误并拒绝输出，绝不静默删除任何钉版约束或依赖边。 *)

open Model
open Checker

(** 合并两份清单：约束与边全部保留（不删除任何一项）。 *)
val merge_manifest : manifest -> manifest -> manifest

(** 版本冲突结论：同一 target 的两条互斥区间约束，附来源标注。 *)
val detect_conflict : manifest -> manifest -> conflict_cert option

(** 环结论：仅当两图合并后才出现的有向环的一条闭链见证。
    若两份子图各自无环而合并图有环，必然能找到这样的环。 *)
val detect_cycle : manifest -> manifest -> cycle_cert option

(** 依赖图：节点全集、反向/正向邻接表、入度表（均为哈希表，
    保证十万条边规模下的内存占用）。 *)
type graph =
  { nodes : int list;
    dependents : (int, int list) Hashtbl.t;
    prereqs : (int, int list) Hashtbl.t;
    indeg : (int, int) Hashtbl.t }

(** 由边集构图，自动收集节点全集。 *)
val build_graph : (int * int) list -> graph

(** 清单中出现的全部套件：边端点 + 约束的请求方与被钉版方。 *)
val manifest_nodes : manifest -> int list

(** 构图并补齐仅出现在约束中的孤立套件，使拓扑顺序覆盖全部套件。 *)
val build_manifest_graph : manifest -> graph

(** Kahn 拓扑排序：边 (u,v) 表示 u 依赖 v，v 先输出。
    返回 (已输出顺序, 残留节点)；残留非空 iff 存在环。 *)
val kahn : graph -> int list * int list

(** 无冲突且无环时，构造成功证书：Kahn 安装顺序 + 每套件选定版本。
    版本选择对同一 target 取所有约束区间的交，保证全部生效约束满足。 *)
val build_plan : manifest -> plan

(** 顶层：按“先冲突、再环、最后成功”的顺序产出结论。 *)
val produce : manifest -> manifest -> verdict
