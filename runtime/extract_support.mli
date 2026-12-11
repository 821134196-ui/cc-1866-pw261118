(* -*- coding: utf-8 -*-
   extract_support.mli — Coq nat 抽取为 int 后的单态运算支撑

   单独给出 int 单态签名，避免抽取生成的
   [let rec eqb = fun x y -> x = y] 被 OCaml 泛化为多态类型，
   从而与抽取接口中的 int -> int -> bool 不一致。
   bool 为 OCaml 原生表示；comparison 仍用抽取的 Datatypes.comparison。 *)

val coq_eqb : int -> int -> bool
val coq_leb : int -> int -> bool
val coq_ltb : int -> int -> bool
val coq_plus : int -> int -> int
val coq_mult : int -> int -> int
val coq_max : int -> int -> int
val coq_min : int -> int -> int
val coq_compare : int -> int -> Datatypes.comparison
