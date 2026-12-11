(* -*- coding: utf-8 -*-
   verifier.mli — 抽取自 Coq 的独立核验器的薄封装

   生产者的结论在此被独立复核；核验逻辑全部来自 Checker.v 的布尔
   函数（OCaml 代码由 Coq 抽取生成，未在本目录手写任何核验规则）。 *)

open Model
open Checker

(** 用抽取的 verify_verdict 独立复核一个结论。 *)
val verify : manifest -> verdict -> bool
