(* -*- coding: utf-8 -*-
   verifier.ml — 独立核验器封装（实现）。

   核验器抽取后直接返回 OCaml 原生 bool，本模块保持薄封装，
   使上层不直接依赖抽取模块名，便于替换实现。 *)

open Model
open Checker

let verify (m : manifest) (v : verdict) : bool =
  Checker.verify_verdict m v
