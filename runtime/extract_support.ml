(* -*- coding: utf-8 -*-
   extract_support.ml — 单态运算支撑（实现）。 *)

let coq_eqb (x : int) (y : int) : bool = x = y

let coq_leb (x : int) (y : int) : bool = x <= y

let coq_ltb (x : int) (y : int) : bool = x < y

let coq_plus (x : int) (y : int) : int = x + y

let coq_mult (x : int) (y : int) : int = x * y

let coq_max (x : int) (y : int) : int = Stdlib.max x y

let coq_min (x : int) (y : int) : int = Stdlib.min x y

let coq_compare (x : int) (y : int) : Datatypes.comparison =
  let c = Stdlib.compare x y in
  if c < 0 then Datatypes.Lt
  else if c = 0 then Datatypes.Eq
  else Datatypes.Gt
