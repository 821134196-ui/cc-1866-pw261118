(* -*- coding: utf-8 -*-
   parser.ml — 离线清单文本格式解析器（实现）。 *)

open Model

exception Parse_error of int * string

exception Comment

let tokenize_line (line : string) : string list =
  let buf = Buffer.create 16 in
  let out = ref [] in
  let flush () =
    if Buffer.length buf > 0 then begin
      out := Buffer.contents buf :: !out;
      Buffer.clear buf
    end in
  begin
    try
      String.iter
        (fun c ->
           if c = '#' then begin
             flush ();
             raise Comment
           end else if c = ' ' || c = '\t' || c = '\r' then
             flush ()
           else
             Buffer.add_char buf c)
        line
    with Comment -> ()
  end;
  flush ();
  Stdlib.List.rev !out

let int_of_token (ln : int) (tok : string) : int =
  try int_of_string tok
  with Failure _ ->
    raise (Parse_error (ln, Printf.sprintf "无法解析为整数: %S" tok))

let parse_lines (lines : string list) : manifest =
  let pins = ref [] in
  let edges = ref [] in
  let rec walk ln rest =
    match rest with
    | [] -> ()
    | line :: tl ->
      begin
        match tokenize_line line with
        | [] -> walk (ln + 1) tl
        | [ "PIN"; r; t; lo; hi ] ->
          let p =
            { requester = int_of_token ln r;
              target = int_of_token ln t;
              rng = { lo = int_of_token ln lo; hi = int_of_token ln hi } }
          in
          if p.rng.lo > p.rng.hi then
            raise (Parse_error (ln, "区间下界超过上界"));
          pins := p :: !pins;
          walk (ln + 1) tl
        | [ "EDGE"; u; v ] ->
          edges := (int_of_token ln u, int_of_token ln v) :: !edges;
          walk (ln + 1) tl
        | _ ->
          raise (Parse_error (ln, Printf.sprintf "无法识别的行: %S" line))
      end in
  walk 1 lines;
  { pins = Stdlib.List.rev !pins; edges = Stdlib.List.rev !edges }

let parse_string (s : string) : manifest =
  parse_lines (String.split_on_char '\n' s)

let parse_manifest (path : string) : manifest =
  let ic = open_in path in
  let finally () = close_in ic in
  let lines = ref [] in
  begin
    try
      while true do
        lines := input_line ic :: !lines
      done
    with End_of_file -> ()
  end;
  finally ();
  parse_lines (Stdlib.List.rev !lines)
