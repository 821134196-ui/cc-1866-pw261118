(* -*- coding: utf-8 -*-
   parser.mli — 离线清单文本格式解析器（不访问任何包仓库）

   纯整数 ID 的文本格式，'#' 起为注释，空行被忽略：
     PIN requester target lo hi      一条钉版约束
     EDGE u v                        u 依赖 v（安装时 v 必须先于 u）
   两份清单各自独立可解析；合并由 producer 完成。 *)

open Model

(** 解析错误：行号 + 原因。 *)
exception Parse_error of int * string

(** 从文件名解析一份清单。 *)
val parse_manifest : string -> manifest

(** 直接解析字符串（供自测使用）。 *)
val parse_string : string -> manifest
