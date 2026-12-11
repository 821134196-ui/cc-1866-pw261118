#!/usr/bin/env bash
# build.sh — 从零构建（不依赖 make / dune / opam）
#
# 步骤：
#   1. coqc 编译 Coq 源并抽取 OCaml 到 build/extract
#   2. 把抽取代码与单态运算支撑模块汇总到 build/ocaml，按依赖顺序编译
#   3. 编译 runtime/ 手写层并链接出 bin/pkgmerge
#
# 失败立即退出，并打印缺失工具提示。
set -euo pipefail
cd "$(dirname "$0")/.."
ROOT="$(pwd)"

need() {
  command -v "$1" >/dev/null 2>&1 || {
    echo "错误：未找到 $1，请先安装 Coq 8.16 / OCaml 4.13 工具链。" >&2
    exit 127
  }
}
need coqc
need ocamlopt
need ocamlfind

mkdir -p build/coq build/extract build/ocaml bin

echo "== [1/3] Coq 编译与抽取 =="
coqc -R "${ROOT}/src/coq" PkgMerge "${ROOT}/src/coq/Model.v"
coqc -R "${ROOT}/src/coq" PkgMerge "${ROOT}/src/coq/Checker.v"

echo "== [2/3] 汇总并编译抽取代码 + 单态支撑模块 =="
EX=build/extract
OUT=build/ocaml
# 清空旧的 OCaml 产物，避免陈旧 .cmi 干扰
rm -f "${OUT}"/*.ml "${OUT}"/*.mli "${OUT}"/*.cmi \
      "${OUT}"/*.cmx "${OUT}"/*.o 2>/dev/null || true
cp "${EX}"/*.ml "${EX}"/*.mli "${OUT}"/
cp runtime/extract_support.ml runtime/extract_support.mli "${OUT}"/

# 依赖拓扑顺序：先接口 .mli 再实现 .ml；Extract_support 须在 PeanoNat 之前
EXTRACTED_ORDER="
  Datatypes Specif BinNums BinPos BinInt Int Extract_support Nat PeanoNat
  Orders OrdersTac OrderedType OrdersAlt OrdersFacts
  MSetInterface MSetAVL FSetAVL List FMapList FMapAVL
  Model Checker
"
for m in ${EXTRACTED_ORDER}; do
  [ -f "${OUT}/${m}.mli" ] && ocamlopt -I "${OUT}" -c "${OUT}/${m}.mli"
done
for m in ${EXTRACTED_ORDER}; do
  [ -f "${OUT}/${m}.ml" ] && ocamlopt -I "${OUT}" -c "${OUT}/${m}.ml"
done

echo "== [3/3] 编译手写运行时并链接 =="
for m in parser producer verifier batch main; do
  [ -f "runtime/${m}.mli" ] && ocamlopt -I "${ROOT}/${OUT}" -c "runtime/${m}.mli"
  ocamlopt -I "${ROOT}/${OUT}" -I "${ROOT}/runtime" -c "runtime/${m}.ml"
done
cp runtime/*.cmx runtime/*.cmi runtime/*.o "${OUT}"/ 2>/dev/null || true

CMXA=""
for m in Datatypes Specif BinNums BinPos BinInt Int Extract_support \
         PeanoNat Nat Orders OrdersTac OrderedType OrdersAlt OrdersFacts \
         MSetInterface MSetAVL FSetAVL List FMapList FMapAVL \
         Model Checker parser producer verifier batch main; do
  [ -f "${OUT}/${m}.cmx" ] && CMXA="${CMXA} ${OUT}/${m}.cmx"
done
ocamlopt ${CMXA} -o bin/pkgmerge

echo "构建完成：bin/pkgmerge"
echo "自检：bin/pkgmerge selftest"
