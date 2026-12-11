#!/usr/bin/env sh
# gen_graph.sh — 合成大规模依赖图（无包仓库访问、无真实安装）
#
# 用法：sh scripts/gen_graph.sh [边数] [节点数] [输出文件]
# 默认：100000 条边，节点取边数的 1/2，输出 bench/data/graph_100k.txt
#
# 图为 DAG：每条边 (u,v) 满足 v > u，保证无环，可直接用于 RSS 基准。
# 纯整数 ID、EDGE 文本格式，awk 实现，不依赖任何额外软件。
set -eu

EDGES="${1:-100000}"
NODES="${2:-$((EDGES / 2))}"
OUT="${3:-bench/data/graph_100k.txt}"

mkdir -p "$(dirname "$OUT")"

awk -v edges="$EDGES" -v nodes="$NODES" '
BEGIN {
  srand(20261211);
  printf "# 合成依赖图：%d 条边，%d 个虚拟套件，DAG（v > u），无仓库访问\n", edges, nodes;
  for (i = 0; i < edges; i++) {
    u = int(rand() * (nodes - 1));          # u in [0, nodes-2]
    span = nodes - u - 1;
    v = u + 1 + int(rand() * span);         # v in [u+1, nodes-1]
    printf "EDGE %d %d\n", u, v;
  }
}' > "$OUT"

echo "已生成 $OUT：$(grep -c '^EDGE' "$OUT") 条 EDGE"
