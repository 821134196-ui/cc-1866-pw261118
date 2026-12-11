# 离线套件清单合并与安装顺序核验（Coq 交付）

两份离线清单各自可独立安装；合并后，**同名依赖出现互斥版本**，或两份各自无环的
依赖图**合并后成环**。本项目在 Coq 中给出合并、安装顺序核验的完整形式化实现与
可靠性证明，并抽取为 OCaml 原生程序，由**独立核验器**复核生产者给出的每一个结论。

## 1. 它保证了什么

- **成功证书（VOk）有效**：安装顺序满足全部依赖边（被依赖者先安装）、每个套件
  的选定版本落在所有仍生效约束的区间交内、套件与版本赋值均无重复、覆盖完整。
- **失败证书指向真实冲突，绝不靠删约束"消错"**：
  - `VConflict`：同名套件的两条约束区间不相交，且两条约束都原样保留在合并清单中；
  - `VCycle`：一条全部由合并图中真实边构成的闭链，边同样全部保留。
- 合并是**纯追加**（`pins`、`edges` 直接拼接），任何路径都不删除约束或边。
- 生产者只"提议"，每个结论都必须通过抽取自 Coq 的布尔核验器
  `Checker.verify_verdict`；核验不通过的结论不会被输出。

## 2. 目录结构

```
src/coq/Model.v      领域模型：name/version=nat、闭区间、overlap、清单、OrderedType
src/coq/Checker.v    核验器（布尔函数）+ 全部可靠性定理（零 Admitted）+ OCaml 抽取指令
runtime/             手写 OCaml 层：解析器、生产者、核验封装、批处理、CLI
scripts/build.sh     从零构建（仅用 coqc / ocamlopt，不依赖 make/dune/opam）
scripts/gen_graph.sh 合成 10 万边 DAG（awk，可移植，无网络）
samples/             本地样例（ok / conflict / cycle / counter / batch）
bench/data/          合成大图输出目录（gitignore）
build/ bin/          构建产物（gitignore）
```

## 3. 文本清单格式

纯整数 ID，虚拟套件，无任何包仓库访问、无真实安装。`#` 起为注释。

```
PIN requester target lo hi   # requester 要求 target 的版本落在闭区间 [lo,hi]
EDGE u v                     # u 依赖 v：安装顺序中 v 必须先于 u
```

## 4. 在 Windows 上复查（PowerShell / CMD）

前置：Coq 8.16（含 `coqc`）与 OCaml 4.13（含 `ocamlopt`）已在 PATH 中。
本仓库不提供安装脚本；若机器缺少工具链，请按官方安装包装好后再执行，
**不要**临时安装来历不明的软件。仓库的 `build.sh` 是 POSIX shell；
Windows 10/11 可在 Git Bash 或 MSYS2 终端里直接运行它。

### 4.1 Git Bash / MSYS2（与 Linux 同一条命令）

```bash
sh scripts/build.sh
./bin/pkgmerge selftest
```

### 4.2 纯 PowerShell（逐条等价命令）

```powershell
# [1/3] 编译并检查 Coq 证明（同时触发抽取到 build/extract）
coqc -R "$PWD/src/coq" PkgMerge "$PWD/src/coq/Model.v"
coqc -R "$PWD/src/coq" PkgMerge "$PWD/src/coq/Checker.v"

# 确认零 Admitted（应无输出）
Select-String -Path src/coq/*.v -Pattern "Admitted|admit"

# [2/3] 编译抽取代码与支撑模块、链接出可执行文件：
# 模块顺序已在 scripts/build.sh 中写死，PowerShell 下直接调用该脚本最稳妥
bash scripts/build.sh

# 运行内置自检与样例
.\bin\pkgmerge.exe selftest
.\bin\pkgmerge.exe check samples\ok\m1.txt samples\ok\m2.txt
.\bin\pkgmerge.exe check samples\conflict\m1.txt samples\conflict\m2.txt
.\bin\pkgmerge.exe check samples\cycle\m1.txt samples\cycle\m2.txt
.\bin\pkgmerge.exe check samples\counter\m1.txt samples\counter\m2.txt
.\bin\pkgmerge.exe batch samples\batch\b1_good.txt samples\batch\b2_good.txt samples\batch\b3_conflict.txt samples\batch\b4_cycle.txt
```

CMD 下把 `$PWD` 换成 `%CD%`、`bash` 换成 Git Bash 的完整路径即可。

## 5. 子命令

| 命令 | 作用 |
|---|---|
| `check <m1> <m2>` | 合并两份清单，产出结论并打印独立核验结果 |
| `batch <m>...` | 逐批追加；被拒绝批次后，上一份可用安装顺序仍可查询 |
| `rss <graph>` | 大图内存基准，读 `/proc` 的 VmRSS/VmHWM，按 160 MiB 预算判定 |
| `selftest` | 不依赖文件的 14 项内置测试（含反篡改：伪造证书必须被核验器拒绝） |

## 6. 已在本机实测的结果（Coq 8.16.1 / OCaml 4.13.1，Linux x86-64）

- `coqc` 编译两份 `.v` 全部通过；`grep Admitted src/coq/*.v` 无命中
  （Checker.v 26 个、Model.v 3 个顶层引理，共 44 处 `Qed`）。
- `selftest` 14 项全部通过：成功证书、区间交 `[3,5]`、冲突证书保留、
  合并-only 环且两子图各自无环、批次拒绝后旧顺序不变，以及三类伪造证书
  （假互斥、含不存在边的假环、顶层假结论）均被独立核验器拒绝。
- 每份样例清单单独核验均为 VOk 通过（即"各自独立可安装"），互斥与环
  只在合并后出现。
- 四组样例结论均为"独立核验 = 通过"。
- 100,000 条合成边（47,828 个实际出现节点）：峰值 RSS **VmHWM ≈ 33 MiB**，
  远低于 160 MiB（163,840 KiB）预算；Kahn 全序输出、无残留。
- 反例样例 `samples/counter`：仅把下界一个版本号 20→21，结论即从成功翻为
  互斥冲突；同目录 `m2_compatible.txt` 给出仅一字之差的兼容对照。

### 复现内存基准

```bash
sh scripts/gen_graph.sh 100000        # 生成 bench/data/graph_100k.txt
./bin/pkgmerge rss bench/data/graph_100k.txt
```

## 7. 形式化结论与运行时核验的对应关系

- `verify_plan_sound`：`verify_plan = true → PlanValid`（边序、区间、覆盖、无重复）。
- `verify_conflict_sound`：`verify_conflict = true → conflict_blocks`
  （两约束在清单中、同名、任何整数版本都无法同时满足）。
- `verify_cycle_sound` 与 `cw_no_topo`：环证书的每条边真实存在，且含环图
  不存在拓扑序（因此拒绝安装顺序是正确的，而不是算法偷懒）。
- 生产者侧的 `check_pins_conflict_sound` 等不变式引理保证：增量加约束时
  一旦报告冲突，被报告的两条约束确实互斥；无冲突则区间交非空。

## 8. 诚实的未验证/受限项

1. **Windows 二进制未在本机构建**：开发与实测在 Linux 完成；4.2 节命令依据
   同一工具链的标准用法给出，但未在真实 Windows 上跑过，请以你本机输出为准。
2. `rss` 子命令的内存读数依赖 Linux `/proc/self/status`；其它平台返回 -1，
   不影响 check/batch/selftest 的功能正确性。
3. 解析器只接受本格式的整数 ID；不做语义去重（重复边/重复约束按原样保留，
   核验器按多重集合语义处理）。
4. 抽取映射把 Coq `nat` 映射为 OCaml 机器 `int`，超大 ID 受 63 位整数范围
   约束；本任务的虚拟套件 ID 远低于该量级。
