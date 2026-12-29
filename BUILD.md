# KP 上界与原版 iBLP 定位的复验

[KP 严格上界](Proof/R5TRExtraComplete.lean)和[原版 iBLP 定位](PLACEMENT.md)共用以下命令。在仓库根目录使用 Bash、Python 3.12 或更新版本和 Lean 4.33.1。Python 脚本仅用标准库。首次构建请按 [固定输入与复建步骤](SOURCES.md#复建步骤) 依次准备五个源码输入、外部库及 5021 个上游模块。保留 `LIBS`，其中仅列同版外库的编译目录。除 `Club` 外还须具备 `Mathlib.Logic.Godel.GodelBetaFunction`。

若 `.build/repos/` 和 `.build/upstream/` 已准备妥当，可离线执行下列命令。

```bash
set -e
unset LEAN_PATH LEAN_SRC_PATH
python3 -B scripts/prepare.py --check-only
python3 -B scripts/build-upstream.py --check
python3 -B scripts/verify.py -j 8
```

[验证脚本](scripts/verify.py) 每次从空目录重编本地证明。若 `.build/proof/` 或 `.build/verify/` 已有产物，请先将其移出构建目录。`-j` 是同时编译的模块数，内存紧张时可用较小的值。每个 Lean 进程使用 `-j2 -DElab.async=false -DwarningAsError=true`。成功时末行输出 `Verification complete. Logs and proof graph in .build/verify`。

## 检查过程

1. 前后核对 [源码摘要](PROOF.sha256)。由 `lean --deps-json --stdin` 解析导入，检查 1830 份源码全部可由指定的五个入口模块到达，并单独核对原 KP 上界仍为 916 个模块。以 `Proof/` 为源码根，向 `.build/proof/` 编译。搜索路径限于该次输出、`.build/upstream/`、`LIBS` 和 Lean 自带库。上游和外库路径中若有同名本地模块的旧 `.olean`，脚本即停止。
2. [全声明审计](scripts/Audit.lean.in) 从模块数据读取每条记录，包含私有声明、方程引理、构造子、递归器及 `run_elab` 期间由 `addDecl` 加入的声明。禁止本地公理和不安全声明。依赖公理只能取自 `propext`、`Classical.choice` 和 `Quot.sound`。同名记录只接受不同模块中的定理，并核对宇宙参数、互递归组、类型和完整证明。类型和证明均用 `Expr.equal` 比较。
3. 另起进程运行已核对摘要的 `.build/repos/ptopin/Replay.lean`。基环境只导入外部依赖，拒绝任何本地模块已在其中的情况。联合重放整个本地声明集。编译器生成的 `partial` 运行时助手按模块和全名与脚本中的 `HELPERS` 核对，再逐名核对重放器的排除报告。
4. [入口闭包重放](scripts/UpperClosure.lean.in) 从入口模块的完整环境取得 31 个证明项，合并类型、定义体、定理证明、不透明值和所需的归纳结构及递归器规则。逐条核对同名记录。从 `mkEmptyEnvironment 0` 开始，先重建 `Eq` 与 `Quot` 所需原语，再将其余声明交给内核，逐项核对类型、值与归纳结构。遇到 `sorryAx`、额外公理、`unsafe` 或 `partial` 即失败，任何一项缺失也会失败。

## Lean 4.33.1 核验结果

| 范围 | 本版结果 |
|---|---|
| 本地严编 | 1830 个模块，2323 条直接导入边。原 KP 上界包含的 916 个模块保持原样 |
| 全声明审计 | 47,377 条记录，其中 56 条重复，共 47,321 个不同声明 |
| 联合重放 | 47,251 个安全声明。另有 70 项编译器生成的运行时助手，已逐项核对，均在证明闭包外 |
| 空环境重放 | [31 个入口](scripts/verify.py)合计 87,966 个类型和 83,242 个完整值，零跳过 |

上游有两条同名定理存在不同的证明记录。脚本先核验来源、类型及明确列出的私有分支名，再将另一份未经改写的证明连同其依赖从空环境独立重放。`List.foldl.eq_def` 核对 27 个类型和 16 个值，`OmegaY.Canonical.growColumn.eq_def` 核对 2483 个类型和 2129 个值。这些依赖与主闭包有交集，不能直接相加。

核验记录写入 `.build/verify/`。`compile/` 按模块保存编译日志，`audit.log` 含入口类型与公理，`replay.log` 和 `closure.log` 分别记录联合重放和依赖闭包重放。`graph.tsv` 和 `records.tsv` 可追查依赖、模块及重复记录。

本次重编了全部本地源码。上游和外部库采用核对过来源的已有编译产物，另从源码抽检了新增上游入口。源码摘要本身不能认证已有二进制文件，复验仍依赖工具链、内核与核查代码。
