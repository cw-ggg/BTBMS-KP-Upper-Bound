# 上界证明复验

唯一入口是 [R5TRExtraComplete](Proof/R5TRExtraComplete.lean)。在仓库根目录使用 Bash、Python 3.12 或更新版本和 Lean 4.33.1。Python 脚本仅用标准库。首次构建请按 [固定输入与复建步骤](SOURCES.md#复建步骤) 依次准备五个源码输入、外部库及 3144 个上游模块。保留 `LIBS`，其中仅列同版外库的编译目录。除 `Club` 外还须具备 `Mathlib.Logic.Godel.GodelBetaFunction`。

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

1. 前后核对 [源码摘要](PROOF.sha256)。由 `lean --deps-json --stdin` 解析导入，检查 916 份源码全部可由唯一入口到达。以 `Proof/` 为源码根，向 `.build/proof/` 编译。搜索路径限于该次输出、`.build/upstream/`、`LIBS` 和 Lean 自带库。上游和外库路径中若有同名本地模块的旧 `.olean`，脚本即停止。
2. [全声明审计](scripts/Audit.lean.in) 从模块数据读取每条记录，包含私有声明、方程引理、构造子、递归器及 `run_elab` 期间由 `addDecl` 加入的声明。禁止本地公理和不安全声明。依赖公理只能取自 `propext`、`Classical.choice` 和 `Quot.sound`。同名记录只接受不同模块中的定理，并核对宇宙参数、互递归组、类型和完整证明。类型和证明均用 `Expr.equal` 比较。
3. 另起进程运行已核对摘要的 `.build/repos/ptopin/Replay.lean`。基环境只导入外部依赖，拒绝任何本地模块已在其中的情况。联合重放整个本地声明集。编译器生成的 `partial` 运行时助手按模块和全名与脚本中的 `HELPERS` 核对，再逐名核对重放器的排除报告。
4. [六根闭包重放](scripts/UpperClosure.lean.in) 从入口模块的完整环境取得六个证明项，合并类型、定义体、定理证明、不透明值和所需的归纳结构及递归器规则。逐条核对同名记录。从 `mkEmptyEnvironment 0` 开始，先重建 `Eq` 与 `Quot` 所需原语，再将其余声明交给内核，逐项核对类型、值与归纳结构。遇到 `sorryAx`、额外公理、`unsafe` 或 `partial` 即失败，任何一项缺失也会失败。

## Lean 4.33.1 本地实测

共严编 880 个 `R5` 模块和 36 个桥接模块，本地导入边 1244 条。全声明审计含 20398 条记录，其中 13 个使用 `run_elab` 的模块合计 1911 条，含这些模块中的普通声明。22 个定理名多出 31 条相同记录。联合重放的 20367 个不同声明中，20348 个通过内核重放，另有 19 个逐名核对的 `._unsafe_rec` 运行时助手。

六个定理逐一报告的公理均恰为上述三条。下表按合并顺序统计新增声明，已由前面根引入的依赖只计一次。

| `R5TRExtraComplete` 中的定理 | 新增声明 |
| --- | ---: |
| `stopsAll` | 22086 |
| `perSeed` | 1391 |
| `globalWO` | 81 |
| `upper_checked` | 8199 |
| `checked_chain` | 8 |
| `upper` | 1 |

**六根合并闭包从空环境重放通过 31766 个类型和 30076 个值，跳过 0 项。** 该闭包包含证明实际引用的上游声明。实测复用了已核对来源的上游及外库编译产物，未在全新机器上从头编译这些依赖。复验依赖 Lean 内核、工具链和核查代码。源码锁本身不能认证已有二进制文件。

`.build/verify/` 中的 `compile/` 按模块保存严编日志，`audit.log` 含重复项、助手、六根类型与公理，`replay.log` 和 `closure.log` 分别记录两次重放。`graph.tsv` 的各列为首次引入该项的根、模块、类别、声明名、类型引用、值引用和结构引用。`records.tsv` 列出闭包内名称对应的全部模块记录。`modules.tsv` 统计完整导入环境，`excluded.tsv` 列出该环境中所有不安全或部分定义，均在六根证明闭包之外。
