# 证明源码与上游构建

[KP 严格上界](Proof/R5TRExtraComplete.lean)沿用原来的 916 个模块。原版 iBLP 定位的十个入口为[下界图](Proof/R5TriLowerLimit.lean)、[嵌套图](Proof/R5NewPositionGraph.lean)、[证书与最短地址](Proof/R5TriDepthShortest.lean)、[最短性](Proof/R5NewLocated.lean)、[站位条件](Proof/R5TriUpper.lean)、[逐程序比较](Proof/R5NewClock.lean)、[全域严格上界](Proof/R5NewClockComplete.lean)、[有限后继的最短地址](Proof/R5AddressFinite.lean)、[封闭性及七行候选表](Proof/R5BandGraph.lean)与[共同不动点、深度判据及极限图比较](Proof/R5BandUniform.lean)。从这十一个入口沿直接导入递归取得 2109 个本地模块，含 1849 个 `R5` 模块和 260 个桥接模块。目录 `Proof/` 是源码根，模块名不带 `Proof.` 前缀。[PROOF.sha256](PROOF.sha256) 逐文件记录原始字节的 SHA-256。

## 定义与论证出处

- **普通 BTBMS** 采用 test_alpha0 的[论文](https://github.com/zball-bz/btbms-formalization/blob/4f31c78af5b13e779a2a98c2e93db511be2ef83d/paper/BTBMS_Independent_Reconstruction_20261027.pdf)和 zball-bz 的 Lean 形式化，见[展开、种子与标准域](https://github.com/zball-bz/btbms-formalization/blob/4f31c78af5b13e779a2a98c2e93db511be2ef83d/lean/BTBMS/Expansion.lean#L194-L247)及[语法序](https://github.com/zball-bz/btbms-formalization/blob/4f31c78af5b13e779a2a98c2e93db511be2ef83d/lean/BTBMS/Statement.lean#L27-L30)。程序记法可对照 SmileLee-lyx 的 [ne-rewritten 普通版 `FS`](https://github.com/SmileLee-lyx/ne-rewritten/blob/06201a1749665a09fc67dac7cd2519bbb9bcc85b/src/notations/BM-like/BTBM.ts#L235)。
- **原版 iBLP** 的[图操作](https://github.com/hzyhhzy/laver-table-results/blob/d736642700645d84b608f9cf264a91f80889d543/iblp/030/lean/IBLP030.lean#L150-L164)和[从极限出发的地址](https://github.com/hzyhhzy/laver-table-results/blob/d736642700645d84b608f9cf264a91f80889d543/iblp/030/lean/IBLP030.lean#L14936-L14944)来自 HZY。严格初段的[秩函数](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/dependencies/IBLPShift/Ranks.lean#L120)沿用 zball-bz 的定义。
- **严格上界** 中的三类理论及截断论证参考 HZY 的 [`kp-strict.md`](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/0d3409396b9cafe8cace3dc6cb18affa051ef520/research/ordinal-comparisons-20261226/papers/iblp/kp-strict.md) 第 1、2、3、5 节。本仓库给出[所用理论的具体公理](Proof/R5AdmissibleDomainTheory.lean)和[对同一棵树的反驳与严格界](Proof/R5NewClockComplete.lean)。
- **图的比较与地址** 用到 zball-bz 的[站位](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/Station/Position.lean#L47-L54)、[最短路径检验](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/dependencies/IBLPShift/StarShortest.lean)和[030111 的秩上界](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/WeakBounds.lean#L35-L46)，以及 Phyrion 的[有限反射条件](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b4dc2463930f30eea58652e6055ad94e9380e1be/TBMS/PTO/Levels.lean#L8)与[普通森林递归展开](https://github.com/Phyrion1343/TBMS-1Y-Lean/blob/be6ab829f27091d9d98b2e09d3d5532cc7a159e2/tbms-y/btbms-lean/BFRaw.lean#L119-L139)。

论文与程序链接用于说明来源。下表另列构建直接使用的上游 Lean 快照。

## 固定输入

[上游锁](scripts/upstream-lock.json) 固定 5021 个上游模块的路径、摘要和导入。`stage` 分三组，依次为 4315、664、42 个模块。Lean 4.33.1 解析头部时计入隐式 `Init`，按首次出现顺序去重。编译选项见 `rootOptions`。

| 解包位置（相对 `.build/repos/`） | 公开快照 | 模块数 |
| --- | --- | ---: |
| `ptopin/` | [Phyrion1343/WO-PTO-Lean](https://github.com/Phyrion1343/WO-PTO-Lean/tree/b4dc2463930f30eea58652e6055ad94e9380e1be) `b4dc2463930f30eea58652e6055ad94e9380e1be` | 2144 |
| `iblp_latest/` | [zball-bz/IBLP-PTO-Lean](https://github.com/zball-bz/IBLP-PTO-Lean/tree/22a16f5008816ea8c52de9e37b3748202c3b0102) `22a16f5008816ea8c52de9e37b3748202c3b0102` | 2248 |
| `IBLP030.lean` | [hzyhhzy/laver-table-results 中的单文件](https://github.com/hzyhhzy/laver-table-results/blob/d736642700645d84b608f9cf264a91f80889d543/iblp/030/lean/IBLP030.lean) `d736642700645d84b608f9cf264a91f80889d543` | 1 |
| `tb1/` | [Phyrion1343/TBMS-1Y-Lean](https://github.com/Phyrion1343/TBMS-1Y-Lean/tree/be6ab829f27091d9d98b2e09d3d5532cc7a159e2) `be6ab829f27091d9d98b2e09d3d5532cc7a159e2` | 617 |
| `btb/` | [zball-bz/btbms-formalization](https://github.com/zball-bz/btbms-formalization/tree/4f31c78af5b13e779a2a98c2e93db511be2ef83d) `4f31c78af5b13e779a2a98c2e93db511be2ef83d` | 11 |

所有 WO-PTO 模块、`Replay.lean` 和 `lake-manifest.json` 均来自 `ptopin`。普通 BTBMS 使用 `btb/lean/BTBMS/` 下的 `Syntax`、`Expansion`、`Mahlo`、`Statement`、`Plan.Spine`、`Plan.U1` 至 `Plan.U5` 及 `Main`。各上游作品保留原许可。

`treeSHA256` 的计算先去掉归档的单一顶层目录，再按相对路径排序，将每个普通文件的小写十六进制 SHA-256、两个空格、以 `/` 分隔的路径和换行符依次拼成 UTF-8 字节串，最后对全串取 SHA-256。`IBLP030.lean` 和各模块按原始文件字节核对。`replaySHA256` 单独固定重放器。

## 复建步骤

在新的仓库副本根目录使用 Bash、Python 3.12 或更新版本、Lean 4.33.1 和支持符号链接的文件系统。下载需要 curl，从头准备外部库还需要 Lake 和 Git。按 [lean-toolchain](lean-toolchain) 配好 Lean 后执行下列命令。

```bash
set -e
unset LEAN_PATH LEAN_SRC_PATH
sha256sum -c --quiet PROOF.sha256
python3 -B scripts/prepare.py
python3 -B scripts/build-upstream.py --check
```

[准备脚本](scripts/prepare.py) 按提交号下载四个归档和一个单文件到 `.build/inputs/`。摘要及外库版本清单通过后，才生成 `.build/repos/`。离线可将 `ptopin.tgz`、`iblp_latest.tgz`、`tb1.tgz`、`btb.tgz` 和 `IBLP030.lean` 放入 `.build/inputs/`，以 `python3 -B scripts/prepare.py --inputs .build/inputs` 代替下载。已有 `.build/repos/` 时改用 `python3 -B scripts/prepare.py --check-only`。`build-upstream.py --check` 另核验导入和无环性，追加 `--list` 可列出全部模块名。

在单独目录内使用已核验的 Lake 清单构建外库。保留原清单和固定版本。`externalRevisions` 记录 11 个外库的提交，包括 mathlib `eba3d887fc52c98627f4b81507c0efc3096e91b9`。

```bash
mkdir .build/deps
cp .build/repos/ptopin/{lakefile.toml,lake-manifest.json,lean-toolchain} .build/deps/
(
  cd .build/deps
  lake build Mathlib ConstructibleUniverse YesMetaZFC
)
cmp .build/repos/ptopin/lake-manifest.json .build/deps/lake-manifest.json
export MATHLIB="$PWD/.build/deps/.lake/packages/mathlib"
libs=("$PWD"/.build/deps/.lake/packages/*/.lake/build/lib/lean/)
export LIBS="$(IFS=:; echo "${libs[*]}")"
```

已有同版可信外库时，也可直接设置 `MATHLIB` 为 mathlib 源码根目录，`LIBS` 为用冒号分隔的外库产物绝对目录。工具链与这些编译产物须可信，清单只核对提交。`LIBS` 中不要混入本地证明或上游的旧产物。保持路径有效直到验证结束。

```bash
python3 -B scripts/build-upstream.py -j 4
python3 -B scripts/verify.py -j 8
```

[上游构建脚本](scripts/build-upstream.py) 要求 `.build/upstream/` 为空或尚不存在。若外库仅缺 `Mathlib.SetTheory.Cardinal.Cofinality.Club`，脚本从 `MATHLIB` 补编。另需 `R4LogicStandard` 直接导入的 `Mathlib.Logic.Godel.GodelBetaFunction`。成功后 `.build/upstream/upstream-modules.txt` 列出全部 5021 项。可先用 `--target BTBMS.Expansion --out .build/sample` 试编上游子集。最后一条命令单独验证本地证明，使用 `.build/repos/ptopin/Replay.lean`，产物在 `.build/proof/` 和 `.build/verify/`。内存不足可调低并发数。
