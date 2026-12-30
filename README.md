# 普通 BTBMS 的良序性与严格上界

普通 BTBMS 的全部标准有限式按语法序构成良序。记它的序型为 <i>B</i>。本仓库用 Lean 4 证明了两个严格上界，分别用集合论的可证良序范数和原版 iBLP 的具体地址表示。

**定义与证明来源。** 普通 BTBMS 见 test_alpha0 的[论文](https://github.com/zball-bz/btbms-formalization/blob/4f31c78af5b13e779a2a98c2e93db511be2ef83d/paper/BTBMS_Independent_Reconstruction_20261027.pdf)和 zball-bz 的[标准域定义](https://github.com/zball-bz/btbms-formalization/blob/4f31c78af5b13e779a2a98c2e93db511be2ef83d/lean/BTBMS/Expansion.lean#L240-L247)。原版 iBLP 采用 HZY 的[图操作](https://github.com/hzyhhzy/laver-table-results/blob/d736642700645d84b608f9cf264a91f80889d543/iblp/030/lean/IBLP030.lean#L150-L164)和 zball-bz 的[秩函数](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/dependencies/IBLPShift/Ranks.lean#L120)。 严格上界中处理非标准模型的截断论证参考了 [HZY 的论文](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/0d3409396b9cafe8cace3dc6cb18affa051ef520/research/ordinal-comparisons-20261226/papers/iblp/kp-strict.md)。详见[证明范围与所用版本](SOURCES.md#定义与论证出处)。

## 原版 iBLP 中的位置

记 <i>R</i>(<i>X</i>) 为原版 iBLP 中严格小于图 <i>X</i> 的标准图所成的序型。[`ordinary_strict`](Proof/R5NewClockComplete.lean#L27-L28) 证明普通 BTBMS 的全序型严格小于 <i>R</i>(0302)。结合两个有明确地址的下界图，得到

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/readme-03-dark.svg">
    <img alt="R(030111) &lt; R(L) &lt; R(N) &lt; B ≤ σ &lt; R(0302)." src="equations/readme-03-light.svg">
  </picture>
</p>

这里的 σ 是[三类理论 <i>S</i>](Proof/R5AdmissibleDomainTheory.lean#L12-L24) 的可证良序范数。[`strict_upper`](Proof/R5NewClockComplete.lean#L25) 证明 <i>B</i> ≤ σ &lt; <i>R</i>(0302)。关键在于把所有证明头放在同一棵树里，通过一次有限反驳为整棵树的序型取得统一的界。由此得到 `0302` 的一个[真子项](Proof/R5NewClockComplete.lean#L31-L36)，其秩已经足以容纳整棵树的序型。

[下界图 <i>L</i> 的地址](PLACEMENT.md#严格下界的地址)和[更高的图 <i>N</i>](PLACEMENT.md#再往上的两张图)给出两处具体参照。[`optimum`](Proof/R5NewLocated.lean#L73) 证明秩为 <i>B</i> 和 <i>B</i> + 1 的两张图都有从 `Limit` 出发的全局最短地址。[定位导读](PLACEMENT.md) 展开了上下界的证明，并说明如何从唯一的无限证书读取地址。

**全序型的封闭性。** 普通 BTBMS 的全序型满足 [ω<sup><i>B</i></sup> = <i>B</i>](Proof/R5PosDeepEpsilon.lean#L79)。从任意 α &lt; <i>B</i> 出发，反复取严格更大的第一个 ε 数，所有有限次迭代的[上确界](Proof/R5PosDeepLimit.lean#L122)仍严格小于 <i>B</i>。

**二十一行下界。** 在十九行图 <i>N</i> 后添加 (7,20)/1、(20,21)/1 两行得到 <i>H</i>。它的秩比从 <i>R</i>(<i>N</i>) 出发的上述上确界更高，且[同时小于 <i>B</i> 和 <i>R</i>(03011)](Proof/R5BandGraph.lean#L18-L23)。[图的地址与秩界](PLACEMENT.md#重复连接第七点)给出了具体计算。

从 `030` 可达、秩恰为 <i>B</i> 的图，前七行只有[至多 45 种候选](PLACEMENT.md#等秩图的前七行)。

## 普通种子间的界与 03011

每个普通标准式 x 都有一张[等秩的原版图](Proof/R5PosUniformTranslate.lean#L53-L69)。沿 x 的首指针计算的深度，恰好给出第一个严格超过 x 的普通种子编号。由此，[与 03011 的三种次序](PLACEMENT.md#用普通式的深度比较-03011)分别等价于相应截段上的深度有界性条件。逐式选图使用超限删除表，实际次序仍未判定。

[相邻种子之间的共同不动点](PLACEMENT.md#共同不动点的统一界)给出两族迭代运算的统一严格上界。从十九行图 <i>N</i> 出发，第二族的首个更大共同不动点有[具体生成串](PLACEMENT.md#共同不动点的生成串)，且严格低于二十一行图 <i>H</i> 的秩。

## 从一个地址算出后继地址

给定从 `030` 出发、通过原版最短路检验的非空地址，[`upgrade`](Proof/R5AddressRun.lean#L61-L70) 只计算有限图，就能给出秩增加 1 的图的最短地址。新地址保留原串最后一步之前的所有下标。例如，`0302` 的后继地址为 `030300` 后接 16 个 `1`，从 `Limit` 算起最少 22 步。

对普通 BTBMS，给定 <i>B</i> 的最长稳定地址，反复运行这个程序可以得到每个 <i>B</i> + <i>n</i> 的[全局最短地址](Proof/R5AddressFinite.lean#L44-L49)，其中 <i>n</i> 是任意自然数。这些秩都严格小于 <i>R</i>(0302)。[计算规则与实例](PLACEMENT.md#后继地址的有限算法)说明怎样由给定的起始地址算出所有后续地址。

## 集合论上界

[`R5TRExtraComplete.upper`](Proof/R5TRExtraComplete.lean#L54) 同时给出普通 BTBMS 的良序证明和严格上界

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/readme-01-dark.svg">
    <img alt="B &lt; ∣KP + Ω(ω_1 + 1)∣_(WO)." src="equations/readme-01-light.svg">
  </picture>
</p>

**左端**取 `BTBMS.Std` 上的语法序 `BTBMS.Std.lt`，不计形式顶元。标准式从各个种子 `seed m` 出发经有限次展开得到。同一式即使有多条生成历史也只算一次。

**右端**取理论能证明良序的实际递归呈示的序型上确界。良序句指定域与比较程序。理论 <i>U</i> 以 <i>K</i> = KP<sub>ω</sub> + ∃ω<sub>1</sub> 为基础，加上[一条枚举图公理](Proof/R5UpperEnumerationSentence.lean#L101)。

记 ω<sub>1</sub> 为环境模型中的第一不可数序数。用 Ω 从下标 0 起严格递增地枚举可容许序数。公理要求枚举到 Ω(ω<sub>1</sub> + 1)，因此末下标为 ω<sub>1</sub> + 1，枚举图的定义域为 ω<sub>1</sub> + 2。

**可容许层的刻画。** [补充证明](EQUIVALENCE.md) 给出 Ω(ω<sub>1</sub>) = ω<sub>1</sub>，因此 Ω(ω<sub>1</sub> + 1) 是严格高于 ω<sub>1</sub> 的第一个可容许序数。记 <i>D</i><sub>1</sub> 为 <i>K</i> 加上“存在一个高于 ω<sub>1</sub> 的可容许序数”。Lean 已证明 <i>U</i> ⇒ <i>D</i><sub>1</sub>。补充稿给出反向的纸面证明，得到 ∣<i>D</i><sub>1</sub>∣<sub>WO</sub> = ∣<i>U</i>∣<sub>WO</sub>。

## 集合论上界中的严格号

对每个种子生成的闭初段，先构造可以逐步核验的程序。如果归纳在模型中失败，就可以在模型中构造一条沿原展开程序运行的无限轨迹。[终止证明](Proof/R5TRExtraComplete.lean#L18) 把轨迹上的下降列逐行传递，直到进入没有可读槽的空行，得到矛盾。各个初段合起来覆盖全域。

取这些初段的序型上确界，得到 <i>B</i> ≤ ∣<i>S</i>∣<sub>WO</sub>。再将 <i>S</i> 中每份可证的良序呈示及其证明编码为一个证明头。所有证明头共用一个空根。在整棵树的 Kleene–Brouwer 序中，空根是最大元，其前面的初段已经容纳全部呈示。若这个初段的序型为 <i>r</i>，整棵树的序型就是 <i>r</i> + 1。理论 <i>U</i> 能证明该序为良序，所以

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/readme-02-dark.svg">
    <img alt="B ≤ ∣S∣_(WO) ≤ r &lt; r + 1 ≤ ∣U∣_(WO)." src="equations/readme-02-light.svg">
  </picture>
</p>

## Lean 入口

- [`upper`](Proof/R5TRExtraComplete.lean#L54) 一并给出良序见证和严格界，右端采用 `KNamed` 加上 `Sentence.existsGraph`。
- [`globalWO`](Proof/R5TRExtraComplete.lean#L32) 可直接使用的普通全域良序证明。
- [`upper_checked`](Proof/R5TRExtraComplete.lean#L35) 在指定的良序证明 `globalWO` 下给出可直接使用的严格上界。
- [`checked_chain`](Proof/R5TRExtraComplete.lean#L41) 保留根的位置、整序型和两个集合论理论对同一呈示的证明。
- [`perSeed`](Proof/R5TRExtraComplete.lean#L30) 每个外部自然数各有一份初段程序及 <i>S</i> 中的证明。
- [`stopsAll`](Proof/R5TRExtraComplete.lean#L18) 对 <i>m</i> ≥ 2 排除满足指定条件的模型内原生轨迹。

[证明导读](PROOF.md) · [原版 iBLP 定位](PLACEMENT.md) · [理论等价性](EQUIVALENCE.md) · [构建说明](BUILD.md) · [来源清单](SOURCES.md)
