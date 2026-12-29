# 普通 BTBMS 的良序性与严格上界

[主定理 `R5TRExtraComplete.upper`](Proof/R5TRExtraComplete.lean#L54) 在 Lean 中同时给出普通 BTBMS 全部标准有限式的良序证明和序型 <i>B</i> 的严格上界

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

## 证明概要

**终止。** 对每个种子截出的闭初段，证明先构造带有有限核验的域程序。假如该呈示的归纳在模型里失败，就能在同一个模型内得到一条逐步执行原展开程序的无限轨迹。沿这条轨迹登记实际出现的列，逐级检验可用于递归的顺序。到末级时，从实际选出的下降列发出一次请求。这次请求对应的首行必须有下降列，而逐步传递却会把下降列带到已经没有可读槽的空行。这就排除了反例。各闭初段覆盖全域。

**严格号。** 逐段取上确界给出 <i>B</i> ≤ ∣<i>S</i>∣<sub>WO</sub>，其中 <i>S</i> 是证明各段良序的三类理论。再把 <i>S</i> 的每份可证呈示和相应证明编码成证明头，放到一棵树的同一个空根之下。整棵树的 Kleene–Brouwer 序保留空根作最大元。证明还在 <i>U</i> 中核实这份树序良序。若根前的序型为 <i>r</i>，则

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/readme-02-dark.svg">
    <img alt="B ≤ ∣S∣_(WO) ≤ r &lt; r + 1 ≤ ∣U∣_(WO)." src="equations/readme-02-light.svg">
  </picture>
</p>

## 普通 BTBMS 在原版 iBLP 中的位置

[下界定理 `R5TriLower.final`](Proof/R5TriLowerLimit.lean#L94) 和[上界定理 `R5NewClock.bound`](Proof/R5NewClock.lean#L40) 对同一个 <i>B</i> 无条件证明

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/readme-03-dark.svg">
    <img alt="R(030111) &lt; diagonalRank(R(030111)) &lt; R(L) &lt; R(N) &lt; B ≤ R(0302)." src="equations/readme-03-light.svg">
  </picture>
</p>

<i>R</i>(<i>X</i>) 是原版 iBLP 标准图 <i>X</i> 的严格初段序型。<i>L</i> 有[从 0302 出发的明确下标串](PLACEMENT.md#严格下界的地址)，其秩还满足 <i>R</i>(<i>L</i>) &lt; <i>R</i>(03011)。[更高的图 <i>N</i> ](Proof/R5NewPositionGraph.lean#L111) 也有明确地址。<i>R</i>(<i>N</i>) &lt; <i>R</i>(03011)。

[定位与证书](PLACEMENT.md) 说明怎样用[唯一的无限证书](Proof/R5TriDepthCheck.lean#L171)判断从 030 可达的图 <i>X</i> 是否满足 <i>B</i> &lt; <i>R</i>(<i>X</i>)。[`R5NewLocated.optimum`](Proof/R5NewLocated.lean#L73) 无条件给出秩为 <i>B</i> 和 <i>B</i> + 1 的两图的全局最短地址性质。[无条件的 22 步最短地址](Proof/R5TriDepthShortest.lean#L158) 到达的是 0302 的后继图。

## 在 Lean 中阅读

阅读 KP 严格上界只需导入 `R5TRExtraComplete`。下列声明都在同名命名空间内，无需另给数学前提。

| 入口 | 结论 |
| --- | --- |
| [`upper`](Proof/R5TRExtraComplete.lean#L54) | 一并给出良序见证和严格界，右端采用 `KNamed` 加上 `Sentence.existsGraph` |
| [`globalWO`](Proof/R5TRExtraComplete.lean#L32) | 可直接使用的普通全域良序证明 |
| [`upper_checked`](Proof/R5TRExtraComplete.lean#L35) | 固定 `globalWO` 后的比较 `R5AdmissibleDomain.B globalWO < Bare.pto R5UpperEnumeration.UNamed` |
| [`checked_chain`](Proof/R5TRExtraComplete.lean#L41) | 保留根的位置、整序型和两个集合论理论对同一呈示的证明 |
| [`perSeed`](Proof/R5TRExtraComplete.lean#L30) | 每个外部自然数各有一份初段程序及 <i>S</i> 中的证明 |
| [`stopsAll`](Proof/R5TRExtraComplete.lean#L18) | 对 <i>m</i> ≥ 2 排除满足指定条件的模型内原生轨迹 |

[证明导读](PROOF.md) 解释种子 0,1、模型中的程序、末级矛盾及右端理论。[构建说明](BUILD.md) 和[来源清单](SOURCES.md) 供复验时查阅。

原版 iBLP 的主要入口包括 [`R5TriLowerLimit`](Proof/R5TriLowerLimit.lean)、[`R5TriDepthShortest`](Proof/R5TriDepthShortest.lean)、[`R5TriUpper`](Proof/R5TriUpper.lean) 和 [`R5NewClock`](Proof/R5NewClock.lean)。[定位导读](PLACEMENT.md) 列出各定理的前提和上游来源。

原版 iBLP 下界只比较具体图的秩与 <i>B</i>。确定 <i>B</i> 的精确值和证明 KP 下界 ∣<i>K</i>∣<sub>WO</sub> &lt; <i>B</i> 都需要另外的论证。
