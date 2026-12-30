# 普通 BTBMS 在原版 iBLP 中的位置

这里 <i>B</i> 是[普通 BTBMS 全部标准有限式](Proof/R5AdmissibleDomainOrder.lean#L9-L19)的序型，不计形式顶元，也不按生成历史重复计数。ρ<sub><i>B</i></sub>(<i>x</i>) 是严格小于 <i>x</i> 的标准式所成的序型。原版 iBLP 取 <i>D</i> = 030，<i>Q</i> = 0302，<i>H</i> = 0303。对从 <i>D</i> 可达的图 <i>X</i>，<i>R</i>(<i>X</i>) 是严格小于 <i>X</i> 的标准图所成的序型。

记 <i>J</i> = 030111，δ 为 [`diagonalRank`](Proof/OrdinalBridge/CellRanks.lean#L101-L103)，σ 为[三类理论 <i>S</i>](Proof/R5AdmissibleDomainTheory.lean#L12-L24) 的可证良序范数。把[图 <i>L</i> 的下界](Proof/R5TriLowerLimit.lean#L94)、[嵌套图的秩界](Proof/R5NewPositionGraph.lean#L111)和[全域严格上界](Proof/R5NewClockComplete.lean#L25-L28)合起来，得到

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/placement-01-dark.svg">
    <img alt="R(J) &lt; δ(R(J)) &lt; R(L) &lt; R(N) &lt; B ≤ σ &lt; R(Q)，且 R(N) &lt; R(03011)。" src="equations/placement-01-light.svg">
  </picture>
</p>

- [`by_Q`](Proof/R5TriLowerLimit.lean#L28) 核实从 <i>Q</i> 到 <i>L</i> 的生成路径。[更高的图](#再往上的两张图)也有明确地址。
- [`certificate`](Proof/R5TriDepthCheck.lean#L171) 和 [`check_bit`](Proof/R5TriDepthCheck.lean#L195) 给出唯一的无限证书。给定证书即可查询 <i>B</i> &lt; <i>R</i>(<i>X</i>) 是否成立。
- [`optimum`](Proof/R5NewLocated.lean#L73) 给出从 `Limit` 到秩为 <i>B</i> 和 <i>B</i> + 1 的两图的最短地址规则。[`plus_optimal`](Proof/R5TriDepthShortest.lean#L158) 证明 <i>Q</i> 的后继图有一条 22 步最短地址。
- [`first_support`](Proof/R5NewClockComplete.lean#L23) 和 [`first_cut`](Proof/R5NewClockComplete.lean#L31) 用同一个有限反驳下标为整棵受检树确定 <i>Q</i> 下方的严格界。

## 严格下界的地址

地址 0<i>w</i> 表示 `IBLP.WF030.fromLimit 0 w`，<i>X</i>&#91;<i>u</i>&#93; 表示从 <i>X</i> 起按串 <i>u</i> 逐项应用 `IBLP.op`。相邻数字各是一个下标，1<sup><i>k</i></sup> 表示连续 <i>k</i> 个下标 1。令

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/placement-02-dark.svg">
    <img alt="s = 012000 1^(10) 2003001212121202002000 1^(12),   L = Q[s 2 1^9 200001]." src="equations/placement-02-light.svg">
  </picture>
</p>

从 <i>Q</i> 出发共走 66 步，前两步给出 <i>Q</i>&#91;0&#93;&#91;1&#93; = 03011。[`branch`](Proof/R5TriLowerGraph.lean#L15-L16) 与 [`suffix`](Proof/R5TriLowerLimit.lean#L19) 列出各个下标。[`word`](Proof/R5TriLowerLimit.lean#L21) 从 `Limit` 核对全串，[`by_Q`](Proof/R5TriLowerLimit.lean#L28) 从 <i>Q</i> 核对后缀，终点都是 [`limitGraph`](Proof/R5TriLowerLimit.lean#L14-L17)。

写 <i>J</i> = 030111，以 δ 表示 [`OrdinalBridge.diagonalRank`](Proof/OrdinalBridge/CellRanks.lean#L101-L103)。它是[各级函数](Proof/OrdinalBridge/CellRanks.lean#L46-L48) ℓ<sub><i>j</i>+2</sub> 的逐点上确界。ℓ<sub>0</sub>(<i>x</i>) 取严格大于 <i>x</i> 的最小 ε 数，ℓ<sub><i>k</i>+1</sub>(<i>x</i>) 取 ℓ<sub><i>k</i></sub> 从 <i>x</i> 开始迭代 <i>n</i> + 2 次所得各值的上确界，其中 <i>n</i> 遍历自然数。[`words`](Proof/R5TriLowerGraph.lean#L21) 核对 <i>J</i> 和对角图的地址，[`old`](Proof/R5TriLowerGraph.lean#L46) 用[对角图的秩等式](Proof/OrdinalBridge/CellRanks.lean#L121)比较实际图。接入 [Z](Proof/R5TriLowerGraph.lean#L17-L19) 和 [T](Proof/R5TriLowerLadder.lean#L15-L24) 后，`final` 保留了如下各步

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/placement-03-dark.svg">
    <img alt="R(J) &lt; δ(R(J)) &lt; R(Z) &lt; R(T) &lt; R(L),   R(L) ≤ Θ &lt; A &lt; ρ_B(tip) &lt; B." src="equations/placement-03-light.svg">
  </picture>
</p>

**普通侧的截点。** [`tip`](Proof/R5KLowerGapRestart.lean#L9) 是从 `seed 4` 按[固定下标串](Proof/R5KLowerGapCut.lean#L18)展开得到的标准式，[`native` 与 `star_lt`](Proof/R5KLowerGapCut.lean#L39-L46) 核对路径和严格比较。[`FairRun.route`](Proof/R5KLowerRestartFair.lean#L168) 在各阶段保留旧名字。去掉末名，以 <i>A</i> 表示余下名字序中[最后一个名字](Proof/R5KGraphCeilingTop.lean#L50-L64) `graph.a` 的秩。令 <i>h</i><sub><i>m</i></sub> 为第 <i>m</i> 档边的右端点秩的[最小值](Proof/R5KGraphCeilingGate.lean#L16-L29)，Θ = sup<sub><i>m</i></sub><i>h</i><sub><i>m</i></sub>。名字序的良序性来自 [`globalWO`](Proof/R5TRExtraComplete.lean#L32) 给出的 `tip` 可及性，见 [`ord`](Proof/R5KBandsIterateGlobal.lean#L14-L17)。

**为什么能得到严格号。** 令 <i>S</i><sub><i>i</i></sub> 为 `stage i`。[`zero_stage` 与 `next_stage`](Proof/R5TriLowerLimit.lean#L40-L45) 从 <i>S</i><sub>0</sub> = <i>T</i> 开始，每次追加点列为 (0,1,7,25 + <i>i</i>) 的周期二行。[`actual`](Proof/R5TriLowerLimit.lean#L56) 证明 <i>L</i>&#91;<i>i</i> + 2&#93; = <i>S</i><sub><i>i</i>+2</sub>。这些图的秩[严格递增且共尾于 <i>R</i>(<i>L</i>) ](Proof/R5TriLowerLimit.lean#L80-L92)。

[有限反射](Proof/R5TriLowerStatic.lean#L28)将标签和测试点放在同一批请求中，保持所用标签的价格不变。[`local_room`](Proof/R5TriLowerRoom.lean#L34) 先选一个界，使它对符合条件的整族图都成立。[`block_works`](Proof/R5TriLowerAnchor.lean#L46) 由此控制 <i>T</i> 在 <i>J</i> 后的十八行。[`decorated`](Proof/R5TriLowerAnchor.lean#L85) 按附加图的秩归纳，[`works_wrap`](Proof/R5TriLowerSocket.lean#L68) 在同一个较早名字之下控制所有有限次重复。每添加一行，所需参数从 <i>k</i> 增至 <i>k</i> + 3。由 [`charging`](Proof/R5TriLowerLimit.lean#L33) 和 [`stage_lt`](Proof/R5TriLowerLimit.lean#L68) 得

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/placement-04-dark.svg">
    <img alt="R(S_i) &lt; h_(9+6i) &lt; Θ, R(L) = supiR(S_(i+2)) ≤ Θ." src="equations/placement-04-light.svg">
  </picture>
</p>

取上确界只得到弱号。[`R5KGraphCeiling.strict`](Proof/R5KGraphCeilingTop.lean#L80) 在 `graph.a` 之前另找一个秩至少为 Θ 的名字，给出 Θ &lt; <i>A</i>。[`ordinary`](Proof/R5KBandsIterateGlobal.lean#L36) 进一步证明去掉末名后的整个名字序的序型严格小于 ρ<sub><i>B</i></sub>(tip)。

## 再往上的两张图

把下标串连写，1<sup><i>j</i></sup> 表示连续 <i>j</i> 个下标 1。令

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/placement-05-dark.svg">
    <img alt="w = 030112000 1^(10) 2003001212121202002000, M = w1^(12), N = w1^(11)." src="equations/placement-05-light.svg">
  </picture>
</p>

[`word` 与 `word'`](Proof/R5NewPositionGraph.lean#L19-L24) 核对这两个地址。名称 `lineLimit` 指 <i>M</i>，`nested` 指 <i>N</i>。在 <i>N</i> 的基本列中，每一项都把前一层嵌入新的有限图。[`actual`、`cofinal` 与 `strict`](Proof/R5NewPositionGraph.lean#L40-L72) 核验实际展开、共尾性和严格递增性。[`result`](Proof/R5NewPositionGraph.lean#L111) 证明

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/placement-06-dark.svg">
    <img alt="R(L) &lt; R(M) &lt; R(N) &lt; B, R(N) &lt; R(03011)." src="equations/placement-06-light.svg">
  </picture>
</p>

## 加法与右乘封闭给出的下界

设 α、β 都严格小于普通 BTBMS 全序型 <i>B</i>。则 α + β、α · ω 和 α · ω<sup>ω</sup> 也都严格小于 <i>B</i>。三个结论分别见 [`principal`](Proof/R5PosPrincipal.lean#L85)、[`times_omega`](Proof/R5PosOmega.lean#L131) 和 [`times_omega_pow_omega`](Proof/R5PosTower.lean#L272)。

**固定一个普通上界。** 从[种子的两个独立副本](Proof/R5PosDouble.lean)出发，把右侧副本的每个非空展开步骤[平移到前缀之后](Proof/R5PosLift.lean)。由此得到严格初段的[保序嵌入](Proof/R5PosPrincipal.lean)和加法估计。再取非零种子 s，记 T(s) 为在末尾增加父号 1 的单裸头列所得的式子。这个父号从 1 开始编号。令 H 为在 T(s) 后增加父号 3 的单裸头列所得的式子。它是标准式，且其第 m 个子项是从 s 连续做 m + 1 次 T 所得的式子。

[每两次 T 的估计](Proof/R5PosTower.lean)给出 ρ(s) · ω<sup>k</sup> ≤ ρ(T<sup>2k</sup>(s))。这些有限项都低于 H。取上确界得 ρ(s) · ω<sup>ω</sup> ≤ ρ(H)，再由 H 的标准性得到 ρ(H) &lt; <i>B</i>。最后用种子共尾性把结论推广到所有 α &lt; <i>B</i>。

**两张更高的可达图。** 在十九行图 <i>N</i> 之后先添一行 (1,20)/1，记为 <i>N</i><sub>ω</sub>。再添 (20,21)/1，记为 <i>N</i><sub>ω<sup>ω</sup></sub>。两个下标均表示秩的右乘因子。

| 图 | 从 <i>N</i> 的地址删去最后一步后，依次追加 | 秩 |
| --- | --- | --- |
| [第一张](Proof/R5PosGraph.lean#L19-L28) | `20000`，八个 `1` | <i>R</i>(<i>N</i>) · ω |
| [第二张](Proof/R5PosTowerGraph.lean#L16-L27) | `20000`，七个 `1`，`2`，十七个 `0`，`1` | <i>R</i>(<i>N</i>) · ω<sup>ω</sup> |

两图的秩[依次严格增加](Proof/R5PosTowerGraph.lean#L55-L58)，并且都严格小于 <i>B</i> 和 <i>R</i>(03011)。前一个严格界用到了普通全域的封闭性，后一个严格界来自原版图的比较。

## ε 数与极限封闭

当 α、β &lt; <i>B</i> 时，[α · ω<sup>β</sup> &lt; <i>B</i>](Proof/R5PosDeepEpsilon.lean#L61)。由此证明 [ω<sup><i>B</i></sup> = <i>B</i>](Proof/R5PosDeepEpsilon.lean#L79)。令 E(α) 为严格大于 α 的首个 ε 数，L(α) 为从 α 开始反复用 E 所得序列的上确界。对任意 α &lt; <i>B</i>，都有

- [E(α) &lt; <i>B</i>](Proof/R5PosDeepNext.lean#L49)。
- [L(α) &lt; <i>B</i>](Proof/R5PosDeepLimit.lean#L122)。

第二个严格号来自[同一标准式对全部有限次迭代的控制](Proof/R5PosDeepLimit.lean)。该标准式本身的秩严格低于 <i>B</i>，故取上确界后仍有余量。

在 <i>N</i> 之后添加 (0,1,20)/1 得到 <i>N</i><sub>E</sub>，再添加 (20,21)/1 得到 <i>N</i><sub>L</sub>。这两张图的秩依次恰为 E(<i>R</i>(<i>N</i>)) 和 L(<i>R</i>(<i>N</i>))。它们都高于前述的右乘扩展，且严格低于 <i>B</i> 和 <i>R</i>(03011)。见[两条地址](Proof/R5PosDeepGraph.lean#L18-L22)和[秩比较](Proof/R5PosDeepGraph.lean#L34-L42)。图秩公式分别用到了 zball-bz 的 [`after_eq`](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/dependencies/IBLPShift/Epsilon.lean#L70) 与 [`peak_type`](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/dependencies/IBLPShift/Tower.lean#L115)。
## 重复连接第七点

把 <i>N</i><sub>L</sub> 的末两行换成 (7,20)/1、(20,21)/1，得到二十一行图 <i>H</i>。下表三行都从 <i>N</i> 的地址删去最后一步，再接上所列下标。0 和 1 的重复次数分别写明。

| 图 | 追加下标 | 证明 |
| --- | --- | --- |
| <i>N</i><sub>E</sub> | `20000`，七个 `1` | [地址](Proof/R5PosDeepGraph.lean#L18-L22) |
| <i>N</i><sub>L</sub> | `20000`，六个 `1`，`2`，十一个 `0`，`1` | [地址](Proof/R5PosDeepGraph.lean#L18-L22) |
| <i>H</i> | `20000`，五个 `1`，`2`，十七个 `0`，`1` | [地址](Proof/R5BandLimit.lean#L14-L24) |

<i>H</i> 的第 <i>i</i> + 2 个子图在 <i>N</i> 后面连续增加 <i>i</i> + 2 行。每行都从第七点连向新点。这个计算由 zball-bz 的[重复连接公式](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/dependencies/TR/Latch.lean#L104-L110)及本仓的[逐层恒等式](Proof/R5BandLimit.lean#L26-L42)给出。这里和前表都从下标 0 开始计。

每增加一层，先在较低层留出严格余量，再对所有有限复制次数取统一界。[逐层归纳](Proof/R5BandSeries.lean#L73-L99)得到每张有限图的秩严格小于 Θ。[极限处](Proof/R5BandLimit.lean#L44)得到 <i>R</i>(<i>H</i>) ≤ Θ。再用上文的 Θ &lt; <i>A</i> &lt; <i>B</i> 和原版图上的直接比较，得到[两个严格界](Proof/R5BandGraph.lean#L15-L23)。

- <i>R</i>(<i>N</i><sub>L</sub>) &lt; <i>R</i>(<i>H</i>) ≤ Θ &lt; <i>B</i>。
- <i>R</i>(<i>H</i>) &lt; <i>R</i>(03011)。

## 等秩图的前七行

令 U = `03011`，P = `0301`，X 为从 `030` 可达且秩恰为 <i>B</i> 的图。把 U 的下标 2 子图截到七行，再连续 i 次取下标 1，记结果为 [D<sub>i</sub>](Proof/R5PosWindow.lean#L15)。使用[七行图表中的 `cut`](Proof/OrdinalBridge/Cuts.lean)，[`seven`](Proof/R5PosDeepGraph.lean#L100-L109) 给出至多 45 个候选。

| <i>B</i> 的位置 | X 的前七行，行数不足时取整图 |
| --- | --- |
| <i>B</i> &lt; <i>R</i>(U) | D<sub>0</sub> 至 D<sub>11</sub> |
| <i>B</i> = <i>R</i>(U) | 整图就是 U |
| <i>R</i>(U) &lt; <i>B</i> | `cut i`，1 ≤ i ≤ 34，i ≠ 17, 18 |

第一种情形中，取 i = 11 时 X 还保留 <i>N</i> 的前八行。第三种情形中，取 i = 34、16 时分别令 Y = U、P。X 必须以 `closedTop Y` 开头，或以 `peak Y` 开头且严格更长。这两种扩展先共同添加一行 (0,1,7)/1，再分别添加 (0,1,7,8)/2 或 (7,8)/1。见[上侧分类](Proof/R5PosDeepGraph.lean#L73-L99)及原版的 [`closedTop`](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/dependencies/IBLPShift/Peak.lean#L10) 和 [`peak`](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/dependencies/IBLPShift/Tower.lean#L16) 定义。

关键是[严格排除区间](Proof/R5PosDeepGraph.lean#L30-L32)。若 Y 非空且 `peak Y` 从 `030` 可达，则 <i>R</i>(Y) &lt; <i>B</i> 当且仅当 <i>R</i>(`peak Y`) &lt; <i>B</i>。因此 <i>B</i> 不落在左开右闭的 (<i>R</i>(Y), L(<i>R</i>(Y))] 内。这排除了 U 和 P 之上的两处边界。另见[终图和正下标转折点的限制](Proof/R5PosDeepGraph.lean#L124-L135)。

## 用普通式的深度比较 03011

记 p<sub>n</sub> 为普通种子 `BTBMS.seed (n+1)` 的秩。在普通标准式 x 的编码中删去首列，从 k = 1 开始检查余式首列的首项。指针为 k 时，进入该项的嵌套式，令 k 增加 1 并继续。遇到空列、空式或不匹配的指针时停止。记成功进入的次数为 d(x)。[深度定理](Proof/R5PosUniformDecode.lean#L115-L125)给出

**ρ(x) &lt; p<sub>n</sub> 当且仅当 d(x) ≤ n。**

由[逐式构造](Proof/R5PosUniformTranslate.lean)，每个普通标准式 x 对应一张实际可达的图 I(x)，秩恰为 ρ(x)。这一步借助下文的超限删除表选择有限轨迹，尚无从 x 计算这条轨迹的算法。可达图 X 的秩小于 <i>B</i> 当且仅当它是唯一一个普通标准式的像。

用 Q(X) 表示以下有界性条件。在所有 I(x) 的图键不超过 X 的图键的普通标准式 x 中，d(x) 有一个统一的自然数上界。令 U = `03011`，U<sub>n</sub> 为 U 的下标 n + 2 子图。由[截段判据](Proof/R5PosUniformTranslate.lean#L91)和[三种次序的等价条件](Proof/R5PosUniformTotal.lean)，有

| 次序 | 充要条件 |
| --- | --- |
| <i>B</i> &lt; <i>R</i>(U) | 至少一个 U<sub>n</sub> 不满足 Q |
| <i>R</i>(U) &lt; <i>B</i> | U 满足 Q |
| <i>R</i>(U) = <i>B</i> | U 不满足 Q，但每个 U<sub>n</sub> 都满足 Q |

最后一行允许不同子图有不同的上界。判据仍需确定哪一项成立。

## 共同不动点的统一界

对首值为正的正规函数 F，令 V<sup>F</sup><sub>0</sub> = F。在正层 t，从零开始枚举所有较低层函数的共同不动点，得到 V<sup>F</sup><sub>t</sub>。从 ω 的幂函数起步给出通常的 φ 层级。[对角定理](Proof/R5PosDiagTotal.lean#L57-L82)给出 φ<sub>t</sub>(a) &lt; <i>B</i> 和 φ<sub>t</sub>(<i>B</i>) = <i>B</i>，其中 t、a 均小于 <i>B</i>。此外 φ<sub><i>B</i></sub>(0) = <i>B</i>。

令 Γ 从零开始枚举 t ↦ φ<sub>t</sub>(0) 的不动点。[递归定义](Proof/R5PosClosureIndex.lean)取 H<sub>0</sub> = Γ，D<sub>i</sub>(t) = V<sup>Hᵢ</sup><sub>t</sub>(0)。在每个正层 j，H<sub>j</sub> 枚举所有 i &lt; j 的 D<sub>i</sub> 的共同不动点。这里的函数 H<sub>j</sub> 与前文二十一行图 <i>H</i> 各用不同记号。

[统一有界性定理](Proof/R5PosClosureTotal.lean#L38)精确说明了何时可以在 <i>B</i> 内完成枚举。取非空小指标集 I，给每个 i ∈ I 指定下标 f(i)。全体 D<sub>f(i)</sub> 的第 a 个共同不动点小于 <i>B</i>，当且仅当 a &lt; <i>B</i>，并且存在一个 d &lt; <i>B</i> 使所有 f(i) &lt; d。若这些下标在 <i>B</i> 内共尾，[第零个共同不动点](Proof/R5PosClosureFamily.lean)恰好就是 <i>B</i>。

还可以在[相邻种子之间](Proof/R5PosUniformLater.lean#L33-L51)取得同一个严格界。从上述层级开始，把每个层级的各层首值组成函数，再以这个函数的不动点枚举作为下个层级的起点。反复进行得到第一族首值函数。以第一族的共同不动点枚举重新起步，按同一规则得到第二族。两族的[递归](Proof/R5PosUniformScale.lean)及[对应定义](Proof/R5PosUniformJoint.lean)均用自然数次迭代。

每对 p<sub>n+2</sub> 和 p<sub>n+3</sub> 之间都有一个十三列普通标准式。它的秩同时固定这两族的全部函数，还固定第一族共同不动点的枚举函数。设 L₂(a) 为第二族严格超过 a 的最小共同不动点。只要 a ≤ p<sub>n+2</sub>，就有 L₂(a) &lt; p<sub>n+3</sub>。因此 a &lt; <i>B</i> 时，L₂(a) 仍小于 <i>B</i>。

## 共同不动点的生成串

从十九行图 <i>N</i> 出发，[`lastWord`](Proof/R5PosUniformLast.lean#L43-L66) 给出秩为 L₂(<i>R</i>(<i>N</i>)) 的图。生成串由 `ForkGraph.digits 3` 接 `32`、二十一个 `0` 和 `112` 组成。在它之后再接单个下标 n + 2，得到一列严格递增的图，其秩的上确界恰为这张图的秩。

[直接比较极限图](Proof/R5BandUniform.lean)得 L₂(<i>R</i>(<i>N</i>)) &lt; <i>R</i>(<i>H</i>)，所以前文的二十一行图 <i>H</i> 同时严格控制整列和它的上确界。[第 34、16 格的前缀约束](Proof/R5PosUniformEdge.lean#L77)也随之收紧。对 Y = `03011` 或 `0301`，[可达性与秩公式](Proof/R5PosUniformEdge.lean#L36)给出从 Y 到 L₂(<i>R</i>(Y)) 的实际扩展。若 <i>R</i>(Y) &lt; <i>B</i>，则这整个扩展的秩仍严格低于 <i>B</i>。

## 唯一的无限证书

[三类理论 <i>S</i> ](Proof/R5AdmissibleDomainTheory.lean#L12-L24) 在 `RealClock.R` 上另要求模型中有一个覆盖全体实数的良序。记 σ = ∣<i>S</i>∣<sub>WO</sub>。[`source`](Proof/R5TriUpper.lean#L21-L25) 给出 <i>B</i> ≤ σ，也写明递归模式 `Scheme` 和全域良序 `HasW` 必须在同一模型、同一 `Ground` 上成立。[主证明](PROOF.md)中的受检 Kleene–Brouwer 序保留空根，其[根秩恰为 σ ](Proof/R5KTruthUpperRoot.lean#L88)，[整序型恰为 σ + 1 ](Proof/R5KTruthUpperRoot.lean#L98)。

用这个序排列自然数行号，记作 <i>j</i> ≺ <i>i</i>，行秩记作 τ<sub><i>i</i></sub>。[比较程序](Proof/R5AdmissibleRootTree.lean#L83-L85)把无效码按自然数序排在有效码之前，空根码 <i>r</i> 是末行。证书对两种对象使用[同一个递归方程](Proof/R5TriDepthTable.lean#L29-L36)。用 Child(y, x) 表示 y 是 x 的孩子。图的孩子是非空图的各次单步展开。普通历史码的孩子是所有成功生成严格更小森林的历史码，要求父码也成功。见[两套孩子编号](Proof/R5TriDepthCheck.lean#L103-L128)。

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/placement-07-dark.svg">
    <img alt="C(i,x)   ⟺   ∀y (y 是 x 的孩子  ⇒  ∃j ≺ i C(j,y))." src="equations/placement-07-light.svg">
  </picture>
</p>

<i>C</i>(<i>i</i>,<i>x</i>) 表示第 <i>i</i> 行已删去 <i>x</i>。[`graph`](Proof/R5TriDepthTable.lean#L51) 证明对可达图这等价于 <i>R</i>(<i>x</i>) ≤ τ<sub><i>i</i></sub>，[`forest`](Proof/R5TriDepthTable.lean#L68) 对成功历史给出相应的森林秩比较。如果对每个成功历史都存在一个更早行已删去它，就称本行清空。由 [`blank_iff`](Proof/R5TriDepthTable.lean#L91) 和 [`seeds`](Proof/R5TriDepthCheck.lean#L142)，清空等价于 <i>B</i> ≤ τ<sub><i>i</i></sub>，也等价于本行已删去所有种子的零步历史。[首个清空行](Proof/R5TriDepthTable.lean#L107-L131) <i>b</i> 满足 τ<sub><i>b</i></sub> = <i>B</i>。

[`Certificate` 与 `valid`](Proof/R5TriDepthCheck.lean#L153-L162) 把方程写成可逐项核查的表。两套对象各有一对 [`found` 与 `blocked`](Proof/R5TriDepthCheck.lean#L36-L52)。

| 字段 | 有见证时填入的值 |
| --- | --- |
| `found i x n` | 第 <i>n</i> 个孩子存在时，已删去它的较早行中最小的自然数行号 |
| `blocked i x` | 孩子存在而 `found` 为 `none` 的最小下标 |
| `counter i` | 本行尚未删去其零步历史的最小种子号 |
| `index` | 按  ≺  排列的首个 `counter` 为 `none` 的行号 <i>b</i> |

前三项无见证时填 `none`。[最小性规则](Proof/R5TriDepthCheck.lean#L10-L13)对有值项检查该数和所有更小数，对 `none` 则逐个候选检查否定条件。每个指定候选只涉及有限格，整份证书有无限多项检验。[`certificate`](Proof/R5TriDepthCheck.lean#L171) 证明恰有一份通过全部规则。对这份证书和任一 `Path D X`，[`check_bit`](Proof/R5TriDepthCheck.lean#L195) 给出

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/placement-08-dark.svg">
    <img alt="blocked(b,X) ≠ none   ⟺   B &lt; R(X),   blocked(r,X) ≠ none   ⟺   σ &lt; R(X)." src="equations/placement-08-light.svg">
  </picture>
</p>

因此，下面的有限查询以能读取这份无限表为前提。存在唯一性没有给出计算任意表格值的程序，也没有给出 <i>B</i> = σ。

## 从证书读取地址

**严格后继。** 固定行 <i>i</i>，从 τ<sub><i>i</i></sub> &lt; <i>R</i>(<i>X</i>) 的可达图出发。若末行的枢轴为零且 <i>X</i>&#91;0&#93; 已在本行删去，就停止。否则按下标从小到大查询，走到首个本行尚未删去的孩子，重复此规则。[`trace`](Proof/R5TriDepthWalk.lean#L11-L20) 记录所走下标。[`finite` 和 `finish`](Proof/R5TriDepthWalk.lean#L56-L79) 证明符合规则的串唯一且有限，末图 <i>Y</i> 满足

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/placement-09-dark.svg">
    <img alt="R(Y) = τ_i + 1, R(Y[0]) = τ_i." src="equations/placement-09-light.svg">
  </picture>
</p>

每步[跳过的孩子](Proof/R5TriDepthWalk.lean#L82)都是 <i>Y</i>&#91;0&#93; 的前缀（按图的行序列计）。特别地，取 <i>i</i> = <i>b</i> 可从严格高于 <i>B</i> 的图到达最小可能的严格上端，再走一步到达等秩图。

**种子闭段的极限。** 这里仅需 <i>B</i> ≤ <i>R</i>(<i>X</i>)。令 <i>a</i><sub><i>m</i></sub> = ρ<sub><i>B</i></sub>(seed <i>m</i>)。取[首个删去该种子零步历史的行](Proof/R5TriDepthLimit.lean#L25-L32)，其秩为 <i>a</i><sub><i>m</i></sub>。从 <i>X</i> 按上面的规则取串 <i>t</i><sub><i>m</i></sub>。[`segment`](Proof/R5TriDepthLimit.lean#L150) 给出 <i>R</i>(<i>X</i>&#91;<i>t</i><sub><i>m</i></sub>&#93;) = <i>a</i><sub><i>m</i></sub> + 1 &lt; <i>B</i>，恰好计入了种子本身。

称一个串稳定，若所有充分大的 <i>m</i> 都有 <i>t</i><sub><i>m</i></sub> 以该串开头。[`limit_word`](Proof/R5TriDepthRead.lean#L97) 给出唯一最长稳定串 <i>w</i>，[`maximal`](Proof/R5TriDepthRead.lean#L48) 和 [`reached`](Proof/R5TriDepthLimit.lean#L138) 给出 <i>R</i>(<i>X</i>&#91;<i>w</i>&#93;) = <i>B</i>。读取 <i>w</i> 时只要查询第 <i>b</i> 行。当前图已删去就停，否则取 `blocked` 指明的首个孩子。这个孩子尚未在更早行删去，故秩至少为 <i>B</i>。[`stable_iff`](Proof/R5TriDepthLimit.lean#L87) 证明逐步这样选择正好刻画稳定串。

若起点已有秩 <i>B</i>，则 <i>w</i> 为空串。对任一固定下标 <i>k</i>，[`escapes`](Proof/R5TriDepthLimit.lean#L160) 证明充分大的 <i>m</i> 在 <i>w</i> 之后还有一步，其下标大于 <i>k</i>，且 <i>X</i>&#91;<i>w</i>&#93;&#91;<i>k</i>&#93; 是 <i>X</i>&#91;<i>t</i><sub><i>m</i></sub>&#93; 的前缀。取 <i>X</i> = <i>Q</i> 时，[`weak_level`](Proof/R5TriDepthRead.lean#L106) 用 σ ≤ <i>R</i>(<i>Q</i>) 保证所需的弱界。

## 从 Limit 起算的最短步数

从同一起点到同一目标，每个下标计一步。[`strict_test` 和 `common_test`](Proof/R5TriDepthShortest.lean#L19-L50) 证明两种路径都通过上游的[有限最短路检验](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/dependencies/IBLPShift/StarShortest.lean#L45-L51)。检验要求在每个非零下标 <i>n</i> 处，下标 <i>n</i> − 1 的孩子是最终目标的真前缀。这个充分条件能核查给定路径的最短性，不能单凭它确定目标的序数秩。

由 [`below_D`](Proof/R5NewLocated.lean#L36) 得到 <i>B</i> &lt; <i>R</i>(030)。 从 <i>D</i> 出发，令 <i>u</i> 为最长稳定串，<i>v</i> 为第 <i>b</i> 行的严格后继串。[`optimum`](Proof/R5TriDepthShortest.lean#L130-L135) 给出

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/placement-10-dark.svg">
    <img alt="R(D[u]) = B, R(D[v]) = B + 1, ∣u∣ ≤ ∣v∣ + 1." src="equations/placement-10-light.svg">
  </picture>
</p>

从 `Limit` 到这两图的最短步数分别是 3 + ∣<i>u</i>∣ 和 3 + ∣<i>v</i>∣，由地址 030<i>u</i> 和 030<i>v</i> 实现。竞争地址可取任意首下标，首下标也计一步。[`base_lt`](Proof/R5TriDepthShortest.lean#L63) 给出 <i>R</i>(02) &lt; <i>B</i>。[`strip` 和 `absolute`](Proof/R5TriDepthShortest.lean#L84-L128) 证明，当目标秩严格介于 <i>R</i>(02) 和 <i>R</i>(030) 之间时，任一地址都能缩成从 <i>D</i> 出发的串，至少节省三步。该结论没有列出 <i>u</i>,<i>v</i> 的具体数字。

**无条件的 22 步地址。** 设 <i>Q</i><sup>+</sup> 为在 <i>Q</i> 末尾追加点列 (0,8)、周期为一的一行所得的图。[`literal`、`adjacent` 和 `zeros`](Proof/R5TriDepthHigh.lean#L18-L31) 给出

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/placement-11-dark.svg">
    <img alt="H[000] = Q, H[00 1^(16)] = Q^+, Q^+[0] = Q, R(Q^+) = R(Q) + 1 &lt; R(H)." src="equations/placement-11-light.svg">
  </picture>
</p>

[`plus_optimal`](Proof/R5TriDepthShortest.lean#L158-L159) 证明 030300 1<sup>16</sup> 从 `Limit` 出发达到 <i>Q</i><sup>+</sup>，任何地址都至少用 22 步。由 <i>B</i> ≤ <i>R</i>(<i>Q</i>) 得 <i>B</i> &lt; <i>R</i>(<i>Q</i><sup>+</sup>)，见 [`tests`](Proof/R5TriDepthHigh.lean#L49-L57)。

[`native`](Proof/R5NewLocated.lean#L94) 直接用原版关系 `priorTo` 表述两张图的秩。记它们为 <i>X</i>,<i>Y</i>，其中 <i>R</i>(<i>X</i>) = <i>B</i>、<i>R</i>(<i>Y</i>) = <i>B</i> + 1，则 <i>Y</i>&#91;0&#93; = <i>X</i>。[`optimum`](Proof/R5NewLocated.lean#L73) 的最短性比较从所有种子出发的全部地址。[`at_Q`](Proof/R5NewLocated.lean#L108) 还证明从 <i>Q</i> 到 <i>X</i> 有唯一最长稳定前缀，它也是最短路径之一。具体路径尚未算出。

## 后继地址的有限算法

设 <i>Z</i> 是从 <i>D</i> = `030` 可达的图。给定从 <i>Z</i> 出发、以 <i>X</i> 为终点并通过 `Star.certificate` 的非空地址，把它写成 <i>u</i> 后接一个下标 <i>k</i>。记沿 <i>u</i> 到达的图为 <i>A</i>。以下计算只涉及图和自然数，不需要查询无限证书。

1. 若 <i>A</i> 的末行枢轴为 0，则 <i>k</i> 必为 0。删去这个 0 就得到所求串 <i>u</i>。
2. 否则保留 <i>u</i>，把 <i>k</i> 改为 <i>k</i> + 1。只有一种例外。若 <i>k</i> = 1 且 <i>A</i> 的第 1、2 项相同，就改成 3。[`next_width` 与 `follows`](Proof/R5AddressLength.lean#L62-L84) 证明这总是首个秩严格超过原目标的子项。
3. 取下标 0 删行，直到只比 <i>X</i> 多一行。再连续取下标 1，遇到末行枢轴为 0 就停。所得图是 [<i>X</i> 后添一行](Proof/R5AddressTail.lean#L60-L65)，新行的周期是 1，点列为 (0, ∣<i>X</i>∣ + 1)。这里 ∣<i>X</i>∣ 是行数。

[`carry`](Proof/R5AddressCarry.lean#L81-L85) 给出上述串形。[`upgrade_spec`](Proof/R5AddressTotal.lean#L12-L17) 证明终点的秩恰为 <i>R</i>(<i>X</i>) + 1，新串通过同一检验，且在所有从 <i>Z</i> 到该秩的路径中最短。

**为什么能算出末尾有几个 1。** 第 3 步开始连续取 1 时设图有 <i>N</i> 行。在枢轴归零之前，每步都只改动末行，且[秩严格下降](Proof/R5AddressBound.lean#L31-L48)。末行的周期至多为 <i>N</i>，点列是从 0 至 <i>N</i> 中选出的严格递增序列。给定不变的前缀后，周期与点集就能唯一确定可达图。由此末尾 1 的个数[严格小于](Proof/R5AddressBound.lean#L67-L68) (<i>N</i> + 1) · 2<sup><i>N</i> + 1</sup>。[`batch`](Proof/R5AddressRun.lean#L11-L18) 分两段递归，在枢轴为 0 时立即返回。[`runs`](Proof/R5AddressRun.lean#L48-L59) 证明递归深度取 2(<i>N</i> + 1) 就足够。

**全部有限后继。** 设 <i>u</i> 为从 <i>D</i> 出发、逼近普通 BTBMS 全序型的最长稳定串。以 <i>u</i> 为初值运行 [`iterate`](Proof/R5AddressFinite.lean#L11-L15)，第 <i>n</i> 次的结果记为 <i>v</i><sub><i>n</i></sub>。由 [`series`](Proof/R5AddressFinite.lean#L44-L49)，从 `Limit` 起，地址 `030` 接 <i>v</i><sub><i>n</i></sub> 恰到达秩为 <i>B</i> + <i>n</i> 的图，且 3 + ∣<i>v</i><sub><i>n</i></sub>∣ 是所有首下标和所有路径中的最短步数。起始串 <i>u</i> 仍由上节的稳定性条件指定。

**实例。** 以 `0302` 为目标，地址相对于 <i>D</i> 只有一个下标 2。下列代码返回 `3`、两个 `0` 和十六个 `1`。这一输出已由 [`example_Q`](Proof/R5AddressFinite.lean#L71) 在 Lean 中证明。

```lean
import R5AddressFinite
open IBLP R5Address

#eval upgrade D [2]
```

## 普通全域的上界

取 σ 为理论 <i>S</i> 的可证良序谱上确界。[`transfer`](Proof/R5NewClockTransfer.lean#L24) 把 <i>S</i> 对任一固定程序的良序证明转到 `Tagged.T 1`，程序保持不变。这里要在给定模型里选工作域，解出同一组递归方程，并把极小元结论传回环境模型。对应的入口有 [`R5NewClockSolve`](Proof/R5NewClockSolve.lean) 和 [`R5NewClockTransfer`](Proof/R5NewClockTransfer.lean)。

对每个固定程序，[`strict`](Proof/R5NewClock.lean#L17) 给出严格界，[`station`](Proof/R5NewClock.lean#L20) 进一步将它放在某个备用站数对应的图之下。由 [`each_seed`](Proof/R5NewClock.lean#L25) 得到每个普通种子初段的这一结论。站数可以随程序变化，所以取上确界只得到 [`spectrum`](Proof/R5NewClock.lean#L34) 的 σ ≤ <i>R</i>(<i>Q</i>)。再用 [`ordinary`](Proof/R5NewClock.lean#L37) 得到 <i>B</i> ≤ σ ≤ <i>R</i>(<i>Q</i>)。

**证明思路的出处。** 这里处理三类理论与非标准模型时，沿用 HZY 在[原稿](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/0d3409396b9cafe8cace3dc6cb18affa051ef520/research/ordinal-comparisons-20261226/papers/iblp/kp-strict.md)第 1、2、3、5 节中的截断思路。下文给出本仓库所用的算术公式、有限反驳以及它们对普通 BTBMS 全域的应用。

### 同一棵树的有限反驳

对所有证明头使用[同一个受检树程序](Proof/R5NewStationTree.lean#L19-L28)。它的 Kleene–Brouwer 序型[恰为 σ + 1](Proof/R5KTruthUpperRoot.lean#L98)。现在需要对整棵树取得一个共同的界。

1. [`alignment`](Proof/R5NewClockReflection.lean#L13) 在同一个截断上核对证明所需的各个矩阵。[`accepts` 和 `reject_run`](Proof/R5NewClockJoin.lean#L47-L76) 排除通过检验的证明头携带下降轨迹的可能。这里允许模型内非标准的证明头、程序号和计算步数。[`good`](Proof/R5NewClockReflection.lean#L21) 适用于每个满足 `Numeric` 与 `LevelCA M 1` 的模型。
2. [`tree_min`](Proof/R5NewStationTree.lean#L70) 把这一结论转成[原树的极小元性质](Proof/R5NewClockComplete.lean#L19)。[`decodes` 与 `fits`](Proof/R5NewSyntaxBound.lean#L10-L12) 分别给出关系语法的解码和有限片段的解释。由此，[反驳搜索](Proof/R5NewLogicBound.lean#L85-L95) 必有首个成功下标 <i>i</i>，在 Lean 中记为 [`first`](Proof/R5NewClockComplete.lean#L21)。
3. 记 <i>G</i><sub><i>d</i></sub> 为备用站数至少为 <i>d</i> 的位置中秩最小的图。[`ceiling`](Proof/R5NewLogicBound.lean#L51) 给出 σ + 1 ≤ <i>R</i>(<i>G</i><sub><i>i</i></sub>) + 1。消去后继，再利用站数增加时秩严格递增，[`one_more`](Proof/R5NewLogicBound.lean#L64-L72) 得到

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/placement-14-dark.svg">
    <img alt="B ≤ σ ≤ R(G_i) &lt; R(G_(i+1)) ≤ R(Q[i+2]) &lt; R(Q)." src="equations/placement-14-light.svg">
  </picture>
</p>

[`first_support`](Proof/R5NewClockComplete.lean#L23) 给出[反驳下标的最小性及两站的秩界](Proof/R5NewClockTarget.lean#L25-L28)。两站之间的严格号来自 [`increasing`](Proof/R5IblpStations.lean#L52-L56)。[`first_cut`](Proof/R5NewClockComplete.lean#L31-L36) 还给出原树在 <i>i</i> 处没有起点，整棵树的序型不超过 <i>R</i>(<i>Q</i>&#91;<i>i</i> + 2&#93;)。这里的最小性针对反驳搜索的下标。

### 从 0302 读取两个后继

将 [`strict_upper`](Proof/R5NewClockComplete.lean#L25) 的第二项代入 [`joint_inside`](Proof/R5NewLocated.lean#L169-L181)，即可证明从 <i>Q</i> 出发的两条最短地址存在。两张终图的秩分别为 <i>B</i> + 1 与 σ + 1，都严格小于 <i>R</i>(<i>Q</i>)。它们各取一次下标 0，所得图的秩分别为 <i>B</i> 与 σ。两串相同当且仅当 <i>B</i> = σ。

```lean
import R5NewLocated
import R5NewClockComplete

#check R5NewLocated.joint_inside.mp R5NewClock.strict_upper.2
```

结合 [`corridor`](Proof/R5NewLocated.lean#L193-L197)，从 <i>Q</i> 可达 <i>Y</i>，从 <i>Y</i> 取下标 0 得到 <i>X</i>，从 <i>X</i> 还可达 <i>L</i>。

## 一般呈示的站数条件

**从备用站数出发。** 在上游 [`Position 0`](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/Station/Position.lean#L47-L54) 中取备用站数 `w.n` 至少为 <i>d</i> 的位置，以 <i>G</i><sub><i>d</i></sub> 表示其中[秩最小的图](Proof/R5IblpStations.lean#L25-L44)。站数是位置的参数，与证明长度分开计量。[`bounded`](Proof/R5IblpStations.lean#L57-L67) 给出 <i>R</i>(<i>G</i><sub><i>d</i></sub>) ≤ <i>R</i>(expand(<i>Q</i>,<i>d</i>)) &lt; <i>R</i>(<i>Q</i>)。零号展开为 0301，正数 <i>d</i> 对应原版下标 <i>d</i> + 1。

对[本原递归良序呈示](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/ThreeSort/Primitive.lean#L27-L35) <i>q</i>，[`start q d`](Proof/R5TriUpper.lean#L27-L30) 要求某个至少保留 <i>d</i> 站的位置上，<i>q</i> 对应的外部实数名含有一个数。[`start_iff`](Proof/R5TriUpper.lean#L43) 刻画了这一条件

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/placement-12-dark.svg">
    <img alt="start(q,d)   ⟺   R(G_d) + 1 &lt; ot(q)." src="equations/placement-12-light.svg">
  </picture>
</p>

[`location`](Proof/R5TriUpper.lean#L57-L62) 要求同一 <i>q</i> 满足 σ + 1 &lt; ot(<i>q</i>) 和 ¬start(<i>q</i>,<i>d</i>)。于是 σ + 1 &lt; ot(<i>q</i>) ≤ <i>R</i>(<i>G</i><sub><i>d</i></sub>) + 1，消去两端的后继才得到

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/placement-13-dark.svg">
    <img alt="B ≤ σ &lt; R(G_d) ≤ R(expand(Q,d)) &lt; R(Q)." src="equations/placement-13-light.svg">
  </picture>
</p>

在第一个前提不变时，若给出 ¬start(<i>q</i>,<i>d</i> + 1)，[`child`](Proof/R5TriUpper.lean#L65-L72) 直接得到 <i>B</i> &lt; <i>R</i>(<i>Q</i>&#91;<i>d</i> + 2&#93;) &lt; <i>R</i>(<i>Q</i>) 和 σ + 1 ≤ <i>R</i>(<i>Q</i>&#91;<i>d</i> + 2&#93;)。

* [`above_checked`](Proof/R5TriUpper.lean#L76-L81) 给出第一个前提的充分条件。检验器要覆盖 <i>S</i> 的可证良序谱，函数 <i>f</i> 要沿有效结点的单步延长严格下降，还须 <i>f</i>(&#91;&#93;) + 1 &lt; ot(<i>q</i>)。
* [`ceiling`](Proof/R5TriUpper.lean#L85-L89) 对每个有 <i>T</i><sub>1</sub> 良序证明的 <i>q</i> 给出某个 <i>d</i> 使 `start q d` 不成立。这个存在量词依赖 <i>q</i>，没有给出计算 <i>d</i> 的程序，也没有提供满足第一个前提的 <i>q</i>。
* [`horizontal`](Proof/R5TriUpperCosts.lean#L22)、[`mask`](Proof/R5TriUpperCosts.lean#L57) 和 [`back`](Proof/R5TriUpper.lean#L33) 分别给出横移、构造深度 <i>j</i> 的门表、从标记取得前驱的充分站数。为保留 <i>b</i> 站，所需阈值依次为 <i>c</i>(<i>b</i>) = 2<i>b</i> + 2、<i>c</i> 迭代 <i>j</i> + 1 次作用于 <i>b</i>、<i>b</i> + 1。这些局部估计未给出同时满足上述两个前提的 <i>q</i>,<i>d</i>。

## 定义与证明来源

* 普通 BTBMS 的[种子和标准域](https://github.com/zball-bz/btbms-formalization/blob/4f31c78af5b13e779a2a98c2e93db511be2ef83d/lean/BTBMS/Expansion.lean#L240-L247)及[语法序](https://github.com/zball-bz/btbms-formalization/blob/4f31c78af5b13e779a2a98c2e93db511be2ef83d/lean/BTBMS/Statement.lean#L27-L30)沿用 zball-bz 对 [test_alpha0 原文](https://github.com/zball-bz/btbms-formalization/blob/4f31c78af5b13e779a2a98c2e93db511be2ef83d/paper/BTBMS_Independent_Reconstruction_20261027.pdf)的形式化。本文使用本仓库的全域良序证明。
* 原版 iBLP 的 [`op`](https://github.com/hzyhhzy/laver-table-results/blob/d736642700645d84b608f9cf264a91f80889d543/iblp/030/lean/IBLP030.lean#L150-L164)、[`fromLimit`](https://github.com/hzyhhzy/laver-table-results/blob/d736642700645d84b608f9cf264a91f80889d543/iblp/030/lean/IBLP030.lean#L14936-L14944) 和 [030 的严格初段良序](https://github.com/hzyhhzy/laver-table-results/blob/d736642700645d84b608f9cf264a91f80889d543/iblp/030/lean/IBLP030.lean#L15283) 来自 HZY 的 `laver-table-results`。
* zball-bz 的 `IBLP-PTO-Lean` 提供[严格初段秩](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/dependencies/IBLPShift/Ranks.lean#L120)、[同秩图的唯一性](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/dependencies/TR/Corridor.lean#L18)、[最短路检验](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/dependencies/IBLPShift/StarShortest.lean)和[站的构造](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/Station/Position.lean#L47-L54)。下界还用到该库的 [`J_upper`](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/WeakBounds.lean#L39)，它证明 <i>R</i>(030111) 不超过弱 ω-Y 的序型。
* Phyrion1343 的 `WO-PTO-Lean` 提供 [`TBMS.PTO.Static`](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b4dc2463930f30eea58652e6055ad94e9380e1be/TBMS/PTO/Levels.lean#L8) 的有限反射条件，`TBMS-1Y-Lean` 提供核验 `tip` 地址用的 [`Raw.walk`](https://github.com/Phyrion1343/TBMS-1Y-Lean/blob/be6ab829f27091d9d98b2e09d3d5532cc7a159e2/tbms-y/btbms-lean/BFFinal.lean#L83)。版本与复验方法见[来源清单](SOURCES.md)和[构建说明](BUILD.md)。
