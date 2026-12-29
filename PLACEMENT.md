# 普通 BTBMS 在原版 iBLP 中的位置

[**`R5TriLower.final`**](Proof/R5TriLowerLimit.lean#L94) 给出一个有明确生成地址的图 $`L`$。合并 [嵌套图的秩界](Proof/R5NewPositionGraph.lean#L111) 和 [`R5NewClock.bound`](Proof/R5NewClock.lean#L40) 得到

```math
R(030111)<\operatorname{diagonalRank}(R(030111))<R(L)<R(N)<B\le R(0302),
\qquad R(N)<R(03011).
```

这里 $`B`$ 是[普通 BTBMS 全部标准有限式](Proof/R5AdmissibleDomainOrder.lean#L9-L19)的序型，不计形式顶元，也不按生成历史重复计数。$`\rho_B(x)`$ 是严格小于 $`x`$ 的标准式所成的序型。原版 iBLP 取 $`D=030`$，$`Q=0302`$，$`H=0303`$。对从 $`D`$ 可达的图 $`X`$，$`R(X)`$ 是严格小于 $`X`$ 的标准图所成的序型。

| Lean 入口 | 结论与假设 |
| --- | --- |
| [`R5TriLower.by_Q`](Proof/R5TriLowerLimit.lean#L28) 和 [`final`](Proof/R5TriLowerLimit.lean#L94) | 无条件核对从 $`Q`$ 到 $`L`$ 的路径，证明上面的严格下界 |
| [`R5NewClock.ordinary`](Proof/R5NewClock.lean#L37) | 无条件证明 $`B\le\sigma\le R(Q)`$ |
| [`R5TriDepth.certificate`](Proof/R5TriDepthCheck.lean#L171) 和 [`check_bit`](Proof/R5TriDepthCheck.lean#L195) | 无条件证明无限证书存在且唯一。给定证书即可查表判断 $`B<R(X)`$ 是否成立 |
| [`R5NewLocated.optimum`](Proof/R5NewLocated.lean#L73) | 无条件给出从 `Limit` 到秩为 $`B`$ 和 $`B+1`$ 的两图的最短地址规则 |
| [`R5TriDepth.plus_optimal`](Proof/R5TriDepthShortest.lean#L158) | 无条件证明 $`Q`$ 的后继图有一条 22 步最短地址 |
| [`R5TriUpper.location`](Proof/R5TriUpper.lean#L57) 和 [`child`](Proof/R5TriUpper.lean#L65) | 对同一良序呈示给出序型比较和站数条件后，得到 $`Q`$ 下方的严格上界 |

下界没有确定 $`B`$ 与 $`R(03011)`$ 的次序。[KP 上界主定理](Proof/R5TRExtraComplete.lean#L54)的右端是集合论理论的可证良序范数。这里没有无条件的 Lean 结论 $`B<R(Q)`$，也没有证明另一项 KP 下界 $`\lvert\mathsf{KP}_\omega+\exists\omega_1\rvert_{\mathrm{WO}}<B`$。

## 严格下界的地址

地址 $`0w`$ 表示 `IBLP.WF030.fromLimit 0 w`，$`X[u]`$ 表示从 $`X`$ 起按串 $`u`$ 逐项应用 `IBLP.op`。相邻数字各是一个下标，$`1^k`$ 表示连续 $`k`$ 个下标 $`1`$。令

```math
\begin{aligned}
s&=\mathtt{012000}\,1^{10}\,\mathtt{2003001212121202002000}\,1^{12},\\ L&=Q[s\,\mathtt{2}\,1^9\,\mathtt{200001}].
\end{aligned}
```

从 $`Q`$ 出发共走 66 步，前两步给出 $`Q[0][1]=03011`$。[`branch`](Proof/R5TriLowerGraph.lean#L15-L16) 与 [`suffix`](Proof/R5TriLowerLimit.lean#L19) 列出各个下标。[`word`](Proof/R5TriLowerLimit.lean#L21) 从 `Limit` 核对全串，[`by_Q`](Proof/R5TriLowerLimit.lean#L28) 从 $`Q`$ 核对后缀，终点都是 [`limitGraph`](Proof/R5TriLowerLimit.lean#L14-L17)。

写 $`J=030111`$，以 $`\delta`$ 表示 [`OrdinalBridge.diagonalRank`](Proof/OrdinalBridge/CellRanks.lean#L101-L103)。它是[各级函数](Proof/OrdinalBridge/CellRanks.lean#L46-L48) $`\ell_{j+2}`$ 的逐点上确界。$`\ell_0(x)`$ 取严格大于 $`x`$ 的最小 ε 数，$`\ell_{k+1}(x)`$ 取 $`\ell_k`$ 从 $`x`$ 开始迭代 $`n+2`$ 次所得各值的上确界，其中 $`n`$ 遍历自然数。[`words`](Proof/R5TriLowerGraph.lean#L21) 核对 $`J`$ 和对角图的地址，[`old`](Proof/R5TriLowerGraph.lean#L46) 用[对角图的秩等式](Proof/OrdinalBridge/CellRanks.lean#L121)比较实际图。接入 [Z](Proof/R5TriLowerGraph.lean#L17-L19) 和 [T](Proof/R5TriLowerLadder.lean#L15-L24) 后，`final` 保留了如下各步

```math
\begin{aligned}
R(J)&<\delta(R(J))<R(Z)<R(T)<R(L),\\ R(L)&\le\Theta<A<\rho_B(\mathrm{tip})<B.
\end{aligned}
```

**普通侧的截点。** [`tip`](Proof/R5KLowerGapRestart.lean#L9) 是从 `seed 4` 按[固定下标串](Proof/R5KLowerGapCut.lean#L18)展开得到的标准式，[`native` 与 `star_lt`](Proof/R5KLowerGapCut.lean#L39-L46) 核对路径和严格比较。[`FairRun.route`](Proof/R5KLowerRestartFair.lean#L168) 在各阶段保留旧名字。去掉末名，以 $`A`$ 表示余下名字序中[最后一个名字](Proof/R5KGraphCeilingTop.lean#L50-L64) `graph.a` 的秩。令 $`h_m`$ 为第 $`m`$ 档边的右端点秩的[最小值](Proof/R5KGraphCeilingGate.lean#L16-L29)，$`\Theta=\sup_m h_m`$。名字序的良序性来自 [`globalWO`](Proof/R5TRExtraComplete.lean#L32) 给出的 `tip` 可及性，见 [`ord`](Proof/R5KBandsIterateGlobal.lean#L14-L17)。

**为什么能得到严格号。** 令 $`S_i`$ 为 `stage i`。[`zero_stage` 与 `next_stage`](Proof/R5TriLowerLimit.lean#L40-L45) 从 $`S_0=T`$ 开始，每次追加点列为 $`(0,1,7,25+i)`$ 的周期二行。[`actual`](Proof/R5TriLowerLimit.lean#L56) 证明 $`L[i+2]=S_{i+2}`$。这些图的秩[严格递增且共尾于 $`R(L)`$ ](Proof/R5TriLowerLimit.lean#L80-L92)。

[有限反射](Proof/R5TriLowerStatic.lean#L28)将标签和测试点放在同一批请求中，保持所用标签的价格不变。[`local_room`](Proof/R5TriLowerRoom.lean#L34) 先选一个界，使它对符合条件的整族图都成立。[`block_works`](Proof/R5TriLowerAnchor.lean#L46) 由此控制 $`T`$ 在 $`J`$ 后的十八行。[`decorated`](Proof/R5TriLowerAnchor.lean#L85) 按附加图的秩归纳，[`works_wrap`](Proof/R5TriLowerSocket.lean#L68) 在同一个较早名字之下控制所有有限次重复。每添加一行，所需参数从 $`k`$ 增至 $`k+3`$。由 [`charging`](Proof/R5TriLowerLimit.lean#L33) 和 [`stage_lt`](Proof/R5TriLowerLimit.lean#L68) 得

```math
R(S_i)<h_{9+6i}<\Theta,\qquad R(L)=\sup_i R(S_{i+2})\le\Theta.
```

取上确界只得到弱号。[`R5KGraphCeiling.strict`](Proof/R5KGraphCeilingTop.lean#L80) 在 `graph.a` 之前另找一个秩至少为 $`\Theta`$ 的名字，给出 $`\Theta<A`$。[`ordinary`](Proof/R5KBandsIterateGlobal.lean#L36) 进一步证明去掉末名后的整个名字序的序型严格小于 $`\rho_B(\mathrm{tip})`$。

## 再往上的两张图

把下标串连写，$`1^j`$ 表示连续 $`j`$ 个下标 $`1`$。令

```math
w=\mathtt{030112000}\,1^{10}\,\mathtt{2003001212121202002000},\quad M=w1^{12},\quad N=w1^{11}.
```

[`word` 与 `word'`](Proof/R5NewPositionGraph.lean#L19-L24) 核对这两个地址。名称 `lineLimit` 指 $`M`$，`nested` 指 $`N`$。在 $`N`$ 的基本列中，每一项都把前一层嵌入新的有限图。[`actual`、`cofinal` 与 `strict`](Proof/R5NewPositionGraph.lean#L40-L72) 核验实际展开、共尾性和严格递增性。[`result`](Proof/R5NewPositionGraph.lean#L111) 证明

```math
R(L)<R(M)<R(N)<B,\qquad R(N)<R(03011).
```

## 唯一的无限证书

[三类理论 $`S`$ ](Proof/R5AdmissibleDomainTheory.lean#L12-L24) 在 `RealClock.R` 上另要求模型中有一个覆盖全体实数的良序。记 $`\sigma=\lvert S\rvert_{\mathrm{WO}}`$。[`source`](Proof/R5TriUpper.lean#L21-L25) 给出 $`B\le\sigma`$，也写明递归模式 `Scheme` 和全域良序 `HasW` 必须在同一模型、同一 `Ground` 上成立。[主证明](PROOF.md)中的受检 Kleene–Brouwer 序保留空根，其[根秩恰为 $`\sigma`$ ](Proof/R5KTruthUpperRoot.lean#L88)，[整序型恰为 $`\sigma+1`$ ](Proof/R5KTruthUpperRoot.lean#L98)。

用这个序排列自然数行号，记作 $`j\prec i`$，行秩记作 $`\tau_i`$。[比较程序](Proof/R5AdmissibleRootTree.lean#L83-L85)把无效码按自然数序排在有效码之前，空根码 $`r`$ 是末行。证书对两种对象使用[同一个递归方程](Proof/R5TriDepthTable.lean#L29-L36)。图的孩子是非空图的各次单步展开。普通历史码的孩子是所有成功生成严格更小森林的历史码，要求父码也成功。见[两套孩子编号](Proof/R5TriDepthCheck.lean#L103-L128)。

```math
C(i,x)\iff\forall y\,\bigl(y\text{ 是 }x\text{ 的孩子}\ \Rightarrow\ \exists j\prec i\ C(j,y)\bigr).
```

$`C(i,x)`$ 表示第 $`i`$ 行已删去 $`x`$。[`graph`](Proof/R5TriDepthTable.lean#L51) 证明对可达图这等价于 $`R(x)\le\tau_i`$，[`forest`](Proof/R5TriDepthTable.lean#L68) 对成功历史给出相应的森林秩比较。如果对每个成功历史都存在一个更早行已删去它，就称本行清空。由 [`blank_iff`](Proof/R5TriDepthTable.lean#L91) 和 [`seeds`](Proof/R5TriDepthCheck.lean#L142)，清空等价于 $`B\le\tau_i`$，也等价于本行已删去所有种子的零步历史。[首个清空行](Proof/R5TriDepthTable.lean#L107-L131) $`b`$ 满足 $`\tau_b=B`$。

[`Certificate` 与 `valid`](Proof/R5TriDepthCheck.lean#L153-L162) 把方程写成可逐项核查的表。两套对象各有一对 [`found` 与 `blocked`](Proof/R5TriDepthCheck.lean#L36-L52)。

| 字段 | 有见证时填入的值 |
| --- | --- |
| `found i x n` | 第 $`n`$ 个孩子存在时，已删去它的较早行中最小的自然数行号 |
| `blocked i x` | 孩子存在而 `found` 为 `none` 的最小下标 |
| `counter i` | 本行尚未删去其零步历史的最小种子号 |
| `index` | 按 $`\prec`$ 排列的首个 `counter` 为 `none` 的行号 $`b`$ |

前三项无见证时填 `none`。[最小性规则](Proof/R5TriDepthCheck.lean#L10-L13)对有值项检查该数和所有更小数，对 `none` 则逐个候选检查否定条件。每个指定候选只涉及有限格，整份证书有无限多项检验。[`certificate`](Proof/R5TriDepthCheck.lean#L171) 证明恰有一份通过全部规则。对这份证书和任一 `Path D X`，[`check_bit`](Proof/R5TriDepthCheck.lean#L195) 给出

```math
\begin{aligned}
\mathrm{blocked}(b,X)\ne\mathrm{none}&\iff B<R(X),\\ \mathrm{blocked}(r,X)\ne\mathrm{none}&\iff \sigma<R(X).
\end{aligned}
```

因此，下面的有限查询以能读取这份无限表为前提。存在唯一性没有给出计算任意表格值的程序，也没有给出 $`B=\sigma`$。

## 从证书读取地址

**严格后继。** 固定行 $`i`$，从 $`\tau_i<R(X)`$ 的可达图出发。若末行的枢轴为零且 $`X[0]`$ 已在本行删去，就停止。否则按下标从小到大查询，走到首个本行尚未删去的孩子，重复此规则。[`trace`](Proof/R5TriDepthWalk.lean#L11-L20) 记录所走下标。[`finite` 和 `finish`](Proof/R5TriDepthWalk.lean#L56-L79) 证明符合规则的串唯一且有限，末图 $`Y`$ 满足

```math
R(Y)=\tau_i+1,\qquad R(Y[0])=\tau_i.
```

每步[跳过的孩子](Proof/R5TriDepthWalk.lean#L82)都是 $`Y[0]`$ 的前缀（按图的行序列计）。特别地，取 $`i=b`$ 可从严格高于 $`B`$ 的图到达最小可能的严格上端，再走一步到达等秩图。

**种子闭段的极限。** 这里仅需 $`B\le R(X)`$。令 $`a_m=\rho_B(\mathrm{seed}\ m)`$。取[首个删去该种子零步历史的行](Proof/R5TriDepthLimit.lean#L25-L32)，其秩为 $`a_m`$。从 $`X`$ 按上面的规则取串 $`t_m`$。[`segment`](Proof/R5TriDepthLimit.lean#L150) 给出 $`R(X[t_m])=a_m+1<B`$，恰好计入了种子本身。

称一个串稳定，若所有充分大的 $`m`$ 都有 $`t_m`$ 以该串开头。[`limit_word`](Proof/R5TriDepthRead.lean#L97) 给出唯一最长稳定串 $`w`$，[`maximal`](Proof/R5TriDepthRead.lean#L48) 和 [`reached`](Proof/R5TriDepthLimit.lean#L138) 给出 $`R(X[w])=B`$。读取 $`w`$ 时只要查询第 $`b`$ 行。当前图已删去就停，否则取 `blocked` 指明的首个孩子。这个孩子尚未在更早行删去，故秩至少为 $`B`$。[`stable_iff`](Proof/R5TriDepthLimit.lean#L87) 证明逐步这样选择正好刻画稳定串。

若起点已有秩 $`B`$，则 $`w`$ 为空串。对任一固定下标 $`k`$，[`escapes`](Proof/R5TriDepthLimit.lean#L160) 证明充分大的 $`m`$ 在 $`w`$ 之后还有一步，其下标大于 $`k`$，且 $`X[w][k]`$ 是 $`X[t_m]`$ 的前缀。取 $`X=Q`$ 时，[`weak_level`](Proof/R5TriDepthRead.lean#L106) 用 $`\sigma\le R(Q)`$ 保证所需的弱界。

## 从 Limit 起算的最短步数

从同一起点到同一目标，每个下标计一步。[`strict_test` 和 `common_test`](Proof/R5TriDepthShortest.lean#L19-L50) 证明两种路径都通过上游的[有限最短路检验](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/dependencies/IBLPShift/StarShortest.lean#L45-L51)。检验要求在每个非零下标 $`n`$ 处，下标 $`n-1`$ 的孩子是最终目标的真前缀。这个充分条件能核查给定路径的最短性，不能单凭它确定目标的序数秩。

由 [`below_D`](Proof/R5NewLocated.lean#L36) 得到 $`B<R(030)`$。 从 $`D`$ 出发，令 $`u`$ 为最长稳定串，$`v`$ 为第 $`b`$ 行的严格后继串。[`optimum`](Proof/R5TriDepthShortest.lean#L130-L135) 给出

```math
R(D[u])=B,\qquad R(D[v])=B+1,\qquad \lvert u\rvert\le\lvert v\rvert+1.
```

从 `Limit` 到这两图的最短步数分别是 $`3+\lvert u\rvert`$ 和 $`3+\lvert v\rvert`$，由地址 $`030u`$ 和 $`030v`$ 实现。竞争地址可取任意首下标，首下标也计一步。[`base_lt`](Proof/R5TriDepthShortest.lean#L63) 给出 $`R(02)<B`$。[`strip` 和 `absolute`](Proof/R5TriDepthShortest.lean#L84-L128) 证明，当目标秩严格介于 $`R(02)`$ 和 $`R(030)`$ 之间时，任一地址都能缩成从 $`D`$ 出发的串，至少节省三步。该结论没有列出 $`u,v`$ 的具体数字。

**无条件的 22 步地址。** 设 $`Q^+`$ 为在 $`Q`$ 末尾追加点列 $`(0,8)`$、周期为一的一行所得的图。[`literal`、`adjacent` 和 `zeros`](Proof/R5TriDepthHigh.lean#L18-L31) 给出

```math
H[000]=Q,\qquad H[00\,1^{16}]=Q^+,\qquad Q^+[0]=Q,
\qquad R(Q^+)=R(Q)+1<R(H).
```

[`plus_optimal`](Proof/R5TriDepthShortest.lean#L158-L159) 证明 $`\mathtt{030300}\,1^{16}`$ 从 `Limit` 出发达到 $`Q^+`$，任何地址都至少用 22 步。由 $`B\le R(Q)`$ 得 $`B<R(Q^+)`$，见 [`tests`](Proof/R5TriDepthHigh.lean#L49-L57)。

[`native`](Proof/R5NewLocated.lean#L94) 直接用原版关系 `priorTo` 表述两张图的秩。记它们为 $`X,Y`$，其中 $`R(X)=B`$、$`R(Y)=B+1`$，则 $`Y[0]=X`$。[`optimum`](Proof/R5NewLocated.lean#L73) 的最短性比较从所有种子出发的全部地址。[`at_Q`](Proof/R5NewLocated.lean#L108) 还证明从 $`Q`$ 到 $`X`$ 有唯一最长稳定前缀，它也是最短路径之一。具体路径尚未算出。

## 普通全域的上界

取 $`\sigma`$ 为理论 $`S`$ 的可证良序谱上确界。[`transfer`](Proof/R5NewClockTransfer.lean#L24) 把 $`S`$ 对任一固定程序的良序证明转到 `Tagged.T 1`，程序保持不变。这里要在给定模型里选工作域，解出同一组递归方程，并把极小元结论传回环境模型。对应的入口有 [`R5NewClockSolve`](Proof/R5NewClockSolve.lean) 和 [`R5NewClockTransfer`](Proof/R5NewClockTransfer.lean)。

对每个固定程序，[`strict`](Proof/R5NewClock.lean#L17) 给出严格界，[`station`](Proof/R5NewClock.lean#L20) 进一步将它放在某个备用站数对应的图之下。由 [`each_seed`](Proof/R5NewClock.lean#L25) 得到每个普通种子初段的这一结论。站数可以随程序变化，所以取上确界只得到 [`spectrum`](Proof/R5NewClock.lean#L34) 的 $`\sigma\le R(Q)`$。再用 [`ordinary`](Proof/R5NewClock.lean#L37) 得到 $`B\le\sigma\le R(Q)`$。

[`corridor`](Proof/R5NewLocated.lean#L193) 给出从 $`Q`$ 到 $`X`$、从 $`X`$ 到 $`L`$ 以及从 $`Q^+`$ 到 $`Y`$ 的真实路径。$`X=Q`$ 和 $`Y=Q^+`$ 均等价于 $`B=R(Q)`$。从 $`Q`$ 可达 $`Y`$ 当且仅当 $`B<R(Q)`$。

## 在 0302 下定位的条件

**从证书出发。** [`interior`](Proof/R5TriDepthHigh.lean#L60-L63) 要求第 $`i`$ 行尚未删去 $`Q`$，即 $`\tau_i<R(Q)`$，这时后继串非空。上游的 [`Joint.pi2_ca 0`](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/ZThree/Equality.lean#L23-L26) 给出 $`\lvert T_1\rvert_{\mathrm{WO}}=R(Q)`$，其中 $`T_1`$ 为 `Tagged.T 1`。[`joint`](Proof/R5TriDepthHigh.lean#L76-L82) 另取 $`\sigma<\lvert T_1\rvert_{\mathrm{WO}}`$ 为前提。它给出两串 $`u_Q,v_Q`$，分别从 $`Q`$ 到达秩 $`B+1`$ 与 $`\sigma+1`$ 的图，并给出后者到前者的路径。两串相同当且仅当 $`B=\sigma`$。上游等式本身没有比较 $`S`$ 与 $`T_1`$ 的范数。

**从备用站数出发。** 在上游 [`Position 0`](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/Station/Position.lean#L47-L54) 中取备用站数 `w.n` 至少为 $`d`$ 的位置，以 $`G_d`$ 表示其中[秩最小的图](Proof/R5IblpStations.lean#L25-L44)。站数是位置的参数，与证明长度分开计量。[`bounded`](Proof/R5IblpStations.lean#L57-L67) 给出 $`R(G_d)\le R(\mathrm{expand}(Q,d))<R(Q)`$。零号展开为 $`0301`$，正数 $`d`$ 对应原版下标 $`d+1`$。

对[本原递归良序呈示](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/ThreeSort/Primitive.lean#L27-L35) $`q`$，[`start q d`](Proof/R5TriUpper.lean#L27-L30) 要求某个至少保留 $`d`$ 站的位置上，$`q`$ 对应的外部实数名含有一个数。[`start_iff`](Proof/R5TriUpper.lean#L43) 刻画了这一条件

```math
\mathrm{start}(q,d)\iff R(G_d)+1<\operatorname{ot}(q).
```

[`location`](Proof/R5TriUpper.lean#L57-L62) 要求同一 $`q`$ 满足 $`\sigma+1<\operatorname{ot}(q)`$ 和 $`\neg\mathrm{start}(q,d)`$。于是 $`\sigma+1<\operatorname{ot}(q)\le R(G_d)+1`$，消去两端的后继才得到

```math
B\le\sigma<R(G_d)\le R(\mathrm{expand}(Q,d))<R(Q).
```

在第一个前提不变时，若给出 $`\neg\mathrm{start}(q,d+1)`$，[`child`](Proof/R5TriUpper.lean#L65-L72) 直接得到 $`B<R(Q[d+2])<R(Q)`$ 和 $`\sigma+1\le R(Q[d+2])`$。

* [`above_checked`](Proof/R5TriUpper.lean#L76-L81) 给出第一个前提的充分条件。检验器要覆盖 $`S`$ 的可证良序谱，函数 $`f`$ 要沿有效结点的单步延长严格下降，还须 $`f([])+1<\operatorname{ot}(q)`$。
* [`ceiling`](Proof/R5TriUpper.lean#L85-L89) 对每个有 $`T_1`$ 良序证明的 $`q`$ 给出某个 $`d`$ 使 `start q d` 不成立。这个存在量词依赖 $`q`$，没有给出计算 $`d`$ 的程序，也没有提供满足第一个前提的 $`q`$。
* [`horizontal`](Proof/R5TriUpperCosts.lean#L22)、[`mask`](Proof/R5TriUpperCosts.lean#L57) 和 [`back`](Proof/R5TriUpper.lean#L33) 分别给出横移、构造深度 $`j`$ 的门表、从标记取得前驱的充分站数。为保留 $`b`$ 站，所需阈值依次为 $`c(b)=2b+2`$、$`c`$ 迭代 $`j+1`$ 次作用于 $`b`$、$`b+1`$。这些局部估计未给出同时满足上述两个前提的 $`q,d`$。

## 定义与证明来源

* 普通 BTBMS 的[种子和标准域](https://github.com/zball-bz/btbms-formalization/blob/4f31c78af5b13e779a2a98c2e93db511be2ef83d/lean/BTBMS/Expansion.lean#L240-L247)及[语法序](https://github.com/zball-bz/btbms-formalization/blob/4f31c78af5b13e779a2a98c2e93db511be2ef83d/lean/BTBMS/Statement.lean#L27-L30)沿用 zball-bz 对 [test_alpha0 原文](https://github.com/zball-bz/btbms-formalization/blob/4f31c78af5b13e779a2a98c2e93db511be2ef83d/paper/BTBMS_Independent_Reconstruction_20261027.pdf)的形式化。本文使用本仓库的全域良序证明。
* 原版 iBLP 的 [`op`](https://github.com/hzyhhzy/laver-table-results/blob/d736642700645d84b608f9cf264a91f80889d543/iblp/030/lean/IBLP030.lean#L150-L164)、[`fromLimit`](https://github.com/hzyhhzy/laver-table-results/blob/d736642700645d84b608f9cf264a91f80889d543/iblp/030/lean/IBLP030.lean#L14936-L14944) 和 [$`030`$ 的严格初段良序](https://github.com/hzyhhzy/laver-table-results/blob/d736642700645d84b608f9cf264a91f80889d543/iblp/030/lean/IBLP030.lean#L15283) 来自 HZY 的 `laver-table-results`。
* zball-bz 的 `IBLP-PTO-Lean` 提供[严格初段秩](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/dependencies/IBLPShift/Ranks.lean#L120)、[同秩图的唯一性](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/dependencies/TR/Corridor.lean#L18)、最短路检验和站的构造。下界还用到该库的 [`J_upper`](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/WeakBounds.lean#L39)，它证明 $`R(030111)`$ 不超过弱 $`\omega`$-Y 的序型。
* Phyrion1343 的 `WO-PTO-Lean` 提供 [`TBMS.PTO.Static`](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b4dc2463930f30eea58652e6055ad94e9380e1be/TBMS/PTO/Levels.lean#L8) 的有限反射条件，`TBMS-1Y-Lean` 提供核验 `tip` 地址用的 [`Raw.walk`](https://github.com/Phyrion1343/TBMS-1Y-Lean/blob/be6ab829f27091d9d98b2e09d3d5532cc7a159e2/tbms-y/btbms-lean/BFFinal.lean#L83)。版本与复验方法见[来源清单](SOURCES.md)和[构建说明](BUILD.md)。
