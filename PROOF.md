# 普通 BTBMS 的严格上界怎样证明

[主定理](Proof/R5TRExtraComplete.lean#L54) 把普通标准域的良序性与严格比较一并证明。先看[完整的比较链](Proof/R5TRExtraComplete.lean#L41)。记 <i>H</i> 为一份固定的递归良序呈示，<i>r</i> 为其中空根之前的序型。证明分成两段

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/proof-01-dark.svg">
    <img alt="B ≤ ∣S∣_(WO) ≤ r &lt; ot(H) = r + 1," src="equations/proof-01-light.svg">
  </picture>
</p>

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/proof-02-dark.svg">
    <img alt="ot(H) ≤ ∣D_1∣_(WO) ≤ ∣U∣_(WO)." src="equations/proof-02-light.svg">
  </picture>
</p>

第一段要从真正的展开规则得到 <i>B</i>，再把 <i>S</i> 的所有可证呈示放到同一空根之前。第二段要让集合论理论证明 **这份** <i>H</i> 良序。下面用 <i>L</i><sub><i>m</i></sub> 表示普通种子 `seed m`。谈集合论时，<i>L</i><sub>α</sub> 表示可构造层。

## 1　标准式与初段程序

在 test_alpha0 的[原文](https://github.com/zball-bz/btbms-formalization/blob/4f31c78af5b13e779a2a98c2e93db511be2ef83d/paper/BTBMS_Independent_Reconstruction_20261027.pdf)所研究的普通系统里，沿用 zball-bz 的形式化。该形式化的 [`BTBMS.Std`](https://github.com/zball-bz/btbms-formalization/blob/4f31c78af5b13e779a2a98c2e93db511be2ef83d/lean/BTBMS/Statement.lean#L27-L30) 由标准有限森林组成，按森林本身的语法序比较。由[种子出发经有限次成功展开](https://github.com/zball-bz/btbms-formalization/blob/4f31c78af5b13e779a2a98c2e93db511be2ef83d/lean/BTBMS/Expansion.lean#L194-L247)就得到这些森林。空森林可以在定义标准域时原地不动。论终止时，[真正的一步](Proof/R5AdmissibleDomainOrder.lean#L111) 要求源非空，且某个下标使 `BTBMS.expand` 恰好返回目标。这一步严格下降。

令 <i>I</i><sub><i>m</i></sub> 为全体满足 <i>x</i> ≤ <i>L</i><sub><i>m</i></sub> 的标准式。种子严格递增，每个标准式都落在某段中。由于 <i>I</i><sub><i>m</i></sub> 是[闭初段](Proof/R5AdmissibleDomainOrder.lean#L15)，段内一点的所有前驱也都在这段中。因此只要逐段证明良序，就得到[全域良序](Proof/R5AdmissibleDomainOrder.lean#L70) 和[序型公式](Proof/R5AdmissibleDomainOrder.lean#L161)

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/proof-03-dark.svg">
    <img alt="B = supm &lt; ωot(I_m)." src="equations/proof-03-light.svg">
  </picture>
</p>

用一个自然数编码种子号和有限展开下标表。对同一森林，先在所有成功历史中取最小码，再检验终值是否落在 <i>I</i><sub><i>m</i></sub>。这样得到[历史域](Proof/R5AdmissibleDomainHistory.lean#L19) 和它与 <i>I</i><sub><i>m</i></sub> 的[序同构](Proof/R5AdmissibleDomainHistory.lean#L68)。某个式可以从别的种子到达，取最小码时也考虑那些历史。

[三类理论](Proof/R5AdmissibleDomainTheory.lean#L17) <i>S</i> 用数、实数和实数族三类对象。实数编码数集，实数族可以编码实数间的关系。低型公式可带实数族参数，量词只遍历数和实数。理论有两类低型概括，有全体实数上的一份良序，并允许沿给定实数子域上的良序作低型递归，每行只读严格过去。这里的良序性以模型所拥有的族检验最小元。

目标 [`PerSeed`](Proof/R5AdmissibleDomain.lean#L52) 是对每个外部固定的 <i>m</i>，构造[域与比较程序](Proof/R5AdmissibleDomain.lean#L13)，使 <i>S</i> 证明针对这对索引的良序句。各段可以有不同的证明。用[标准结构中的可靠性](Proof/R5AdmissibleDomainStandard.lean#L81) 得到段内良序，再对序型取上确界，[逐种子界](Proof/R5AdmissibleDomain.lean#L60) 就是 <i>B</i> ≤ ∣<i>S</i>∣<sub>WO</sub>。这一步不要求 <i>S</i> 证明一个以 <i>m</i> 为变量的统一命题。

## 2　为什么归纳反例会给出原程序的轨迹

固定 <i>m</i>，在 <i>S</i> 的一个模型中工作，允许它有非标准自然数。假设段内归纳有反例。所谓可进集，是指只要一个域点的前驱全在其中，这个点也在其中。把反例中那个可进集遗漏的域点叫作坏点。每个坏点都有更小的坏点，但两者未必相差一步展开。把下降转为逐步运行，需要[共尾性](Proof/R5UpperSeedsHistory.lean#L63)。若历史的值满足

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/proof-04-dark.svg">
    <img alt="x &lt; y ≤ z," src="equations/proof-04-light.svg">
  </picture>
</p>

就能给 <i>z</i> 的历史追加一步，使新值仍不小于 <i>x</i>。运行中的历史无须每步重新取最小码。

**怎样把这条性质带进模型。** 域程序在码 <i>i</i> 上还要[核对前缀](Proof/R5UpperSeedsGuard.lean#L62)。对码不超过 <i>i</i> 的三元组，按适用条件检验严格线序、种子覆盖和上述延长性质，并搜索延长见证的公共界。在标准数上，[有限范围内总能找到界](Proof/R5UpperSeedsHistory.lean#L76)。在模型里，若坏点的数码有界，内部数归纳就能在其中取到序最小元。因此反例一旦存在，坏点的数码便[无界](Proof/R5UpperSeedsModel.lean#L15)，任何所需的三元组都在某次成功核验的范围内。

从 <i>L</i><sub><i>m</i></sub> 的零步历史出发，保持“当前历史的值覆盖某个坏点 <i>y</i>”。选更小的坏点 <i>x</i>，按核验结果延长一步，仍覆盖 <i>x</i>。模型内的[迭代](Proof/R5UpperSeedsModel.lean#L93) 和[概括](Proof/R5UpperSeedsModel.lean#L137) 给出编码整条历史序列的一个实数。

[投影](Proof/R5UpperSeedsTrajectory.lean#L101) 再把每份历史读成原生森林状态。所得 [`Trajectory`](Proof/R5UpperSeedsTrajectory.lean#L96) 从 `Raw.limitChild m` 的码开始，一个模型实数编码所有内部时刻的状态函数。每个内部时刻都有内部下标，使同一个 [`moveCode`](Proof/R5UpperSeedsTrajectory.lean#L25) 接受该步。其[标准规格](Proof/R5UpperSeedsTrajectory.lean#L14) 要求源非空，普通 `Raw.fs` 成功且返回下一状态。这里没有假定非标准状态都能在外部解成有限森林。

**这里有一项临时假设。** 投影和下节排除轨迹都可使用 [`Facts M`](Proof/R5UpperSeedsFacts.lean#L51)，即每个无搜索测试在标准数上成立的 ∀<i>x</i> ∃<i>y</i> 事实也在模型里成立。消去它时，先对固定种子的良序句用完备性，再取推导的[有限支持](Proof/R5UpperSeedsFacts.lean#L133)。把用到的有限多项测试[编入域程序](Proof/R5UpperSeedsFacts.lean#L57)。对每项，在输入 <i>i</i> 上要求存在界 <i>b</i>，使每个 <i>x</i> ≤ <i>i</i> 都有 <i>y</i> &lt; <i>b</i> 通过。标准输入总能通过。若新域中仍有归纳反例，反例码无界，从而这些测试对每个内部 <i>x</i> 都有见证，且新旧域在此模型中相同，回到已排除的情形。

因此，[实际得到的证明](Proof/R5UpperSeedsFacts.lean#L167) 在原来的 <i>S</i> 中，针对加了核验的域程序。[比较索引保持不变](Proof/R5UpperSeedsNative.lean#L61)。在一般模型中，加入核验可能收缩域，不能据标准数上的等价把证明改给另一个域程序。

## 3　从反轨迹到末级矛盾

[两个小种子](Proof/R5UpperSeedsSmall.lean#L87) 可以直接处理。第一次展开后，值严格小于 <i>L</i><sub>1</sub>，只剩空列组成的森林。此后每步都使摊平后的词长严格减少。第一步本身的输出长度可以没有统一上界。

现在固定 <i>m</i> ≥ 2，反设有上节的轨迹。用[同一状态函数和同一张图](Proof/R5TRAlignmentRead.lean#L31) 读取森林、列和槽。[每个内部时刻的等级界](Proof/R5TRRankModel.lean#L124) 有两个作用。每个所读高度的等级至多为 <i>m</i> − 1。若在这个高度内按原标号回指到它的宿主，回指处的高度等级严格更小。后一个性质排除中途的障碍，前一个性质保证最后真的读完。

### 3.1　怎样把下降带过一次切分

在一次切分中，把按某个标签归在一起、带有比较关系的记录称为一行。若有模型实数编码这行上的无限严格下降列，就称为[坏行](Proof/R5TRClockPay.lean#L24)。为了在坏行中稳定地选列，另用一份已知在模型内良序的辅助顺序，源码称为价格序。按价格比较两列的首个不同坐标，取字典序最小的下降列 [`Chosen`](Proof/R5TRClockChoice.lean#L50)。

价格序良序并不自动使无限列的字典序良序。[选列证明](Proof/R5TRClockChoice.lean#L61) 对每个内部长度取能延伸为下降列的最小前缀。不同长度的最优前缀在公共部分相合，由概括把它们合成一个实数。每一对相邻项已经在某个前缀中出现，所以合成的列仍严格下降。

随着比较用的游标在列中前移，每个切分位置都有相应的行。证明要把某个固定签名下的坏性一路传过去。在相邻位置，需核对所选项仍在相应行中、比较仍成立。若改到更早的标签，就用下文的换标检验。到了极限位置，[融合引理](Proof/R5TRClockFusion.lean#L89) 利用此前各次所选列按价格字典序不增。对任意 <i>i</i>，取此前出现过的最小的长 <i>i</i> + 2 的前缀。一旦取得它，以后就不能再改动这段。于是只需验证[最终稳定的一对相邻项](Proof/R5TRClockFusion.lean#L49) 在新位置仍给出所需的成员关系与严格比较。沿已有的切分次序[归纳](Proof/R5TRClockFusion.lean#L126)，得到从首行到末行的[坏性传递](Proof/R5TRClockBridge.lean#L24)，无需预设一条经过这些切分位置的共尾序列。

### 3.2　为什么要扩表并重新选列

记录附有时刻、森林内的地址和到达该处的登记历史，以便区分同一地址的不同出现。一列中的各个位置称为槽，提供这些槽的登记记录称为母记录。请求和令牌配成签名。令牌保证请求中每个母记录都在这次签名之前写过，并按辅助良序取[最早可用的令牌](Proof/R5TRAssemblyRequest.lean#L80)。普通请求点名母记录及其某个槽，末级却要询问所选母记录的全部槽。此时若仍要求每次登记都由指定槽的高度包含目标地址，末级读回就缺少依据。

[扩表规则](Proof/R5TRExtraLogBase.lean#L24) 增加全槽请求的情形。它用母记录本身判断是否允许发出请求。在这个请求下续写时，利用令牌找到先前记录，还要核对森林中的[真实连接](Proof/R5TRExtraStartBase.lean#L40)。对普通请求，[原签发条件仍成立](Proof/R5TRExtraLogBase.lean#L47)。改变的是反证中用的登记表，轨迹每步的 `moveCode` 始终相同。

无限轨迹本身给出[森林上的下降列](Proof/R5TRTerminalBody.lean#L146)。把初次截取后没有剩余槽的列作为[闭根](Proof/R5TRRegistrationBase.lean#L26)。将森林按最外层的块拆开，得到[闭根上的下降列](Proof/R5TRClosedOuter.lean#L35)，再按辅助序[选出一列闭根](Proof/R5TRJoinedPools.lean#L110)。据此筛选登记的初始地址。分解入选闭根的子块，可以[在筛后的首行读回下降](Proof/R5TRClosedSelectBody.lean#L99)，因而能在新表上[重新选择](Proof/R5TRClosedSelect.lean#L92)。后文只使用新表的选择，无须假设旧列仍然入选。

阅读 Lean 时，[声明变换](Proof/R5TRExtraStartLift.lean#L11) 将依赖原签发规则的声明换到扩表版本，连同证明项交给 Lean 检查。[首表](Proof/R5TRExtraStartBase.lean#L6) 和[程序选择](Proof/R5TRExtraStartProgram.lean#L6) 列出了所用入口。下文的实际轨迹指从这张表按规则逐级建立的 `Trace`，它和最初假设的森林轨迹 `Trajectory` 扮演不同角色。

### 3.3　为什么可以推进到第 <i>m</i> − 1 级

每一级把入选母记录的实际槽按键值排列，源码把这些键值叫作颜色。若新颜色的顺序已在模型内良序，就可以把它加进下一次递归的索引。证明[逐级推进](Proof/R5TRExtraStart.lean#L83) 时，必须先检验这份良序性，才能作下一次递归。

假如这一步受阻，某个非空颜色族便没有最小元。每个母记录只有模型内部有限多个槽。对与这个族相交的每一行取其中可用的最小键，就能在模型中抽出[键值严格下降、母记录两两不同的请求](Proof/R5TRClockRows.lean#L203)。这份请求有自己的令牌。证明只需处理该已达阶段的这个请求。

1. 沿登记历史核对[旧记录间的严格比较](Proof/R5TRExtraStrict.lean#L42)，再按块读回，得到[申请首行上的下降列](Proof/R5TRExtraStartFault.lean#L35)。
2. 在最初一段切分中，若所选列转向更早的标签，就从前后两条实选列上取一对坐标，同时给出价格和词序的严格比较。这里[沿真实发送路径比较余块](Proof/R5TRExtraPropagate.lean#L32)，得到[初始切分的换标检验](Proof/R5TRExtraPropagate.lean#L56)。
3. 在更高各级，若转入的行也坏，就在那一行的实选列中[找到同一个坐标](Proof/R5TRExtraHigherPair.lean#L102)，使转入项在行序和价格序上都比它小。行序比较利用[扫描后实际剩下的部分](Proof/R5TRExtraHigherNative.lean#L17)。若转入的行本来就没有下降列，检验直接成立。这样得到[高层换标检验](Proof/R5TRExtraHigher.lean#L49)。

两种比较必须落在同一对项上。若较小的项还能开始一条下降列，把它接到实选列的对应位置，行序保证接好后仍下降，价格序保证新列更小，违反[选择的最小性](Proof/R5TRPropagatePrice.lean#L69)。这正是排除下降列改走更早标签所需的局部事实。

这样，申请首行的坏性就[传到目标行](Proof/R5TRExtraStartPhysical.lean#L86)。然而目标行若有成员，它必须仍有达到当前等级的槽，沿请求追溯却只能落到严格较低的等级，故[目标行为空](Proof/R5TRExtraStartPhysical.lean#L79)。矛盾排除中途受阻的可能，[第 <i>m</i> − 1 级的实际轨迹遂存在](Proof/R5TRExtraStartJoin.lean#L52)。

### 3.4　末级为什么也不可能

这里要区分两个问题。沿已经建好的各级表，首行的坏性保证[每个位置总有某行坏](Proof/R5TRPage.lean#L23)，这个标签可以变化。在最后的位置，游标已越过所有槽，留下母记录本身的比较，于是能在母记录中选出下降列。扩表版本的 [`everyLast`](Proof/R5TRExtraStart.lean#L68) 给出唯一实选列 <i>q</i> 和全槽请求 <i>Q</i> = allSlots(<i>q</i>) 的唯一有效令牌 <i>t</i>。接下来要对固定签名 (<i>Q</i>,<i>t</i>) 证明两件互相冲突的事。

**首先，这次申请的首行必坏。** 要读回的是 <i>q</i> 中实际出现的母记录。槽已耗尽，它们的余体仍可按子块写成有限弱降词。这个表示就是[末体 `Body`](Proof/R5TRTerminalBody.lean#L100)。[子块分组](Proof/R5TRExtraBody.lean#L46) 后，当前组按真实登记读进申请行，闭子和旧名所对应的组读进已有行的好部，即不能作为下降列起点的部分。比较只需在实际出现的记录上保持严格次序。

若申请行没有下降列，各组就都在模型内良基。组序已经良序，因而[字母序](Proof/R5TRTerminalBody.lean#L71) 和[有限弱降词序](Proof/R5TRClockEvents.lean#L138) 都在模型内良序。这与所选母记录严格下降矛盾。故由[这张表上的末体](Proof/R5TRExtraBody.lean#L223) 可以[读回首行的坏性](Proof/R5TRTerminalBody.lean#L114)。

**其次，这次申请的首行不可能坏。** 从同一条到达末级的轨迹和 <i>q</i> 提取请求中的母记录，[第一段换标](Proof/R5TRExtraPropagate.lean#L54) 和[高层换标](Proof/R5TRExtraHigher.lean#L59) 都适用于这一个 (<i>Q</i>,<i>t</i>)。[逐槽回查](Proof/R5TRExtraTerminalBook.lean#L26) 确认两段中用的是实际入选的同一记录。于是可以用该轨迹产生的同一份代码[汇集各切分位置的检验](Proof/R5TRExtraTerminal.lean#L29)，把这次申请的坏性一路传到底。但到等级 <i>m</i>，所有槽的等级都小于它，[游标已经耗尽](Proof/R5TRTerminalCut.lean#L145)，最后一行连一个成员也没有。这就[排除了这样的末体](Proof/R5TRExtraPropagateRoute.lean#L62)。

[矛盾](Proof/R5TRExtraTerminal.lean#L38) 的两边用同一行、同一比较和同一令牌。若各自另选一列，便得不到这个矛盾。[`stopsAll`](Proof/R5TRExtraComplete.lean#L18) 由此排除反轨迹。[`fromNative`](Proof/R5UpperSeedsTrajectory.lean#L143) 接回历史扫描，合并两个小种子并按第 2 节消去辅助事实，得到 [`perSeed`](Proof/R5TRExtraComplete.lean#L30) 和 [`globalWO`](Proof/R5TRExtraComplete.lean#L32)。

## 4　把所有可证呈示放到同一棵树上

一份呈示 <i>Q</i> 给出域程序和比较程序。全域也允许用专门的标记表示。在标准自然数上，域和限制到域的关系要可判定，且在该域上实际良序。取序型时也只取这个域。定义见 `OneYTruth.Gap.DomainCode` 的 `Declared.Order`。集合论的 ∣<i>T</i>∣<sub>WO</sub> 取这些呈示中由 <i>T</i> 证明指定良序句者的序型上确界，见 `OneYTruth.BareGap.Spectrum` 的 `Bare.proves` 和 `Bare.pto`。对于三类理论，[∣<i>S</i>∣<sub>WO</sub> ](Proof/R5AdmissibleDomainTheory.lean#L19) 使用相应三类演算中的证明。

**证明头。** 由 <i>S</i> 对 <i>Q</i> 的良序证明，可以[推出同一对索引的无下降列句](Proof/R5AdmissibleRootProof.lean#L22)。把程序索引和这份推导的码合成一个头 <i>h</i>。[检验器](Proof/R5UpperChecker.lean#L45) 保证有通过的证明码恰好对应有该句的推导。它不需要判定程序总性。由 <i>S</i> 的标准模型，[每个通过的头](Proof/R5AdmissibleRootProof.lean#L41) 所给的域内关系都良基。

**树与顺序。** 保留空串作根。先写一个通过的头，再写任意起点 <i>x</i><sub>0</sub>，然后逐次附上 (<i>x</i><sub><i>i</i>+1</sub>,<i>t</i><sub><i>i</i></sub>)。其中 <i>t</i><sub><i>i</i></sub> 给出三次有界计算的步数界，供检验器重算两端的域资格和 <i>x</i><sub><i>i</i>+1</sub> ≺ <i>x</i><sub><i>i</i></sub>。全域标记直接满足域检验。对指定呈示，[存在证书恰好等价于域内的一条边](Proof/R5AdmissibleRootTree.lean#L57)。因此域外起点没有后继。

把有限串用自然数编码，按 [Kleene–Brouwer 序](Proof/R5AdmissibleRootTree.lean#L84) 比较。真延长在前，互不延长的串按首差处的自然数比较。无效码按数序放在所有有效码之前。每个头下的关系都良基，所以[这个序在全数域上良序](Proof/R5AdmissibleRootTree.lean#L130)。记它的受检程序呈示为 <i>H</i>。

**根前能容纳多大的序型。** 记串 <i>u</i> 在 <i>H</i> 中的位置为 <i>p</i>(<i>u</i>)。固定 <i>Q</i> 的一个通过头 <i>h</i>。对每个域点 <i>x</i>，在该头下所有末点为 <i>x</i> 的有效串中，取[位置最小的一个](Proof/R5AdmissibleRootRank.lean#L43) <i>u</i><sub><i>x</i></sub>。至少有串 &#91;<i>h</i>,<i>x</i>&#93; 可选。若 <i>x</i> ≺ <sub><i>Q</i></sub><i>y</i>，就能给 <i>u</i><sub><i>y</i></sub> 追加一步到 <i>x</i>，所得串 <i>v</i> 满足

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/proof-05-dark.svg">
    <img alt="p(u_x) ≤ p(v) &lt; p(u_y), p(u_x) ≤ p([h,x]) &lt; p([h])." src="equations/proof-05-light.svg">
  </picture>
</p>

这给出从 <i>Q</i> 的域到证明头之前的初段的严格保序映射，所以 ot(<i>Q</i>) ≤ <i>p</i>(&#91;<i>h</i>&#93;)。对所有呈示取上确界得到[非严格界](Proof/R5AdmissibleRootProof.lean#L51) ∣<i>S</i>∣<sub>WO</sub> ≤ <i>p</i>(&#91;&#93;) = <i>r</i>。即使所有头的位置在根前共尾也无妨。**空根本身仍是 <i>H</i> 中一个点**，且它是最后一点。因此[整序型恰为](Proof/R5AdmissibleRootRank.lean#L101) <i>r</i> + 1。这就是严格号的来源。

## 5　右端的两个集合论理论

<i>K</i> = KP<sub>ω</sub> + ∃ω<sub>1</sub>，其中 KP<sub>ω</sub> 含无穷、全公式集合归纳以及 Δ<sub>0</sub> 分离与收集。ω<sub>1</sub> 是环境模型中的第一不可数序数，即最小的非零且没有从 ω 到它的集合满射的序数。`KPLevels.Theory` 给出 `Schema.K`，`KPLevels.KNamed` 的 `Schema.KNamed` 还为可构造宇宙中的相应对象引入定义性标记。

称序数 α 可容许，是指模型中的构造层 <i>L</i><sub>α</sub> 包含 ω 作为元素，并通过[KP<sub>ω</sub> 的内部检验](Proof/R5AdmissibleModelKP.lean#L29)。这里要核对固定封闭条件，还要用赋值表和满足表核对全部内部公式码的归纳，以及有界公式码的分离、收集。这一定义连最早的枚举项也要求有无穷。

* [<i>D</i><sub>1</sub> ](Proof/R5AdmissibleModelSentence.lean#L119) 在 `KNamed` 上加[存在一个严格高于 ω<sub>1</sub> 的可容许层](Proof/R5AdmissibleModelSentence.lean#L95)。
* [<i>U</i> ](Proof/R5UpperEnumerationSentence.lean#L101) 在 `KNamed` 上加一条一阶句 [`Sentence.existsGraph`](Proof/R5UpperEnumerationSentence.lean#L24)。这就是此处 KP + Ω(ω<sub>1</sub> + 1) 的约定。

[枚举句的语义](Proof/R5UpperEnumerationSentence.lean#L43) 要求有一张严格递增的集合图 Ω，其中 Ω(<i>i</i>) 表示从 0 起编号的第 <i>i</i> 个可容许序数。它的[下标](Proof/R5UpperEnumerationGraph.lean#L38) 从 0 到 ω<sub>1</sub> + 1，两端都取，故定义域是 ω<sub>1</sub> + 2。其[值域](Proof/R5UpperEnumerationGraph.lean#L50) 恰为不超过末值的所有可容许序数。

若有 Ω(<i>i</i>) &lt; <i>i</i>，在模型内取最小的这种下标 <i>i</i>。令 <i>j</i> = Ω(<i>i</i>)，则 Ω(<i>j</i>) &lt; Ω(<i>i</i>) = <i>j</i>，矛盾。故 Ω(ω<sub>1</sub> + 1) ≥ ω<sub>1</sub> + 1 &gt; ω<sub>1</sub>。取[末值本身](Proof/R5UpperEnumerationGraph.lean#L89) 就满足 <i>D</i><sub>1</sub> 的要求。于是可把 <i>D</i><sub>1</sub> 的良序证明[按同一呈示转给 <i>U</i> ](Proof/R5UpperEnumeration.lean#L52)，并得[范数的单调性](Proof/R5UpperEnumeration.lean#L57)。

**这里的  ≤  能取等号。** 本文开头比较链中的 ∣<i>D</i><sub>1</sub>∣<sub>WO</sub> ≤ ∣<i>U</i>∣<sub>WO</sub> 是 Lean 主定理所需的方向。[补充证明](EQUIVALENCE.md) 从 <i>D</i><sub>1</sub> 的任意见证出发，在模型内构造整张枚举图。它先证明 ω<sub>1</sub> 以下的可容许序数按大小排列的序型为 ω<sub>1</sub>，再证明 ω<sub>1</sub> 本身可容许。因此下标 ω<sub>1</sub> + 1 处应取严格高于 ω<sub>1</sub> 的**最小**可容许序数，原见证可以更大。这个反向论证及由此得到的等号尚未在 Lean 中形式化。

## 6　为什么 <i>D</i><sub>1</sub> 能证明同一个 <i>H</i> 良序

第 4 节的标准模型论证只处理外部的有限证明。这里要在 <i>D</i><sub>1</sub> 的任意模型里处理内部可能非标准的证明头，且不能假定模型的序数在外部良基。

### 两层共享什么

在环境模型 <i>V</i> 中取其可构造宇宙 <i>N</i> = <i>L</i><sup><i>V</i></sup>，由 <i>D</i><sub>1</sub> 取得内层 <i>M</i> = <i>L</i><sub>α</sub><sup><i>N</i></sup>。记 <i>a</i> = ω<sub>1</sub><sup><i>N</i></sup>，则 <i>a</i> ≤ ω<sub>1</sub><sup><i>V</i></sup> &lt; α。由[层的构造](Proof/R5AdmissibleModelLayer.lean#L52) 和[满足表的转移](Proof/R5AdmissibleModelLayer.lean#L189)，内层通过所需的公理检验。<i>N</i> 的实数都已出现在 <i>L</i><sub><i>a</i></sub><sup><i>N</i></sup> 中，所以 <i>M</i> 和 <i>N</i> [共享实数](Proof/R5AdmissibleModelLayer.lean#L86)，也有相同的自然数和[第一不可数序数](Proof/R5AdmissibleModelLayer.lean#L96)。

在 <i>N</i> 中，用共同的 ω 和实数集 ℛ 作前两类，用 <i>M</i> 中所有 ℛ 的子集组成第三类，即

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/proof-06-dark.svg">
    <img alt="ℱ = {X ∈ M∣X ⊆ ℛ}." src="equations/proof-06-light.svg">
  </picture>
</p>

[这份三类结构](Proof/R5AdmissibleModelScene.lean#L111) 提供全体实数的良序，并且凡实数子域上的关系满足内部良序检验，内层就有它到某序数的同构图。这里使用 `KPLevels.ReadClock` 的 `Scene.ranked_clock`。图本身能够跨层验证，后续递归可沿该排名进行。

### 为什么低型公式在内部也可靠

[实际比较程序](Proof/R5TranslateCombinedEval.lean#L34) 同时有标准数上的求值方程和模型内的比较方程。程序除检查节点外，还[重查头、第一条边和随后每条边的证书](Proof/R5UpperKBMachine.lean#L89)。因此即使在非标准模型里，也能从通过的头[构造实际的边图和证明翻译表](Proof/R5TranslateCombinedEval.lean#L52)。边图逐对表示存在合格证书的关系。

翻译证明时要处理可能非标准长的公式和赋值。由[有限参数列的封闭性](Proof/R5AdmissibleModelLayer.lean#L125)，只要内部有限列的各项在 <i>M</i> 中，整列也在 <i>M</i> 中。对实际用到的低型公式，[同一个译本在内外满足表上的读值相合](Proof/R5TranslateRepresent.lean#L43)。有了这一步，两个公理模式都能在同一张翻译表上核对。

* **概括。** 在内层借助小满足表，从数域或实数域分离出所需集合。把测试对象逐个代回外层表，便可核对成员关系和原公式等价。[同一个见证构造](Proof/R5CAQuery.lean#L24) 分别给出数集和实数族。
* **递归。** 先[确定要用的公式和参数](Proof/R5ClockQueryRun.lean#L72)，再沿已排名的顺序求解。两份部分解若在公共初段第一次不同，在那一点读到的严格过去相同，应当给出同一行。因此可以收集前驱的部分解、合并并补上当前行，[得到完整的解](Proof/R5AdmissibleSemanticsRec.lean#L115)。对每个索引，给公式的历史正是这份解的[严格过去](Proof/R5AdmissibleSemanticsModel.lean#L62)。

[两种检验合并](Proof/R5TranslateCombinedJoined.lean#L39) 后，连同逻辑、算术等行的核对，[逐行可靠性](Proof/R5AdmissibleSemanticsProof.lean#L141) 适用于内部证明。末句对准刚才的边图，[通过的头排除了实数编码的下降列](Proof/R5TranslateCombinedComplete.lean#L42)。这里检验的是每个内部通过的头，单凭外部证明的可靠性还得不到这一步。

### 从内部下降列回到证明头

若 <i>N</i> 内有 <i>H</i> 的下降列，利用同一个比较程序，可以在 <i>N</i> 内[抽出分支](Proof/R5UpperKB.lean#L148)。每个内部长度的前缀都由某个通过检查的节点实现。第一项固定了证明头，此后依次读出起点和带证书的各步。去掉证书后就得到这个头禁止的下降列。[`checked_internal`](Proof/R5TranslateCombinedComplete.lean#L44) 据此给出实际程序的线性和无内部下降列。

最后在 <i>N</i> 中对这个数域线序应用 `KPLevels.Exhaust` 的 `KP.rank_below`。既然下降列已排除，就有一张集合图把该序同构到某个序数。<i>N</i> 与 <i>V</i> 共享自然数，同一程序的读值相合，[同一张排名图可移回环境](Proof/R5AdmissibleRootModel.lean#L90)。由它可以对环境中的任意实数验证[良序句](Proof/R5AdmissibleRootModel.lean#L38)，无须假定 <i>V</i> 的实数都属于 <i>N</i>。

对所有 <i>D</i><sub>1</sub> 模型都成立，就由完备性得到 [<i>D</i><sub>1</sub> 对 <i>H</i> 的证明](Proof/R5AdmissibleRoot.lean#L45)。第 5 节又把它送到 <i>U</i>，故 <i>r</i> + 1 ≤ ∣<i>U</i>∣<sub>WO</sub>。结合第 4 节的 <i>B</i> ≤ <i>r</i>，得到[普通标准域的严格上界](Proof/R5TRExtraComplete.lean#L35)。
