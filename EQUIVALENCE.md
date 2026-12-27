# 为什么 $\Omega(\omega_1+1)$ 是 $\omega_1$ 上方第一个可容许序数

本文补充[证明导读](PROOF.md)第 5 节。记 $\kappa=\omega_1$。在 $D_1$ 中， $\kappa$ 以下的可容许序数按大小排列恰有序型 $\kappa$，且 $\kappa$ 自身可容许。因此从 $0$ 编号时， $\Omega(\kappa)=\kappa$。枚举不许跳项，下一项 $\Omega(\kappa+1)$ 正是严格高于 $\kappa$ 的最小可容许序数。下面证明这两件事，并构造整张枚举图。

## 两个理论

令 $K=\mathsf{KP}_\omega+\exists\omega_1$，其中有无穷公理、全公式集合归纳及 $\Delta_0$ 分离和收集。 $\kappa$ 是环境中最小的非零且没有从 $\omega$ 到它的集合满射的序数。可数允许空集，非空时要求有这样的满射。可数序数的后继仍可数，故 $\kappa$ 是大于 $\omega$ 的极限序数。

称 $\beta$ [可容许](Proof/R5UpperEnumerationGraph.lean#L11)，指 $\omega\in L_\beta$ 且该层通过[内部公理检验](Proof/R5AdmissibleModelKP.lean#L29)。除传递、配对和并集封闭外，检验用集合满足表核对全部内部公式码的归纳，以及全部内部有界公式码的分离和收集。

* $D_1$ 在 $K$ 上[增加一条公理](Proof/R5AdmissibleModelSentence.lean#L118)，要求[有某个可容许的序数](Proof/R5AdmissibleModelSentence.lean#L95) $\alpha>\kappa$。
* $U=\mathsf{KP}+\Omega(\omega_1+1)$ 在 $K$ 上[增加一条公理](Proof/R5UpperEnumerationSentence.lean#L100)，要求[存在严格递增的集合图](Proof/R5UpperEnumerationGraph.lean#L18)，[下标](Proof/R5UpperEnumerationGraph.lean#L38) 从 $0$ 到 $\kappa+1$，两端都取，[值域](Proof/R5UpperEnumerationGraph.lean#L50) 恰为不超过末值的所有可容许序数。

**定理** $D_1$ 与 $U$ 等价。保留共同的程序命名时，两者对每份呈示的良序句也有相同的可证性，故

$$
\lvert D_1\rvert_{\mathrm{WO}}=\lvert U\rvert_{\mathrm{WO}}.
$$

$U\Rightarrow D_1$ 已有 [Lean 证明](Proof/R5UpperEnumeration.lean#L48)。若有 $\Omega(i)<i$，取最小的这种 $i$，则 $j=\Omega(i)$ 也是下标，且 $\Omega(j)<\Omega(i)=j$，矛盾。故[末值](Proof/R5UpperEnumerationGraph.lean#L81)至少为 $\kappa+1$。反向蕴涵和上面的等号由下文给出纸面证明，尚未在 Lean 中形式化。

## 在环境中检验可容许性

在任意 $D_1$ 模型内部工作，取 $M=L_\alpha$ 如上。以下的集合、有限性和归纳一律在这个环境中理解，允许它从外部看来不良基。

先说明 $\mathsf{KP}_\omega$ 中使用的集合构造。把存在量词的见证和辅助证书打包，再用 $\Delta_0$ 收集，就得到 $\Sigma_1$ 收集。收集后可用有界检验滤掉无效证书。若正反两面都有存在证书，收集逐点判定的证书便给出 $\Delta_1$ 分离。对处处有值的单值 $\Sigma_1$ 运算也由此取得给定集合上的图。

这里的递归沿序数或沿集合上的隶属关系进行。对由各前驱值唯一决定下一值的 $\Sigma_1$ 规则，部分解记录一个向下封闭的定义域、值图和逐点计算证书。检验只需遍历这些集合，所需的成批证书由收集取得。两解在公共域上一致，由集合归纳逐点证明。再用集合归纳证明各点都有部分解，归纳步收集直接前驱的部分解，合并相容的图并添上当前值。最后在所需集合上再收集一次即可。限制在集合 $X$ 上时，直接前驱是 $x\cap X$，归纳仍沿环境的 $\in$ 进行。

配对、收集和有界分离给出乘积，按长度从空列反复追加得到集合 $a^{<\omega}$。按树高从原子开始生成各元数的合法公式，再对 $\omega$ 取并。这一生成过程恰好给出语法检验接受的码。生成树本身给出合法性证书。反过来，从合格根出发，证书保证所需子式也合格，且每个子式都在父码的有穷次隶属下降处。由集合归纳，各子式都有有限树，拼合即得根的有限树。这里可把归纳命题加强到同时断言当前集合及其传递闭包中的所有合格码都有树，传递闭包由反复取并得到。公式树可用自然数编码，树与集合形式的码按节点互译。

对[有界码证书](Proof/R5AdmissibleModelCodes.lean#L12)，须在合法码上核对每个量词都用旧槽作界。即使所给封闭集有多余元素，也可只沿根所需的子式检查。按子式归纳，封闭证书蕴涵逐节点检验通过，反过来取所经节点即给出证书。

在集合结构 $a$ 上，对每个高度和相容赋值递归填表。原子读等号与隶属，布尔运算读子表，存在量词遍历 $a$ 并追加一槽。每一行都由有界分离得到，合并即得满足表。反过来，任一通过检验的赋值域只含合法有限列，又含空列且对追加封闭，故按长度归纳包含全部合法有限列。在此共同赋值域上，按公式树高归纳即得各表读值一致。因而[追加两槽的模式检验](Proof/R5AdmissibleModelKP.lean#L12)可限制在合法码、赋值及层中元素上。用表对每个定义及参数列从 $a$ 分离出相应子集，再取这些子集的集合，便得到 $\operatorname{Def}(a)$。以此作后继步，在极限取并，就有直到任意给定序数的构造历史。

在含 $\omega$ 的传递 $\mathsf{KP}_\omega$ 集合中，对属于它的 $a$，上述计算与环境相同。逐次追加表明每条内部有限的本层元素列都在层内。语法树及其所需证书同理。按树高归纳，满足表逐项一致，再按序数归纳得到同样的构造层。于是对层内序数的可容许性判定双向绝对，连模式检验的赋值范围也相同。此外，任意两个传递集合对共有参数的合法有界码读值相同，因为量词只遍历旧槽所指集合的元素。这些归纳覆盖环境中可能非标准的码。

由构造归纳， $L_\xi$ 传递且其中的序数组成 $\xi$。后继步保留旧元素，旧层的序数全体可定义，且新序数只能是旧层的子集。旧层本身也由恒真式定义，故 $L_\xi\in L_{\xi+1}$。 $M$ 由[内部检验](Proof/R5AdmissibleModelKP.lean#L87)满足 $\mathsf{KP}_\omega$，序数对后继封闭，所以 $\alpha$ 是极限。由历史绝对性， $M$ 满足 $V=L$。在环境中用 $M$ 的满足表读取固定的可容许性公式，有界分离给出

$$
C=\lbrace \beta<\alpha\mid M\models \operatorname{Adm}(\beta)\rbrace.
$$

这里 $\operatorname{Adm}(\beta)$ 表示 $L_\beta$ 含 $\omega$ 为元素且通过检验。由上面的绝对性， $C$ 恰好收齐环境中 $\alpha$ 以下的可容许序数。

## 可数初等包与坍缩

先给 $M$ 一份环境中的良序。对 $\gamma\leq\alpha$， $L_\gamma$ 的元素可由有限定义树表示。每个节点写下 $\delta<\gamma$ 和在 $L_\delta$ 上作定义的公式，子树表示所用参数，各子树的层号严格更小。沿 $\gamma$ 归纳即知表示完备，后继步对有限多个参数逐个接上表示，所需的有限选择由长度归纳给出，极限步取并。树及其求值图都是集合，树形与公式用自然数编码，层号列属于 $\gamma^{<\omega}$，利用构造历史和各层满足表自下而上求值。

先排树形和公式的合并数码，再按字典序排定长的层号列。任一非空子集先取最小数码，再逐坐标取仍可延伸的最小层号，就有最小树。按各元素的最小表示排列即得所求良序。还可看出，若 $0<\gamma<\kappa$，只用一个从 $\omega$ 到 $\gamma$ 的满射，把层号换成自然数便能枚举全部表示。无效码令其取值为空集，故 $L_\gamma$ 可数。 $L_0$ 为空集。

给定可数的 $P\subseteq M$，把 $\omega$ 及其所有元素也列入生成元。对每个内部存在公式和每条相容参数列，按 $M$ 的满足表选良序最小见证，无见证取空集。这些 Skolem 函数的合并图由有界分离取得。以生成元的枚举号作常元，用全部这些函数组成内部有限项，令 $X$ 为各项在 $M$ 中的值所成的集合。项有自然数编码，计算记录属于 $M^{<\omega}$。在 $\omega\times M$ 上用这些记录作有界分离即得求值图，无效码仍取空集，故 $X$ 可数。给定取值于 $X$ 的有限参数列和相应的函数符号，逐项取最小表示码便能拼成新的函数项。故 $X$ 对这些函数封闭。对公式树归纳，存在步用此封闭性，便知 $X$ 与 $M$ 对取自 $X$ 的赋值读值相同。

在环境中沿隶属关系递归作

$$
\pi(x)=\lbrace \pi(y)\mid y\in x\cap X\rbrace\quad(x\in X),\qquad Y=\pi[X].
$$

$X$ 由初等性满足外延公理。对 $x$ 作集合归纳，若 $\pi(x)=\pi(x')$，则两边的每个前驱都在另一边有同像前驱，归纳假设使它们相等，故 $x=x'$。所以 $\pi$ 把 $X$ 同构到传递集合 $Y$，固定所有自然数及 $\omega$。它逐项搬运有限赋值，按树高归纳保持满足表的读值。

于是 $Y$ 也通过内部检验。具体说，对任一内部公式码，把它填入归纳模式，若有界还可填入分离、收集模式。追加变量、改换槽位和组成模式实例都是有限树运算，按子式归纳可知所得实例的读值正是相应的[模式条件](Proof/R5AdmissibleModelKP.lean#L19)。每条 $Y$ 中的有限赋值都可用 $\pi^{-1}$ 逐项拉回。因此 $M$ 通过的每个实例在 $Y$ 中也成立。配对和并集封闭由对应的一阶公理转移，传递性由坍缩直接得到。

令 $\theta=Y\cap\mathrm{Ord}$。 $Y$ 满足 $V=L$，且其序数对后继封闭。由历史绝对性，对每个 $\xi<\theta$ 都有 $L_\xi\in Y$，而 $Y$ 的每个元素都在某个这样的层中。故 $Y=L_\theta$， $\theta$ 可容许。枚举 $X$ 后取像，把非序数值改为 $0$，便枚举了 $\theta$。故 $\theta<\kappa$，否则把不小于 $\kappa$ 的值也改为 $0$ 就能枚举 $\kappa$。又若 $\beta\in X\cap C$，则 $M\models\operatorname{Adm}(\beta)$，从而 $Y\models\operatorname{Adm}(\pi(\beta))$。再用绝对性， $\pi(\beta)$ 是环境中小于 $\theta$ 的可容许序数。

## $\kappa$ 以下有多少项

令 $A=C\cap\kappa$。在 $A$ 上沿隶属关系递归，令 $r(\beta)=\lbrace r(\xi)\mid\xi\in A\cap\beta\rbrace$。归纳得各值是序数，严格递增且 $r(\beta)\leq\beta$。值域是序数 $\lambda\leq\kappa$，倒转集合图便得 $A$ 的递增枚举。

若 $\lambda<\kappa$，则 $A$ 可数。取 $P=A$，使 $A\subseteq X$。上述坍缩给出 $\theta\in A$，却又把 $A$ 保序嵌入 $A\cap\theta$。后者的序型是 $r(\theta)<\lambda$，矛盾，因为序数间的严格递增映射逐点不小于下标。故 $\lambda=\kappa$。

## 为什么 $L_\kappa$ 也通过检验

$L_\kappa$ 传递且含 $\omega$ 为元素。对同一较小层中的元素作配对或并集，结果在下一层，因为可在该层上定义，故固定封闭条件成立。任取公式码及参数，若归纳前件成立，则在环境中对“属于 $L_\kappa$ 就在该层满足表中读真”作集合归纳，便得归纳结论。

现取有界公式码 $f$、待分离或收集的集合 $b\in L_\kappa$ 和由 $L_\kappa$ 中元素组成的内部有限参数列 $\vec p$。分离时把固定的第二槽也计入参数。取 $\gamma<\kappa$ 使 $b$ 和各参数都属于 $L_\gamma$，只需对有限多个出现层号取最大值。用可数集

$$
P=L_\gamma\cup\lbrace \kappa,L_\kappa\rbrace\subseteq M
$$

再作一次初等包和坍缩。因 $L_\gamma$ 传递且整个包含于 $X$，集合归纳给出 $\pi$ 逐点固定 $L_\gamma$。由初等性和历史绝对性，

$$
\pi(L_\kappa)=L_\eta,\qquad \eta=\pi(\kappa)<\theta<\kappa.
$$

故 $b$ 和 $\vec p$ 的各项都在 $L_\eta$ 中，且 $b\subseteq L_\eta$。有界分离可直接在 $L_\theta$ 中进行。所得子集属于 $L_\theta\subseteq L_\kappa$，由有界绝对性恰好分出所需元素。

若收集前件成立，即

$$
L_\kappa\models\forall x\in b\quad\exists y\ f(\vec p,x,y),
$$

则在 $M$ 中也能用 $L_\kappa$ 的满足表读出这个前件，因为 $L_\kappa\in M$，且该表与环境中的表一致。具体地，对每个 $x\in b$，存在 $y\in L_\kappa$，将 $x,y$ 依次追加到 $\vec p$，查表可见 $f$ 为真。这是以 $L_\kappa,b,\vec p,f$ 为参数的固定一阶断言。

初等性使 $X$ 对配对和并集封闭，所以按长度归纳，参数列本身也在 $X$ 中并被 $\pi$ 固定。码 $f$ 由自然数和有限配对构成，同样在 $X$ 中并被固定。断言经坍缩在 $L_\theta$ 中成立，那里对 $L_\eta$ 的满足表又与环境一致，故

$$
L_\eta\models\forall x\in b\quad\exists y\ f(\vec p,x,y).
$$

每个 $x\in b$ 因而在 $L_\eta$ 中有见证。由有界绝对性，同一见证在 $L_\kappa$ 中仍有效。又 $L_\eta\in L_{\eta+1}\subseteq L_\kappa$，所以取 $L_\eta$ 本身作收集集即可。至此 $\kappa$ 可容许。整个论证无需环境的选择公理或 $\kappa$ 的正则性。

## 完成枚举并比较良序句

在 $C\cup\lbrace \alpha\rbrace$ 中取严格高于 $\kappa$ 的最小元 $\tau$，候选至少有 $\alpha$。向 $r^{-1}$ 添入 $(\kappa,\kappa)$ 和 $(\kappa+1,\tau)$ 两对，得到定义域为 $\kappa+2$ 的严格递增集合图。由 $C$ 的刻画，直到 $\tau$ 没有遗漏，故满足 $U$ 的[枚举句](Proof/R5UpperEnumerationSentence.lean#L43)。这也确定了任何合格枚举的末值，因为递增且无遗漏使每一项都由此前各项唯一确定。

这就证明了 $D_1\Rightarrow U$。两个新增句只涉及隶属关系。保持共同的 `KNamed` 解释不变， $D_1$ 的[模型](Proof/R5AdmissibleModelSentence.lean#L140)和 $U$ 的[模型](Proof/R5UpperEnumerationSentence.lean#L124)因而相同。对任一递归良序呈示 $Q$，固定其域程序或全域标记以及比较程序。由一阶可靠性与完备性，有

$$
D_1\vdash\mathrm{WO}(Q)\quad\Longleftrightarrow\quad U\vdash\mathrm{WO}(Q).
$$

Lean 已给出从 $D_1$ 向 $U$ [转移证明的方向](Proof/R5UpperEnumeration.lean#L52)。两边对完全相同的呈示取实际序型的上确界，故良序范数相等。记 $B$ 为普通 BTBMS 全部标准有限式的序型，结合[已证的严格上界](Proof/R5TRExtraComplete.lean#L41)得到

$$
B<\lvert D_1\rvert_{\mathrm{WO}}=\lvert U\rvert_{\mathrm{WO}}.
$$
