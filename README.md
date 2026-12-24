# 普通 BTBMS 的严格上界

[PDF](BTBMS-KP.pdf)

记 $B$ 为[普通 BTBMS][bt] 全部标准有限式的序型，不计形式顶元。本文证明

$$
\boxed{B<|\mathsf{KP}+W(\omega_1+1)|_{\mathrm{WO}}.}
$$

## 1　理论与论文输入

令 $K=\mathsf{KP}_\omega+\exists\omega_1$，其中 $\mathsf{KP}_\omega$ 含无穷、全公式集合归纳、$\Delta_0$ 分离与收集。记 $\Omega$ 为模型中首个大于 $\omega$ 且没有从 $\omega$ 到它的集合满射的序数。按[程序与良序句的约定][kp]，$|T|_{\mathrm{WO}}$ 是所有由 $T$ 证明良序的实际递归呈示的序型上确界。良序句指明域与比较所用的程序，证明针对这份命名程序。即使两个程序在标准自然数上给出相同的序，可证性也可能不同。

称 $\alpha$ **可容许**，若 $L_\alpha\models\mathsf{KP}_\omega$，由集合满足表检验全部内部公理码。本文的 $W$ 从下标 $0$ 起严格递增地枚举可容许序数。记 $U=\mathsf{KP}+W(\omega_1+1)$，即在 $K$ 上加断言 $W(\Omega+1)$ 存在，要求有定义域为 $\Omega+2$ 的集合图，依次列尽不超过末值的可容许序数。这里 $\Omega+1$ 表示末项的下标，从 $W(0)$ 算起共列出 $\Omega+2$ 项。其实只需

$$
D_1=K+\exists\alpha\,(\alpha>\Omega\land L_\alpha\models\mathsf{KP}_\omega).
$$

沿枚举图归纳得 $W(\xi)\ge\xi$，故 $W(\Omega+1)\ge\Omega+1>\Omega$。取图中首个严格超过 $\Omega$ 的值即得所需的第一层，因而 $U$ 蕴含 $D_1$。若另用函数 $J$ 从零严格递增枚举递归不可达序数，$J(\Omega+1)$ 存在也蕴含 $D_1$，因为递归不可达序数本身可容许。

取 *A Real-Indexed Transfinite Recursion Upper Bound for BTBMS* 第 2 节的理论 $S$。它指定全体实数的一份良序，允许沿任一已有实数子域上的良序作低型递归。由该文定理 1.1 及第 7、8 节，对每个外部固定的自然数 $m$，$S$ 证明由顶元第 $m$ 个基本列项 $L_m$ 截出的闭初段 $I_m$ 的递归呈示良序。以有限展开史的最小码表示标准式，这些初段穷尽标准域，故

$$
I_m=\{x\in\mathrm{Std}:x\le L_m\},\qquad
B=\sup_{m<\omega}\operatorname{ot}(I_m)\le |S|_{\mathrm{WO}}.
$$

下文证明 $|S|_{\mathrm{WO}}<|D_1|_{\mathrm{WO}}$，无需 $S$ 对变量 $m$ 给出统一证明。

## 2　共享实数与良序排名

在 $D_1$ 的任意模型中取上述 $\alpha$，以内部可构造宇宙 $N=L$ 为外层，以集合 $M=L_\alpha^N$ 为内层。由[内模型定理][inner]和[遗传可数集的刻画][hc]，$N$ 满足 $\mathsf{KP}_\omega$，且

$$
a=\omega_1^N\le\Omega<\alpha,\qquad L_a^N=\mathrm{HC}^N.
$$

构造层与集合满足表在这里绝对，故 $M$ 满足 $\mathsf{KP}_\omega+V=L$。以下均在模型内部论证，不要求其序数在外部良基。$N$ 的每个实数及每个 $\xi<a$ 的可数性见证都在 $L_a^N$ 中，$M$ 又不可能多出从 $\omega$ 到 $a$ 的满射。两层因而有相同的 $\omega$、第一不可数序数 $a$ 和实数。由 $L_a^N\in M$ 作有界分离，得 $\mathcal R=\mathbb R^N\in M$。在 $M$ 中取 $\mathcal R$ 的一份可构造良序 $\triangleleft$ 及其到序数的同构，外层也可据此选取最小元。

在 $N$ 中令 $\mathcal F=\{X\in M:X\subseteq\mathcal R\}$。实数对用交织编码，关系和表因而也可表示为实数族。设 $D,E\in M$，$E$ 是 $D\subseteq\mathcal R$ 上的严格线序，且每个非空的 $X\in\mathcal F$ 若包含于 $D$ 就有 $E$ 最小元。下面把[序数子域上的排名论证][ranked]用于实数子域，证明 $M$ 中有从 $(D,E)$ 到某序数的序同构。

在 $N$ 中以有界分离取坏点集

$$
P=\{x\in D:M\text{ 中没有从 }D_{<x}\text{ 到某序数的序同构证书}\}.
$$

证书含目标序数和同构图，核验只用有界量词。若 $x\in P$ 的每个前驱 $y$ 都有证书，在 $M$ 中用有界收集取齐并筛出有效证书。把每张图延长一项，将 $y$ 映到其初段的序型。由序数同构的唯一性，各图在重叠处相合，取并即给出 $D_{<x}$ 的证书，矛盾。故[每个坏点都有坏前驱][collect]。若 $P$ 为空，[同样的拼接][all]给出全域同构。

若 $P$ 非空，外层从 $\triangleleft$ 最小的坏点出发，反复取 $\triangleleft$ 最小的坏前驱，得到 $E$ 下降列 $f$。实数

$$
r=\{\langle n,j\rangle:j\in f(n)\}
$$

属于 $M$。内层从 $r$ 的各截面解出此列，在 $D$ 中分离出它的值域。这是 $\mathcal F$ 中无 $E$ 最小元的非空子集，矛盾。于是全域排名存在。

## 3　低型递归与统一满足

在外层构造三类集合结构 $\mathcal A=(\omega,\mathcal R,\mathcal F,\triangleleft)$。低型公式只量化数和实数，可带给定的第三类参数。对任一内部低型公式码，内层可为其子公式及低型赋值构造集合真值表，用有界分离分别得到数集和实数族，验证两类概括。即使参数列的内部有限长度在外部非标准，列中各项也都在 $M$ 中，在 $N$ 中对长度归纳并逐项配对即可知整列在 $M$ 中。

对第 2 节的 $E$，沿内层取得的序数排名作归纳。到达 $x$ 时，递归式只读取严格过去的历史，由此在 $\mathcal R$ 上分离出当前行。两份部分解在公共初段相合，否则取首个分歧行，过去相同就强制该行相同。为使收集适用于任意内部公式码，把各行所用的历史限制、低型赋值域和真值表连同部分解打包为证书，逐项核验是有界条件。内层收集各前驱的证书，只合并核验通过的历史，从空历史起逐次补行，最后在全域再收集一次即得完整解表。其编码属于 $\mathcal F$。

外层可为整个集合结构 $\mathcal A$ 构造全部内部有限赋值及满足表。上面的低型真值表与它逐子式相合。数归纳由外层对自然数归纳验证，指定良序对 $\mathcal F$ 中每个非空族给出最小元。连同两类概括与递归，这就统一验证了 $S$ 的全部内部公理实例。

## 4　证明树、空根与严格号

令 $C(e,x,y,t)$ 为本原递归检验，断言 $t$ 记录了程序 $e$ 对两端属于域及 $x\prec_e y$ 的肯定计算。搜索步骤须附所跳过各输入的非零计算记录。以本原递归检验核对证明头 $(p,e)$，要求 $p$ 是带齐公理实例及推理语法证书的 $S$ 证明，末句断言关系 $\exists t\,C(e,x,y,t)$ 没有实数编码的下降列。对每份外部固定的可证呈示，按程序的递归方程验证正记录即可推出这种末句。检验器无需判定程序总性。

构造一棵递归树。空根下先写合法头 $(p,e)$，再写起点 $x_0$，此后逐项附 $(x_{i+1},t_i)$，要求 $C(e,x_{i+1},x_i,t_i)$。以 Kleene–Brouwer 序 $H$ 排列，真延长在前，兄弟按自然数码递增。有限串取唯一规范码，无效码按数序排在所有有效码之前。这给出一份固定的本原递归比较程序，空根是最大元。

**内部良序性。** 在 $N$ 中用 $\mathcal A$ 的满足表对证明长度归纳，所有通过检验的头的末句均成立，包括内部非标准证明头。若树有分支，去掉证明头和计算证书就得到一个属于 $\mathcal R$ 的下降列编码，矛盾。若 $H$ 有非空无最小元子集，它不含无效码。从根起反复选与该集相交的第一棵子树，交集仍无最小元，否则该最小元就是当前整块的最小元。各步只查自然数、有限码和给定子集，KP 可收集这条分支，仍矛盾。

**回到环境。** 在 $N$ 中沿 $a$ 递归，每步删去剩余域的 $H$ 最小元，删空后停止。若始终未空，就得到从 $a$ 到 $\omega$ 的单射，与 $a=\omega_1^N$ 矛盾。删除时刻给出集合序数排名。环境与 $N$ 有相同的自然数和有限计算记录，同一张图在环境中仍是这份程序的排名，故 $D_1$ 证明 $H$ 良序。这里无需环境的每个实数都属于 $L$。

**外部序型。** 任取一份实际的 $S$ 可证递归良序，在相应证明头下，每个以 $y$ 结束的结点对每个 $x\prec_e y$ 都能附证书延长一步。按原良序归纳，该结点在 $H$ 中的位置至少为 $y$ 的秩，故头的位置至少为原序型。所有这些头都排在空根之前。以 $\operatorname{rk}_H$ 表示严格初段序型，得到

$$
\begin{aligned}
B\le |S|_{\mathrm{WO}}
&\le\operatorname{rk}_H(\text{空根})<\operatorname{ot}(H)\\
&\le |D_1|_{\mathrm{WO}}\le |\mathsf{KP}+W(\omega_1+1)|_{\mathrm{WO}}.
\end{aligned}
$$

严格号来自同一棵树保留的空根。$\square$

[bt]: https://github.com/SmileLee-lyx/ne-rewritten/blob/b68d48f2bf5fb58353384bc5fde79fbe5369f05f/src/notations/BM-like/BTBM.ts
[kp]: https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/z3-next/kp.md
[inner]: https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/KPLevels/InnerKP.lean
[hc]: https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/KPLevels/Head.lean
[collect]: https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/KPSep/Collect.lean#L56-L74
[all]: https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/KPSep/Dichotomy.lean#L36-L58
[ranked]: https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/KPLevels/RankedL.lean
