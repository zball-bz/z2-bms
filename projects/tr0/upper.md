# 五列上界：让反模型满足每个递归实例

设 $n=k+1$，$h=k+3$。用 $L_h$ 表示[五列矩阵](geometry.md)，$b=\rho(L_h)$。本章证明

$$
\forall p\in\operatorname{Pres}(\Pi^1_n\text{-}\mathsf{TR}_0)\quad
\operatorname{ot}(p)<b,
\qquad
|\Pi^1_n\text{-}\mathsf{TR}_0|_{\rm WO}\le b.
$$

两处不等号不同。第一条排除达到 $b$ 的单个推导，第二条允许可证序型从下方逼近 $b$。它们本身都不给出逼近序列。

本证明采用 JFIEROWJFIOQWEIOJFIO 提出的三支反模型方法。下文按本仓库的形式化组织：直接处理带参数的原生公式，使用虚拟顶点，分别证明有限证据、固定寄存器和极限模型的引理。基础的复制和泛性构造来自 [Small Stegert 项目](https://github.com/zball-bz/small-stegert-bms)。依赖中的 BM4 良序仅用于元理论，不作为对象理论公理。

## 1. 先固定同一套读数规则

对任意 $r:\mathbb N\to\mathrm{Ord}$，在非空站点 $s$ 把挑战名读作 $P_s(t)\iff \rho(s)\le r(t)$。有限名字的另三种构造由 [Rules.lean](TR0/Upper/Rules.lean) 给出：

- `comp`：把门的双重否定当作成员证据。这样，即使原门是原子，最外层也必须经过严格降秩的访问。
- `gap`：在单个键处封住一个候选搜索。一个数对应严格前段测试。
- `pairGap`：在同一搜索中用数对 $(j,t)$ 测试第 $j$ 阶段第 $t$ 位是否能取假。

[Interpret.lean](TR0/Upper/Interpret.lean) 证明这些满足局部性和搬运条件的规则有唯一解释。局部性指只需更小站点的成员关系，不是依赖语法子名变短。[Comprehension.lean](TR0/Upper/Comprehension.lean) 先证明可以登记任意一次名字构造，再把 `comp`、新键分配和[极限真值引理](truth.md)合用，证明深度不超过 $n$ 的门理解。于是得到同层理解理论的模型；仍须验证递归。

## 2. 三种测试和同一个候选域

固定门 $g$、数参数、实参数、域 $D$ 和关系 $R$。以后写 $a<_R j$ 时还要求 $a\in D$。将历史 $H$ 在 $j$ 之前的部分直接代入 $g$，记所得第 $t$ 位为 $B(H,j,t)$。用 $S_i(H)$ 表示方程

$$
H(j,t)\ \longleftrightarrow\ B(H,j,t)
$$

对每个 $j<_R i$ 和每个 $t$ 成立。$i=\top$ 时要求所有 $j\in D$。顶点在 Lean 中是 `Option.none`，不是模型的数。三个测试是 $S_\top(H)$、$S_i(H)$ 和 $S_j(H)\land\neg B(H,j,t)$。由[历史代入](TR0/Theory/Inline.lean)及[读出定理](TR0/Theory/Tests.lean)，它们的投射深度都等于 $g$ 的深度。

给这三者分配同一宽度 $w=1+w_{\rm full}+w_{\rm part}+w_{\rm negBit}$。在键 $u$ 的候选域 $\mathcal D_u$ 中，$H$ 必须有一个固定的名字地址和一整张宽度为 $w$ 的键表：表严格下降，各键晚于全部参数名和 $H$ 的支撑，并在第 $n$ 行指向 $u$。每种测试只读取所需的前缀。域由存在合格表示来定义，不要求一个实数的每个代表都合格。

若 $u$ 在第 $n$ 行可见，`missing_read_generic` 给出

$$
\operatorname{Missing}(u,i)\iff \neg\exists H\in\mathcal D_u\ S_i(H).
$$

一向用否定证据排斥已有反例，另一向用固定宽度的任务登记一个反例及其完整键表，或者登记封闭证据。这里「可见」指到工作锚有对应的祖先边。失去这条边时，不能把左式当成右式。见 [GapTruth.lean](TR0/Upper/GapTruth.lean) 和 [ReadMissing.lean](TR0/Upper/ReadMissing.lean)。

## 3. 两个备用块给出的三种结果

设工作锚为 $w_0$，活动列为 $a$，最后两组备用列记作 $(x_0,z_0,v_0)$、$(x_1,z_1,v_1)$。沿锚的第 $n+1$ 行作复制并访问 $v_1$，在副本中取 $u,d,x,z$ 分别对应 $w_0,z_0,x_1,z_1$。此时 $u$ 在第 1 行通向临时活动列，在第 $n+1$ 行通向 $d,z$，且 $d<x$，$x,z$ 和活动列按第 0 行连成链。访问 $d$ 后可把两组以前的全部备用块恢复成新框架。

考察所有到 $z$ 的访问。其后若要恢复到 $d$，可沿 $u$ 在第 $n+1$ 行复制：最后一个副本用来恢复，倒数第二个搬运缺解证据，更早的有限多个副本提供任意指定宽度的键表。[Window.lean](TR0/Upper/Window.lean) 同时给出原位保留和副本搬运，不能用一次全局重命名代替二者。

[Alternatives.lean](TR0/Upper/Alternatives.lean) 对访问作如下分支：

1. 有合格的完整史证据。保留它并恢复框架，得到 `Direct`。
2. 否则，若某次访问给出一个缺解位置 $i$（包括 $\top$）及「没有更早缺解」的证据，保留原来的 $u,x$，把缺解证据搬到新键 $U$，并使下一节定义的拼接名在 $U$ 合格。得到 `Split`，其中 $u,U$ 均在第 $n$ 行可见。
3. 若两类访问都不存在，$z$ 本身既见证 $u$ 处没有完整史证据，又禁止出现第二类访问。沿第 1 行返回 $d$，只保留 $u,x,z$ 的第 0 行可见性，得到 `Raw`。

[RegisterOutcome.lean](TR0/Upper/RegisterOutcome.lean) 把这一步变成一项消耗两个备用块、占据 $3+w$ 个新寄存器的任务。先固定地址和结果种类，再在极限中使用它们。分支判断在元理论中进行，不声称它是可计算判定。

## 4. 排除 Split：用反位拼接，避免选择一整族历史

在旧域 $\mathcal D_u$ 上，[PairRead.lean](TR0/Upper/PairRead.lean) 将拼接名 $J$ 读作

$$
J(j,t)\iff\neg\exists H\in\mathcal D_u\,
  [S_j(H)\land\neg B(H,j,t)].
$$

对 $j<_R i$，第 0 行的 `Early` 排除了 $j$ 处的缺解；由于 $u$ 在高行可见，确有某个 $H\in\mathcal D_u$ 满足 $S_j(H)$。只在证明这个 $j$ 对应的方程时固定一个这样的 $H$。

两个满足 $S_j$ 的历史在 $j$ 以前一致：把不同列的下标收进一个算术定义的集合。若它在 $D$ 中有早于 $j$ 的成员，由模型内部的最小元原理取最早差异。此位置以前的历史相同，故算子读数相同，与差异矛盾。由此对于任意 $a<_R j$，用 $H$ 本身限制到 $a$ 以前，拼接定义给出 $J(a,t)\leftrightarrow H(a,t)$。于是 $B(J,j,t)\leftrightarrow B(H,j,t)$。同样用唯一性，拼接定义在 $j$ 给出 $J(j,t)\leftrightarrow B(H,j,t)$。因此 $S_i(J)$。

这就是 [Exclusion.lean](TR0/Theory/Exclusion.lean) 的 `exclusion_sol`。由于构造已给出 $J\in\mathcal D_U$，它直接与新键 $U$ 处的缺解冲突。**无需 $\mathcal D_u\subseteq\mathcal D_U$，也无需选择一条历史序列。** 见 [SplitLimit.lean](TR0/Upper/SplitLimit.lean)。

## 5. 排除 Raw：不把低行的缺解位当作真值

这里不知 $u$ 在第 $n$ 行可见。[NoRaw.lean](TR0/Upper/NoRaw.lean) 只利用已登记的 `gap` 名形成集合

$$
X=\{j:\operatorname{Missing}(u,j)\}.
$$

这一定义读的是证据位，不是「没有解」。若 $X\cap D$ 非空，用内部良序取最小成员 $i$；否则令 $i=\top$，此时完整缺解位由 `Raw` 自带。两种情况都给出缺解位和「更早位置没有缺解位」。[EarlyTruth.lean](TR0/Upper/EarlyTruth.lean) 在第 0 行恰能把后者变成 `Early`。于是出现被 `Ban` 禁止的情形，矛盾。

## 6. 从剩余分支到对象理论和序型

[Exact.lean](TR0/Upper/Exact.lean) 把上述任务合并在同一个极限中。每个数和实数、每张有限参数表都有地址。故对任意内部良序和深度允许的门，只剩第一支。由 `direct_generic` 得到 $S_\top(H)$。删除域外和非配对位置的杂项，再为每个 $j$ 用算术理解取出真正的前段集合，即得原生递归模式的 `Solution`。[Complete.lean](TR0/Upper/Complete.lean) 通过保层公式编译把它应用于每个对象语言实例。

最后假设一个可证良序表示的序型至少是 $b$，取 $r(t)$ 为它在 $t$ 处的标准前段序型。在同一极限中，挑战名非空但没有该比较关系的最小元，而模型满足全部 TR 公理，矛盾于 Hilbert 可靠性。故每一个表示的序型严格小于 $b$，上确界不超过 $b$。这里用到两次不同的良序性：外部 BM4 秩保证读数定义终止；模型中的 `InternalWO` 只对模型里存在的集合取最小元。没有把后者提升为外部良基性。
