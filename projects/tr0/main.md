# 开放森林主引理及第一层五列等式

[Endpoint.lean](TR0/Lower/Endpoint.lean) 中的 `TR0.pi11_tr0_eq_cut` 没有反射或停止性前提：

$$
\left|\Pi^1_1\text{-}\mathsf{TR}_0\right|_{\rm WO}
=\rho\big((000)(111)(211)(310)(200)\big).
$$

右侧是五列矩阵的**严格前段**，不是所有三行矩阵的极限。结合[几何夹逼](geometry.md)和[上界](upper.md)，得到

$$
|\Pi^1_1\text{-}\mathsf{CA}_0|_{\rm WO}
<|\Pi^1_1\text{-}\mathsf{TR}_0|_{\rm WO}
<\mathrm{SSO}
<|\Pi^1_2\text{-}\mathsf{CA}_0|_{\rm WO}.
$$

本章把 JFIEROWJFIOQWEIOJFIO 的五列构想与 Sigmoid 的[开放森林法](https://github.com/hzyhhzy/proof-theoretic-ordinal-results/blob/dc3aa06557e77eb90bf8f961693a00182fc169a3/bms-bounds/FORESTS.zh-CN.md)结合。形式化采用[带重复分支的历史树](history.md)，仅需一次主历史的 KB 归纳。末尾辅助森林直接用自身的归纳原理处理。先叙述一般正层级的相对定理，末节说明如何兑现各层的假设。

## 1. 要证的封闭性

固定测试深度 $n\ge 1$。栈有一个哑元，另有 $d$ 个位置，末项为锚。称一个森林绝对良基，是指在任意保锚弱化后，它都属于模型内每个对开放步归纳封闭的集合。记为 `Absolute`。若 $A$ 是列域足够丰富、含有栈锚的模型码，只检查 $A$ 的列得到等价谓词 $W_A$。

把 $A$ 加在栈 $p$ 末尾。许可 $P_A(p,B)$ 的含义是：对加长栈的每一种保锚弱化，在 $A$ 以前的栈上用任意合格头 $f$ 将 $B$ 加根，得到的森林都满足 $W_A$。许可通过上游算术对角化固定；改变环境时不能任意换掉外调规则。

用 $y_f$ 表示深度 $d$ 的根。它下面的 $x,z$ 在全部 $n+1$ 个指针行指向这个根，$w$ 只在最低指针行指向它。这里的指针行从物理行 1 开始。$B_r$ 是 $r$ 组并列的 $x(z(w))$。外部命题 `Safe r` 表示每个可用环境 $A$ 和每个以它结尾的栈都许可 $B_r$。

[主引理](TR0/Lower/Main.lean)是：若 `Safe r`，则对任意有合格环境的 $p,f$ 和在 $p$ 上合法、绝对良基的 $G$，

$$
y_f\big(B_r\,x(z(G))\big)
$$

也绝对良基。图中 $G$ 仍指向旧栈，放到 $z$ 下面时跨过三个新位置。主引理使用 [Supply](TR0/Lower/Supply.lean)：给定任何这样的森林，可以对它的任务历史取得一列带指定参数、可供下降的模型码。

## 2. 被搬运的任务

任务记为三元组（栈长、栈码、森林码），它的后继允许先弱化再作一步。任务串允许删去末任务，或把它换成同一个后继的任意有限多个副本。上一章证明了从单任务的绝对良基性可得到这个任务串图的内部归纳，进而得到所需的历史良序。

[Support.lean](TR0/Lower/Support.lean) 记录任务在更长栈上的实现。原锚可以映到中间位置 $i$。此时先取到 $i$ 为止的**整个**前段，不能删掉弱化中新插入的标签。重编码前段后，原任务先在此弱化，再放进物理深度 $m$。若当前节点深度为 $l\ge i$，指针表项为 $t$，放置变换是

$$
l\mapsto m+(l-i),\qquad
t\mapsto\begin{cases}t&t\le i,\\m+(t-i)&t>i.\end{cases}
$$

深度与指针不能共用同一个分段点。特别地，深度 $i$ 的首节点要移动，而指向位置 $i$ 的指针要固定。原栈弱化和这个变换的交换律见 [Restrict.lean](TR0/Lower/Restrict.lean)。对原动作的反演见 [Invert.lean](TR0/Lower/Invert.lean)；对外调，必须同时还原参数切片、头的合格性和调用许可，见 [Project.lean](TR0/Lower/Project.lean)。

把一串任务 $s$ 的实际实现写成 $T=z(G_1)\cdots z(G_l)$。任务和物理森林分别编码，`Layout` 要求等长、逐项有支撑。实际量化的是数码，所以允许内部非标准长度。

## 3. 归纳命题不记录左侧组的秩

在状态为 $s$ 的历史点 $c$，用 $A=A_c$ 表示其严格前段的并。要证：

> 在以 $A$ 结尾的任意栈上，对 $s$ 的每种实现 $T$，只要 $B$ 合法且已经许可，就有 $P_A(p,B\,x(T))$。

这是 [BaseCase](TR0/Lower/Tail.lean)。**左前缀 $B$ 是任意的**。因此，一旦某个组保持许可，就能把输出当成下一次输入；并列重复不需要额外一重多重集排序。[Append.lean](TR0/Lower/Append.lean) 用内部数归纳完成这种迭代。

历史归纳必须针对模型内的集合。[TailAr.lean](TR0/Lower/TailAr.lean) 证明“在本点每个可读状态上满足 `BaseCase`”有这样的集合，使用统一编码的环境列而不是为每个点外选一个环境。

对每个任务后继 $s'$ 和当前环境中任意指定的列 $Y$，有一个较早的点，状态为 $s'$，其环境 $C$ 属于 $A$ 且包含 $Y$。归纳假设给出 $C$ 上的 `BaseCase`。对 $A$ 上的每个待验弱化，取 $Y$ 为弱化后的实际栈锚，再选这个 $C$。由 [permit_down](TR0/Lower/World.lean) 将原许可转入 $C$，用归纳假设，最后把加根后的 $W_C$ 转回 $W_A$。这就把后继的结论提升回原环境，[Return.lean](TR0/Lower/Return.lean) 并不要求存在一个对所有弱化统一有效的 $C$。

## 4. 虚拟末位与辅助尾

若某点的 `BaseCase` 已成立，还可以在 $x$ 下、$T$ 后接一个绝对良基的尾 $H$。它原来位于 $(p,A)$；实现时跨过 $x$，指向 $A$ 的引用改为指向 $y$。因此应用第 2 节的公式，取 $i=d+1,m=d+2$。

对 $H$ 检验“在每个合格实现后加上自己都保持前缀许可”。[Tail.lean](TR0/Lower/Tail.lean) 证明这是一个归纳封闭的族，[TailAr.lean](TR0/Lower/TailAr.lean) 证明它有内部实数码。空尾就是 `BaseCase`。非空时，体内步和低位外调投影到 $H$ 的一步；若在 $x$ 处平行复制，则先删去 $H$ 的末叶，再重复应用同一保持许可的结论。真实根 $y$ 处的嵌套迭代由上游的许可归纳引入处理：在根下的语义中，对 $y$ 的引用是一处对末位的外调。每次用已获许可的整个体作新模板，仍是从**原来的尾**作一步。这里没有假设把后继的后继也当成一步。

## 5. 空尾时的三个分支

[Descent.lean](TR0/Lower/Descent.lean) 在历史良序上合并以下情形。

1. **末个 $G$ 非空。** 物理实现没有指向新插入的 $y,x,z$ 的指针。若一步在 $G$ 内部或调用旧栈，投影得到原任务的真后继；若在 $z$ 处平行重复，投影删除，再重复同一个后继。精确的平行规则要求父子深度差一，排除了跳到更外面的 $x$ 复制。见 [Active.lean](TR0/Lower/Active.lean)、[Busy.lean](TR0/Lower/Busy.lean)。
2. **只剩空 $x$。** 末叶最高指针指向 $y$。没有外调，也不能越过最高指针选低行。零次嵌套只剩 $B$。对多一层，在 $A$ 中取一个包含当前实际栈锚的中间模型 $C$。把 $C$ 添为新末位。新头的普通行全部指向 $C$，顶行空；由两模型的测试一致性可用这个头。在扩栈上用少一层的结论，得到内树的绝对良基性。用 [stitch](TR0/Lower/Stitch.lean) 将内树接回 $C$ 上已许可的 $B$。见 [EmptyX.lean](TR0/Lower/EmptyX.lean)。
3. **末个 $z$ 为空。** 删除对应的末任务得到更小的串。零次嵌套由此得证。多一层时取承载较短任务串、含当前栈锚的较早环境 $C$，仍在原环境 $A$ 中对添入 $C$ 的栈用少一层的结论。把得到的内树作为第 4 节中 $C$ 上的辅助尾。它的虚拟末位正好对应实际的 $y$，所以填回后就是所需的下一层。见 [EmptyZ.lean](TR0/Lower/EmptyZ.lean)。

后两种情形的归纳式同时量化全部宿主栈、头和可用前缀，见 [Trial.lean](TR0/Lower/Trial.lean)。因此应用少一层结论时允许扩栈、重新选取中间模型。与真实复制的精确数值等式来自 [Recurrence.lean](TR0/Lower/Recurrence.lean)，不是由图形相似推断。特别地，嵌套后体的合法性有一个条件：原体非空，或新头是根的直接孩子；$x$ 情形用后者，$z$ 情形用前者。

## 6. 从主引理回到范数

将任务串初始化为仅含 $G$ 的单字。在空历史点应用已经证明的 `BaseCase`，取前缀 $B_r$，由测试一致性把原头转到这个环境，得到主引理。

`Safe 0` 由单根反射给出。要从 `Safe r` 走到 `Safe (r+1)`，新加的末叶 $w$ 只在最低指针行指向 $y$，所以内头完全继承原头。删去该叶后，零次结果是 $y_f(B_r x(z(\varnothing)))$；多一次结果是 $y_f(B_r x(z(\text{上次结果})))$。固定宿主和环境后，用主引理及模型里的数归纳覆盖所有内部次数。[Safe.lean](TR0/Lower/Safe.lean) 验证此步。

对 `Safe r` 自身只在 Lean 元理论中对标准自然数 $r$ 归纳。每个外部固定的 $m$ 取 $r=m+1$，由 [Stem.lean](TR0/Lower/Stem.lean) 和 `root_closed` 得到首步森林的内部归纳。这里使用的纯数字条件全部由 [Kit.lean](TR0/Lower/Kit.lean) 等处在标准模型中证明。经[拉回、加算术条件和转为 Hilbert 推导](bounds.md)，每个首步都得到一个严格更大的可证序型，故五列秩不超过 TR 范数。

[lower_of_supply](TR0/Lower/Endpoint.lean) 对所有正层级完成了这一归约。第一层由 [first_supply](TR0/Lower/Supply.lean) 和 [first_tower](TR0/Lower/Tower.lean) 兑现，故合并上界得到本章开头的等式。从第二层开始，使用[高层相对反射证明](higher.md)的 `higher_supplied`。因此所有 $n\ge1$ 的下界也都成立，见 [Equality.lean](TR0/Equality.lean)。这里没有把外部的逐个首步证明合成一条 TR 内部的全称证明；这正是它与[截点独立性](threshold.md)相容的原因。
