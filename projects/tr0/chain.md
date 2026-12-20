# 下界：在任意内部良序上编码第一层反射链

[Chain.lean](TR0/Lower/Chain.lean) 和 [Limit.lean](TR0/Lower/Limit.lean) 给出了一个可以独立使用的定理。设 $M$ 是本仓库的 $\Pi^1_n$-TR₀ 模型，$n\ge 1$。$D,R$ 是 $M$ 中的集合，满足 `InternalWO`。给定两个集合 $X,P$，有**一个** $M$ 中的集合 $U$，其列 $U_i$（$i\in D$）满足：

1. $U_i$ 编码的列域包含 $X,P$、前驱集 $B_i=\{j\in D:jRi\}$，并包含整个早期解码表 $U\restriction B_i$ 的码。
2. 该列域对环境 `Present` 满足 `Saturates X 1`，因而合格且对指定的第一层反射测试正确。
3. 若 $B_i$ 非空，严格前段各列域的并也有一个码 $A_i$ 属于 $U_i$ 的列域。其列恰为某个 $U_j$（$jRi$，$j\in D$）的列，且 $A_i$ 对同一批测试正确。

这里「属于」指按配对取一列，而非数码的集合隶属。`Present` 是 $M$ 内由实数对象表示的谓词，不是外部幂集。测试沿用 [Sigmoid 的 Ramified 定义](https://github.com/hzyhhzy/proof-theoretic-ordinal-results/tree/dc3aa06557e77eb90bf8f961693a00182fc169a3/bms-bounds/Ramified)。本定理不把这些特定测试的正确性直接等同于所有语法版本的 $\beta_n$-模型反射；对 $n>1$，这里的结论仍是**第一层**。

## 一次递归，两个结果表

固定一次第一层搜索程序 $a$。把 $P,D,R$ 打包为额外参数 $Q$，不改变定义测试的 $X$。在阶段 $i$，让 $Y$ 是递归结果 $H$ 在 $B_i$ 上的限制。对数位 $c$ 使用算子

$$
\neg\exists t,b\ [c=\langle t,b\rangle\ \land\
\operatorname{Feasible}(X,Q\oplus Y,a,t,b)].
$$

`Feasible` 说存在一次实现和一条给定长度、终码的可行路径，是 $\Sigma^1_1$ 的。[Lookup.lean](TR0/Lower/Lookup.lean) 将否定式放入原生 $\Pi^1_1$ 前束，因此只用一次 TR 实例就得到整个 $H$。用算术理解把所有列同时取补，得查找表 $K$。在 $i\in D$ 处，$K_i$ 在所有配对位置给出对应搜索的可行性。

[Decode.lean](TR0/Lower/Decode.lean) 不逐段任取一个模型，而是在可行表上每步取最小可延续数字。从这条轨迹的指定位置读出 `recover`。上游搜索的稳定性和饱和性证明保证它给出要求的列域，且含有 $Q\oplus Y$。[Sequence.lean](TR0/Lower/Sequence.lean) 证明「指定一位被读出」可以用 $\Sigma^1_1$ 公式表达。对配对码作一次理解得到同一个 $U$：
$U_i=\operatorname{recover}(K_i)$。这一点排除了只有外部逐阶段存在、却不能在 $M$ 内打包的情况。

## 为什么拥有早期查找表不等于拥有早期模型

[Access.lean](TR0/Lower/Access.lean) 从 $U_i$ 拥有的 $Y$ 得到一个表 $V$，其在 $B_i$ 上逐列等于 $K$。然而解码初看需要量化路径，不能假定 $U_i$ 对外部 $\Sigma^1_1$ 理解封闭。

[Trace.lean](TR0/Lower/Trace.lean) 引入算术证书：一张图 $W$ 在每个时刻都有唯一值，从零开始，每个后继值恰好附加最小可延续数字。任意两条合法路径在重叠部分相同，故从任何这样的内部轨迹作算术读数，都得到同一个 `recover`。即使时间参数在外部看来是非标准数，论证也只使用模型内归纳。

[AllTraces.lean](TR0/Lower/AllTraces.lean) 先在外层 $M$ 中用一次理解收集全部列的可达关系。于是「有一张表，同时为 $B_i$ 中各列提供轨迹」具有一个实数见证；检验证书只需数量词。用饱和性给出的 `Rich.choose`，把这个**单一见证**反射进 $U_i$。最后在该列域内做算术解码，只保留 $B_i$ 中的列。[History.lean](TR0/Lower/History.lean) 得到的正是 $U\restriction B_i$。不需要把一个选择公理添加到对象理论。

## 严格前段的并

[Union.lean](TR0/Lower/Union.lean) 用列号对 $(j,t)$ 枚举 $U_j$ 的第 $t$ 列。非法列号回退到 $X$；若前段非空，$X$ 已经出现，不会增加列域。整个运算只使用早期表、前驱集和 $X$，故结果码属于 $U_i$。

早期模型码可由早期表投影得到，每个模型又对取列封闭，故各列域依次包含。一个饱和请求只使用两个实数参数，取两者所在阶段中较晚的一项即可得到见证，仍属于并。由此得到非空前段并的合格性、测试正确性，以及并与阶段之间在共同参数上的测试一致性。空前段不作上述断言。

## 与五列下界的距离

[Action.lean](TR0/Lower/Action.lean) 给出严格森林步的算术程序，[Pullback.lean](TR0/Lower/Pullback.lean) 证明以下归约：对每个**外部固定**的首步编号 $m$，只要在相应 TR 模型中证明所有对该程序归纳封闭的集合都包含该首步的森林码，就可得到 `Lower k`。归约允许先合取一个已证明在标准模型中为真的纯算术条件；它不能假设任意集合上的良基性。

证明取含根码却没有末端的矩阵集合 $Q$，用算术理解构造「没有来自 $Q$ 的原像」的森林码集合。矩阵步的模拟使该集合对森林步归纳封闭，却不含根码，矛盾。由此回到[停止性与 Hilbert 推导](bounds.md)。

[任务历史](history.md)和[开放森林主引理](main.md)使用这项结果完成了第一层下界。[更高层的相对模型构造](higher.md)利用同一个森林接口，但不把第一层的逐位搜索直接推广。
