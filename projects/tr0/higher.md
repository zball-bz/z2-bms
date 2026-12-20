# 正层级下界的最后一步：构造相对反射模型列

在 [Endpoint.lean](TR0/Lower/Endpoint.lean) 里，森林证明使用一个明确的条件 `Supplied n`。本章证明

$$
\forall d\in\mathbb N,\quad \mathsf{Supplied}(d+2).
$$

第一层已经由独立的[可行性表方法](chain.md)处理。这里的高层论证不把完整的超限 $\beta_n$-模型反射或其保守性作为前提。作为背景，Suzuki 的[论文第 9 页，定理 3.11](https://arxiv.org/pdf/2610.36982#page=9)区分低层等价与更高层的保守性。我们的目标更窄：只需在一个合适的实数域上构造对**指定测试**正确的模型列，并验证所有实际调用都落在该域中。这不是对该文完整保守性定理的形式化。

## 1. 固定一个在有限次缩小时保留参数的域

记 $n=d+2$，$H=d+32$，$M\models\Pi^1_n$-TR₀，$X$ 是 $M$ 的任意实数。用[正规名称与两层饱和](catalogue.md)的记号。$\mathcal K$ 为目录值域，$F$ 为深度 $n$ 的中间域，$B$ 为 $F$ 中含 $X$ 的深度 $H$ 饱和子域。把满足下述条件的 $Y$ 收进 $\mathcal C$：

$$
Y\in\mathcal K\quad\land\quad
\exists z\in\mathcal K\ \forall F,B\
   (X,z\in F\ \Longrightarrow\ Y\in B).
$$

量词只对 `Band` 与上述饱和子域取值。这个 $z$ 是支撑，定义见 `Captured`。可取 $B=F$，因此 $Y$ 也在每个含支撑的合格中间域中。

**$\mathcal C$ 对 $\mathcal K$ 满足深度 $n$ 的饱和性。** 设两个输入都属于 $\mathcal C$，请求在 $\mathcal K$ 中成功。取配对输入的一个支撑和最早成功名称 $s$。对于含此支撑的中间域 $F$，首解判据不变。两输入也在 $B$ 中。把“存在首解”从 $F$ 反射到 $B$，再把指定名称通过判据的断言转回 $F$。首解唯一，所以 $B$ 得到的必是 $s$。首解码和它的值都属于 $\mathcal C$，得证。见 [Saturation.lean](TR0/Higher/Saturation.lean)。于是 $\mathcal C$ 本身也满足 `Rich`。

重要的是，$\mathcal C$ 作为外部指定的域不必有一个内部枚举。后面不会直接对“某前段属于 $\mathcal C$”作内部归纳。

## 2. 一个真正属于第 n 层的跳跃算子

[Jump.lean](TR0/Higher/Jump.lean) 把数码 $t$ 解析为 $(i,j,b,k)$。其中 $i,j$ 选择两项输入，$b$ 指定一个请求，$k$ 是关心的输出位。输入来自三种位置：

- 固定实数 $X$ 与额外实数 $P$ 的配对；
- 已有历史 $V$ 与自身的配对；
- 对 $V$ 的指定行、指定列逐位取补。

正查询 $J(P,V,t)$ 说上述请求有一份通过 `Catalogue.select` 核验的名称，且其值的第 $k$ 位为真。若数码不合法，正查询为假。[上游的选择证书](https://github.com/hzyhhzy/proof-theoretic-ordinal-results/blob/dc3aa06557e77eb90bf8f961693a00182fc169a3/bms-bounds/Ramified/Selection.lean)记录为什么更早的候选都不会成功。由 `jump_exist`，整个正查询在 $M$ 中可由 $\Sigma^1_{d+2}$ 前束表达，故能把**否定**用作原生 TR 算子。

对内部良序 $(D,R)$，得到一张表 $F$。本节以下用 $F$ 表示递归表，改用 $C$ 表示中间域。写 $Y_i$ 为 $F$ 在 $i$ 以前的严格前段，则

$$
F(i,t)\quad\longleftrightarrow\quad \neg J(P,Y_i,t).
$$

此时只知 $F$ 是 $M$ 中的实数，不能预设 $F\in\mathcal K$，甚至不能预设每个 $Y_i\in\mathcal K$。

[JumpRead.lean](TR0/Higher/JumpRead.lean) 另定义相对查询 $J_A$：不再量化外部选择证书，直接要求某个 $A$ 内的名称通过域内首解判据。若参数在 $\mathcal K$ 中，$J_{\mathcal K}$ 与 $J$ 等价；若在中间域 $C$ 中，$J_C$ 与 $J$ 等价。区分这两种查询很关键：一个用来满足 TR 的语法限制，另一个用来在缩小后的域中读出同样的答案。

## 3. 要保留的是唯一的严格前段

称 $Y$ 通过 $i$ 的核验，若它只含 $i$ 以前各行的配对位，且在每个 $jRi$、$j\in D$ 处满足相对查询的递归方程。约束域外位是为了使**实数本身**唯一，而不只是有效列相同。

[History.lean](TR0/Higher/History.lean) 证明对同一域 $A$，两个由 $M$ 表示、通过核验的候选相等。若不相等，用算术理解取得差异列的集合，在 $D$ 中选最早差异，方程两边读取相同的严格前段，矛盾。这里用的内部归纳不需要 $A$ 有实数码。

各项测试所需的一个足够上界如下。表中是零基索引 $k$，使用深度 $k+1$ 的测试；$H$ 是饱和深度，不是额外的 TR 公理层数。

| 判据 | 索引 | 模块 |
| --- | ---: | --- |
| 指定见证满足请求 | $d+1$ | [TaskIndex](TR0/Higher/TaskIndex.lean) |
| 指定名称是首解、存在首解 | $d+10,\ d+12$ | [ChoiceIndex](TR0/Higher/ChoiceIndex.lean) |
| 相对跳跃给定位 | $d+16$ | [JumpIndex](TR0/Higher/JumpIndex.lean) |
| 指定历史有效、存在有效历史 | $d+29,\ d+31$ | [HistIndex](TR0/Higher/HistIndex.lean) |

最后一行解释了 $H=d+32$ 的选择。不是说这一层数最优。

令 $z$ 支撑 $D,R,P$ 的打包实数。若一个候选 $Y$ 确实在 $\mathcal K$ 读法下通过核验，则 $z\oplus Y$ 使它在缩小时保留。理由是：中间域 $C$ 含 $Y$，且在其已有的参数上，核验与 $\mathcal K$ 一致。由存在性反射，$B$ 中有某个通过核验的 $Y'$。指定候选的正确性也能传回 $C$，故唯一性给出 $Y'=Y$。见 [Transfer.lean](TR0/Higher/Transfer.lean)。这是一个关于支撑的条件命题；它本身并不假设或证明 $Y$ 已经在目录中。

## 4. 极限阶段：先证明属于目录，再证明可保留

[Domain.lean](TR0/Higher/Domain.lean) 证明

$$
\{i:Y_i\in\mathcal K\}
$$

是 $M$ 中的集合。因为对已给定的表，$Y_i$ 可算术地读取，而“有一个有效名称的值恰好是它”只需 $\Sigma^1_2$。这正是可以使用内部良序归纳的断言。

假设对所有 $jRi$ 已知 $Y_j\in\mathcal K$。由更早前段的正确性和原递归方程，每个 $Y_j$ 都通过核验。用[同时覆盖](TR0/Higher/Cover.lean)把这些前段和固定支撑 $z$ 放进同一中间域 $C$；只需要它们逐个属于目录以及有统一的外层表，不要求整张表属于目录。取 $V\in\mathcal K$，令 $B$ 为 $V$ 的列域。上一节证明的保留性使**所有这些 $Y_j$ 同时属于 $B$**。见 [Window.lean](TR0/Higher/Window.lean)。

现在对每个数 $u$ 检查

$$
\exists j,t,\ell\ \big[
u=\langle j,t\rangle\land j\in D\land jRi\land
\mathrm{Valid}_B(V_\ell,j)\land\neg J_B(P,V_\ell,t)
\big].
$$

这已经是一个关于 $V,D,R,P$ 的算术检验：固定测试在 $V$ 的列域中可用列号代替集合量词，见 [Accumulate.lean](TR0/Higher/Accumulate.lean)。每个 $j$ 至少有一个合格的列号；反之，任意合格列都由唯一性等于 $Y_j$。故检验得到的集合恰是 $Y_i$。由于这些参数都在 $\mathcal K$ 中，该集合在 $\mathcal K$ 中，归纳闭合。

[Closure.lean](TR0/Higher/Closure.lean) 最后才取 $z\oplus Y_i$ 作为目录内的支撑，得到 $Y_i\in\mathcal C$。这个顺序避免了两个循环：没有先用自己的并来证明并存在，也没有假设“可保留”本身有低复杂度的定义。

## 5. 为什么在每个阶段插入一个自然数序

一次跳跃只能处理当时已有的两项输入。要使一整个模型码对任意两列的请求封闭，把原良序的每个 $i$ 换成所有 $(i,m)$，先按原序、再按自然数序比较。[ProductOrder.lean](TR0/Higher/ProductOrder.lean) 先在投影中取最小 $i$，再在该纤维中取最小 $m$，因此这个序仍是内部良序。它的域码和比较码都可以保留。

在新序上作前述递归，额外参数打包原域、原关系及所需的共同参数。第 $i$ 个模型码的列枚举该块中所有子阶段的全部**正**回答。第零子阶段用投影请求取得 $X$、打包参数以及该块以前的完整历史。任给两列，取晚于它们的一个子阶段，它便能读到这两列并兑现任何成功请求。每列都能从同一块的更晚前段算术恢复，因而属于 $\mathcal C$。于是模型码的列域不但相对于 $\mathcal K$ 饱和，而且相对于 $\mathcal C$ 饱和。见 [Recursion.lean](TR0/Higher/Recursion.lean)、[Stage.lean](TR0/Higher/Stage.lean)。

从第零子阶段取得的历史已经包含每个更早的完整块。因此在当前模型码中，能用同一个算术解码程序取得早期模型码的整列枚举，而不只是分别得到各列。[Decode.lean](TR0/Higher/Decode.lean) 核对了先截段再解码与先解码再截段的等式。

## 6. 接回真实森林

[Chain.lean](TR0/Higher/Chain.lean) 给出：对 $\mathcal C$ 中的域、序和参数，只要该序在 $M$ 中良序，就存在一个由 $M$ 编码、满足 `LowerBound.Chain` 的相对反射链。为什么这足够？在[森林主引理](main.md)中，源栈锚是一个可用模型的列，因而在 $\mathcal C$ 中。复制任务图、它的历史域和 KB 比较关系均由该参数算术地得到。[Graphs.lean](TR0/Higher/Graphs.lean)、[OrderCodes.lean](TR0/Higher/OrderCodes.lean) 在任意丰富域中给出这些码；[Bridge.lean](TR0/Higher/Bridge.lean) 由此逐项满足 `Supply` 的要求。

所以没有再假定一个全域反射原理。将 `higher_supplied` 与第一层的 `first_supplied` 合并，就能对每个正层级使用同一个 `lower_of_supply`。最终的序型等式在 [Equality.lean](TR0/Equality.lean)，两向证明各有独立入口。
