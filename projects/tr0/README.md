# TR₀：投射超限递归

[TR0.lean](TR0.lean) 是子项目入口。在总仓库根目录按[构建说明](../../README.md)完成初始化后运行 `lake build TR0`。

## 等式与索引

JFIEROWJFIOQWEIOJFIO 提出的五列截点在所有正层级成立。设 $n\ge 1$，$h=n+2$，$k=n-1$。则

$$
\left|\Pi^1_n\text{-}\mathsf{TR}_0\right|_{\mathrm{WO}}
=\rho(L_h),\qquad L_h=(0^h)(1^h)(2\,1^{h-1})(31)(2).
$$

在 Lean 中，相应的两个接口是 [TR0.pto_eq_cut 与 TR0.pi1_tr0_eq_bms](TR0/Equality.lean)。前者对所有 `k : Nat` 断言 `TR0.pto (k+1) = Z2BMS.Matrix.rank (TR0.Five.cut k)`；后者对任意正整数 `n` 给出生成矩阵及五列原始数据。取 `k=0` 正是三行矩阵 `(000)(111)(211)(310)(200)`，其秩在第一层理解与 Small Stegert 序数之间。

## 怎样复核

先读[对象理论](theory.md)与[范数](bounds.md)，再看[五列几何](geometry.md)。两侧证明在 `TR0.calibration_iff` 汇合，但三部分的定义不互相借用结论。

| 方向 | 关键问题 | 中文论证 | Lean 终点 |
| --- | --- | --- | --- |
| 矩阵 | 可生成性与首步共尾性 | [四次定向复制](geometry.md) | [Five.exact_sup](TR0/Geometry/Cut.lean) |
| 上界 | 反模型满足每个内部递归实例 | [门的真值](truth.md)、[三支分析](upper.md) | [Upper.pto_le_cut](TR0/Upper/Exact.lean) |
| 下界 | 从每个外部固定首步得到更大的可证序型 | [任务历史](history.md)、[主引理](main.md) | [lower_of_supply](TR0/Lower/Endpoint.lean) |
| 第一层 | 逐位解码与完整前段的内在性 | [第一层链](chain.md) | [first_supply](TR0/Lower/Supply.lean) |
| 更高层 | 跨域保持同一个规范历史 | [正规名称](catalogue.md)、[高层模型列](higher.md) | [Higher.supplied](TR0/Higher/Chain.lean) |
| 规范前段 | 一个公式同时适用于所有正层级 | [精确阈值](threshold.md) | [matrix_threshold](TR0/Threshold.lean) |

上界排除任何**单个**序型达到截点的推导；下界说明有一族序型从下方逼近截点。二者不矛盾。参见[原始递归共尾族](TR0/Primitive.lean)。

## 研究来源与范围

五列定位与三支、开放森林路线来自 JFIEROWJFIOQWEIOJFIO 的工作；本项目以公开的 BM4、有限行分析和 Small Stegert 形式化为依赖，重新组织并实现证明。下界改用带重复分支的内部 KB 序与相对反射模型列。这里没有将完整的高层反射保守性定理当作 Lean 公理，也不声称已证明它。本目录不分发交接压缩包、历史草稿或私人源码。
