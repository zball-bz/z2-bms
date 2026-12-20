# TR₀：投射超限递归

**阶段：五列矩阵部分已完成，理论上下界尚待证明。** 从总仓库根目录运行 `lake build TR0`。
[TR0.lean](TR0.lean) 是子项目入口。

研究目标是验证 JFIEROWJFIOQWEIOJFIO 提出的五列截点。对外部固定的
$n\ge 1$，令 $h=n+2$，目标等式为

$$
\lvert\Pi^1_n\text{-}\mathsf{TR}_0\rvert_{\mathrm{WO}}
=\rho\big((0^h)(1^h)(2\,1^{h-1})(31)(2)\big).
$$

矩阵按列书写，幂表示重复数字，短列补零。右侧取严格前段序型。
第一例是 `0 111 211 31 2`。算术递归不套用这个公式。

## 证明接口

1. 对象理论：带参数、沿任意内部良序递归的公理和 WO 范数。
2. 矩阵：[四次定向复制的证明](geometry.md)；[生成性](TR0/Geometry/Construction.lean)、[父表](TR0/Geometry/Parents.lean)、[首步](TR0/Geometry/FirstStep.lean)和[共尾定理](TR0/Geometry/Cut.lean)。
3. 下界：开放森林的下降历史、模型链及向对象理论传回良序证明。
4. 上界：有限站点的登记、同一极限模型中的真值、三支递归任务。
5. 汇合：检查两个方向所用的理论和比较编码是否一致，再审计主定理依赖。

本目录不分发原作者的交接包、历史草稿或源码快照。
