# TR₀：投射超限递归

**阶段：矩阵部分和对象理论已建立，精确的理论上下界尚待证明。** 从总仓库根目录运行 `lake build TR0`。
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

1. [对象理论](theory.md)：参数化的内部递归公理、标准模型、由单点序得到同层理解以及任意 Z₂ 模型中的拼接证明。
2. 矩阵：[四次定向复制的证明](geometry.md)；[生成性](TR0/Geometry/Construction.lean)、[父表](TR0/Geometry/Parents.lean)、[首步](TR0/Geometry/FirstStep.lean)和[共尾定理](TR0/Geometry/Cut.lean)。
3. 下界：[从编码停止性传回 Hilbert 推导](TR0/Lower/Transfer.lean)是条件定理，仍需开放森林的下降历史与模型链。
4. 上界：[初始站点和高行刷新](TR0/Upper/Frame.lean)已证。[公式门真值](truth.md)和算术比较传递已证，还需实现三支递归任务。
5. [汇合判据](TR0/Calibration.lean)：定义 TR 的 WO 范数，证明两族分别共尾于完整二阶算术，并分离逐点等式的两个未决目标。见[详细证明与现状](bounds.md)。

本目录不分发原作者的交接包、历史草稿或源码快照。
