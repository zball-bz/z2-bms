# TR₀：投射超限递归

**第一层等式和全正层级上界已证。更高层下界尚待证明。** 从总仓库根目录运行 `lake build TR0`。
[TR0.lean](TR0.lean) 是子项目入口。

研究目标是验证 JFIEROWJFIOQWEIOJFIO 提出的五列截点。对外部固定的
$n\ge 1$，令 $h=n+2$，目标等式为

$$
\lvert\Pi^1_n\text{-}\mathsf{TR}_0\rvert_{\mathrm{WO}}
=\rho\big((0^h)(1^h)(2\,1^{h-1})(31)(2)\big).
$$

矩阵按列书写，幂表示重复数字，短列补零。右侧取严格前段序型。
第一例是 `0 111 211 31 2`，由 [TR0.pi11_tr0_eq_cut](TR0/Lower/Endpoint.lean) 给出无条件等式。算术递归不套用这个公式。

## 证明接口

1. [对象理论](theory.md)：参数化的内部递归公理、标准模型、由单点序得到同层理解以及任意 Z₂ 模型中的拼接证明。
2. 矩阵：[四次定向复制的证明](geometry.md)；[生成性](TR0/Geometry/Construction.lean)、[父表](TR0/Geometry/Parents.lean)、[首步](TR0/Geometry/FirstStep.lean)和[共尾定理](TR0/Geometry/Cut.lean)。
3. 上界：[公式门真值](truth.md)、[三支反模型证明](upper.md)与 [Lean 汇合定理](TR0/Upper/Exact.lean)。每个可证序型严格小于截点；取上确界得到 $\le$。
4. [推论](TR0/Consequences.lean)：正层级严格递增，第一层在 SSO 以下，第二层及以后在 SSO 以上。[独立性与可证性阈值](threshold.md)直接处理规范码关系，不假设孤立码之间可比。
5. 下界：[第一层反射链与前段并](chain.md)已完成。[内部下降历史与共尾阶段](history.md)说明如何安排重复任务。[从内部森林归纳传回 Hilbert 推导](TR0/Lower/Pullback.lean)和[开放森林主引理](main.md)已将一般情形归约到 `Supplied n`。该条件已在第一层兑现。
6. [范数与界](bounds.md)：[Calibration.lean](TR0/Calibration.lean) 定义 TR 的 WO 范数并证明两族分别共尾于完整二阶算术。`calibration_iff_lower` 将逐点等式的剩余义务精确地表述为 `Lower k`。

本目录不分发原作者的交接包、历史草稿或源码快照。
