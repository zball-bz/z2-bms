# Z₂ 与 Bashicu 矩阵系统

Lean 4 foundations for ordinal analysis of second-order arithmetic via BM4.

目标是把 BM4 的有限组合、对象理论的推导和证明论序数比较分开验证。
当前提交只有可构建的工程框架，**不包含已完成的 TR 等式证明**。

## 构建

使用 Elan 安装 `lean-toolchain` 指定的版本，在仓库根目录执行：

```sh
lake build          # 全部目标
lake build Z2BMS    # 公共库
lake build TR0      # 首个子项目及其依赖
```

共享库入口为 [Z2BMS.lean](Z2BMS.lean)。[TR₀ 子项目](projects/tr0/README.md)
单向依赖公共库。后续项目不应通过 TR₀ 间接取得基础定义。

## 证明边界

先给出纸面论证和精确的引理陈述，再实现 Lean 证明。分别标明
标准模型中的数值事实、对象理论内部的推导及外部的序型比较。
不能将带有未兑现前提的定理记作无条件结果。

## 相关工作

- [Rachel Hunter：BM4 良序性](https://arxiv.org/abs/2307.04606)
- [Adam P. Goucher：Z₂ 与 BM4](https://github.com/apgoucher/z2_eq_bm4)
- [Sigmoid：有限行与投射理解](https://github.com/hzyhhzy/proof-theoretic-ordinal-results/tree/main/bms-bounds)
- [Small Stegert 截点](https://github.com/zball-bz/small-stegert-bms)

上述链接为参考资料，当前框架只导入 Lean 自带库。
