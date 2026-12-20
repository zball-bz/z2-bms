# Z₂ 与 Bashicu 矩阵系统

Lean 4 foundations for ordinal analysis of second-order arithmetic via BM4.

目标是把 BM4 的有限组合、对象理论的推导和证明论序数比较分开验证。
已在 Lean 中证明[第一层 TR 的五列等式](projects/tr0/main.md)：

$$
|\Pi^1_1\text{-}\mathsf{TR}_0|_{\mathrm{WO}} =
\rho\big((000)(111)(211)(310)(200)\big).
$$

入口定理是 [TR0.pi11_tr0_eq_cut](projects/tr0/TR0/Lower/Endpoint.lean)。右侧为 BM4 生成序中的严格前段序型。所有正层级的[五列上界](projects/tr0/upper.md)和[严格前段独立性](projects/tr0/threshold.md)也已证。**第二层及更高层的反向下界仍待完成**，剩余条件是对相应投射测试构造[反射模型列](projects/tr0/history.md)。

## 构建

使用 Elan、Git 和 Python 3.9 以上版本，在仓库根目录执行。首次构建使用初始化脚本：

```sh
bash scripts/bootstrap.sh  # 读取锁文件，生成上游模块并核对哈希，拉取缓存，构建
lake build          # 后续增量构建
lake build Z2BMS    # 公共库
lake build TR0      # 首个子项目及其依赖
python3 scripts/check.py  # 查看主要定理及公理依赖，在新环境重放 TR0
```

共享库入口为 [Z2BMS.lean](Z2BMS.lean)。[TR₀ 子项目](projects/tr0/README.md)
单向依赖公共库。后续项目不应通过 TR₀ 间接取得基础定义。

审核脚本默认检查 Lean 构建警告、列明的声明和内核重放。只做增量检查时可加 `--quick`；这会略过重放。

## 证明边界

先给出纸面论证和精确的引理陈述，再实现 Lean 证明。分别标明
标准模型中的数值事实、对象理论内部的推导及外部的序型比较。
不能将带有未兑现前提的定理记作无条件结果。

## 相关工作

- [Rachel Hunter：BM4 良序性](https://arxiv.org/abs/2307.04606)
- [Adam P. Goucher：Z₂ 与 BM4](https://github.com/apgoucher/z2_eq_bm4)
- [Sigmoid：有限行与投射理解](https://github.com/hzyhhzy/proof-theoretic-ordinal-results/tree/main/bms-bounds)
- [Small Stegert 截点](https://github.com/zball-bz/small-stegert-bms)

三个 Lean 依赖的版本见 [lake-manifest.json](lake-manifest.json)。Sigmoid 的部分模块由其仓库的 `Upper/prepare.py` 从锁定的 Goucher Git 对象生成；不要用没有 Git 历史的源码快照替代。
