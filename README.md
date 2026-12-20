# Z₂ 与 Bashicu 矩阵系统

Lean 4 foundations for ordinal analysis of second-order arithmetic via BM4.

目标是把 BM4 的有限组合、对象理论的推导和证明论序数比较分开验证。
首个子项目已验证任意高度的[五列截点](projects/tr0/geometry.md)及 [TR 对象理论](projects/tr0/theory.md)，证明每个正层级的 [TR 五列上界](projects/tr0/upper.md)和[严格前段的独立性](projects/tr0/threshold.md)。**等式的下界尚未完成。** [第一层反射链](projects/tr0/chain.md)已经在任意内部良序上构造。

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
