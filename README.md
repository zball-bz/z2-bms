# Z₂ 与 Bashicu 矩阵系统

Lean 4 foundations for ordinal analysis of second-order arithmetic via BM4.

## 主结果：正层级投射超限递归

对每个 $n\ge 1$，在[本项目的 WO 范数](projects/tr0/bounds.md)下证明了 JFIEROWJFIOQWEIOJFIO 提出的五列等式：

$$
\left|\Pi^1_n\text{-}\mathsf{TR}_0\right|_{\mathrm{WO}}
=\rho\big((0^{n+2})(1^{n+2})(2\,1^{n+1})(31)(2)\big).
$$

每对括号是一列。幂表示数字重复，短列末尾补零。$\rho$ 是生成矩阵在 BM4 严格下降序中的前段序型。第一例为 `0 111 211 31 2`，第二例为 `0 1111 2111 31 2`。

- [TR0.pi1_tr0_eq_bms](projects/tr0/TR0/Equality.lean)：带原始矩阵数据的定理。`TR0.pto_eq_cut` 是便于引用的等价形式，取 $k=n-1$。
- [TR0.primitivePto_eq_pto](projects/tr0/TR0/Primitive.lean)：将递归比较限制到原始递归比较，结果不变。
- [TR0.matrix_threshold](projects/tr0/TR0/Threshold.lean)：对任意生成矩阵，可固定一个算术比较公式，同时刻画其严格前段在所有正 TR 层级的可证性与独立性。

结合 Sigmoid 的理解层级结果，得到严格交错：

$$
|\Pi^1_n\text{-}\mathsf{CA}_0|_{\mathrm{WO}}
<|\Pi^1_n\text{-}\mathsf{TR}_0|_{\mathrm{WO}}
<|\Pi^1_{n+1}\text{-}\mathsf{CA}_0|_{\mathrm{WO}}.
$$

[中文证明与模块导航](projects/tr0/README.md) · [三支反模型上界](projects/tr0/upper.md) · [开放森林下界](projects/tr0/main.md) · [高层模型构造](projects/tr0/higher.md)

## 构建

在 Linux 或 WSL 中使用 Elan、Git 和 Python 3.9 以上版本。Lean 版本由 [lean-toolchain](lean-toolchain) 固定。首次获取代码并验证：

```sh
git clone https://github.com/zball-bz/z2-bms.git
cd z2-bms
bash scripts/bootstrap.sh  # 读取锁文件，生成上游模块并核对哈希，拉取缓存，构建
lake build          # 后续增量构建
lake build Z2BMS    # 公共库
lake build TR0      # 首个子项目及其依赖
python3 scripts/check.py  # 查看主要定理及公理依赖，在新环境重放 TR0
```

如只想先核对主定理，完成初始化后运行：

```sh
lake env lean --stdin <<'LEAN'
import TR0
#check TR0.pi1_tr0_eq_bms
#print axioms TR0.pi1_tr0_eq_bms
#check TR0.matrix_threshold
LEAN
```

共享库入口为 [Z2BMS.lean](Z2BMS.lean)。[TR₀ 子项目](projects/tr0/README.md)
单向依赖公共库。后续项目不应通过 TR₀ 间接取得基础定义。

审核脚本把主定理与展开的五列数表逐项对照，列出主要声明的公理依赖，并遍历导入的本地模块，检查非 `unsafe` 的定义和定理（包括私有辅助定理）。允许的公理为 `propext`、`Classical.choice` 和 `Quot.sound`。最后用 `leanchecker --fresh` 从空环境重放 `TR0` 及其依赖。`--quick` 仅略过重放。

## 证明边界

这里的 TR₀ 取算术理解基底和带参数的前束递归模式；下标 0 不指投射层数。五列公式不覆盖算术递归层 $n=0$。两族范数都共尾于完整二阶算术的 WO 范数，但这不等于给出了所有 $Z_2$ 子理论的分类，也不是弱元理论内的统一证明提取算法。

本仓库使用 AI 辅助研究：Codex 负责证明设计、引理接口、复核与中文说明；通过 T3 Code 调度 Gemini Helium（xhigh）编写具体 Lean 证明。最终以锁定依赖、定理陈述和内核可重放的证明项为准。

## 相关工作

- [Rachel Hunter：BM4 良序性](https://arxiv.org/abs/2307.04606)
- [Adam P. Goucher：Z₂ 与 BM4](https://github.com/apgoucher/z2_eq_bm4)
- [Sigmoid：有限行与投射理解](https://github.com/hzyhhzy/proof-theoretic-ordinal-results/tree/main/bms-bounds)
- [Small Stegert 截点](https://github.com/zball-bz/small-stegert-bms)

三个 Lean 依赖的版本见 [lake-manifest.json](lake-manifest.json)。Sigmoid 的部分模块由其仓库的 `Upper/prepare.py` 从锁定的 Goucher Git 对象生成；不要用没有 Git 历史的源码快照替代。
