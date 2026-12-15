# 24 2026 年 12 月算术—布尔桥的新尝试

2026 年 12 月初出现了几项把算术下界或计数算法推向布尔模型的新结果。它们比只看 `VP≠VNP` 更接近 P vs NP，但公开陈述都仍停在受限电路或多项式级下界。

## 从 permanent 推出 d-D 超多项式分离

[van Bremen–Pote（arXiv:2612.05167）](https://arxiv.org/abs/2612.05167)考虑 DNF 函数 `R_n(X)`：`n×n` 布尔矩阵至少有一行全为 1 或一列全为 1。该函数是多项式大小的 DNF，但在 **d-D 电路**（AND 的两个子电路变量集不交、OR 的两个分支互斥）中需要超多项式大小；证明把任何 d-D 转成算术电路，并借由零位置编码得到 permanent，再代入 2026 年 permanent 算术下界。

范围要点：

- 目标函数在 P 中，且本身是 DNF；下界针对 `d-D` 的限制模型。
- 翻译成算术电路时，decomposable AND 保证变量不重复，deterministic OR 保证分支没有重叠赋值；这两个性质对一般 Boolean 电路都不成立。去掉任一限制，关键翻译即失效。
- 它使知识编译图的若干净空比较无条件，但不排除 `R_n` 有一般多项式 Boolean 电路，也不推出 `VP=VNP` 或 P vs NP。

## 从矩阵乘法张量界推出一般布尔电路超线性下界

[Weis 的说明](https://github.com/danielweis/list-distinctness-circuits)与 [Robin 的独立 Lean 复述](https://github.com/rille111/matmul-9-4-listdistinct)把 OpenAI 矩阵乘法预印本中的 list-distinctness 张量下界转成一般扇入 2 Boolean 电路下界：判定 `2^w` 个 `2w` 位串是否有重复需要 `Ω(N(log N)^σ)` 门，其中 `N=2w·2^w`，`σ>0` 为某个未显式化的常数。这给出了对一般 Boolean 电路的超线性下界，但：

- 元素相异性本来在 uniform AC0/P 中；
- `N(log N)^σ` 对某个常数 σ 仍是多项式量级，离超多项式差得很远；
- 不能通过 padding 变成超多项式下界，否则会与显式算法冲突。

所以这证明张量方法能触及一般 Boolean 电路，但尚未跨越到超多项式或 NP 下界。

## 线性规划表示与 P≠NP 的新靶点

Black、Hertrich、Kober、Loho、Stargalla 的[预印本](https://hexagonmath.org/pdf/2612.00451v1)表明：若某族 0–1 多面体有多项式时间线性优化算法，则其最优值可写成两个多项式大小线性规划最优值之差，且可行域不随目标改变。要把此变成 P≠NP，需要找到一个可由短证书验证的显式 0–1 多面体族，并证明任何双线性规划表示都需超多项式大小；该下界仍开放。即使 2026 年已有强多项式线性规划算法，也不能解决这几族多面体的扩展复杂度下界。

## 其余接近方向及其阻塞

- **NOT 门限制。** Kardeş 的 ECCC 预印本构造了需要 `log n−O(log log n)` 个 NOT 门的多项式时间布尔函数，并对某个 NP-完全族给出接近 Fischer 上界的结果；在少一个 NOT 门的预算下证明超多项式电路下界仍是开放目标，且等价于排除部分一般电路。
- **非交换算术电路。** Raz 对行序行列式/permanent 得到 `2^Ω(n)` 下界；它只针对乘法不可交换的算术模型，不对应一般 Boolean 电路。
- **时间—空间与唯一性。** 新的 NTM 低空间模拟、`NL=UL`（单路径对数空间）以及 2-SAT 计数下界改善的是空间或受限分解模型；P vs NP 是多项式时间问题，这些结果没有直接蕴含。
- **两层模电路/线性电路。** 新的指数下界针对固定模门或线性门模型；一般 Boolean 电路可模拟这些模型，反向不成立。

结论：12 月的结果证明算术下界与计数技术确实能穿透到若干受限布尔模型，并已触及一般 Boolean 电路的非平凡超线性下界；但每一次真正靠近 P vs NP 时，都会遇到 decomposability、读序、局部性、degree/重数或多项式级指数不足中的至少一道边界。它们没有关闭 P vs NP。

## 2026-12-14：显式线性下界继续上升

[Braulov–Levitskii–Chukhin–Levtsov–Kulikov–Mihajlin–Smal（arXiv:2612.22834）](https://arxiv.org/abs/2612.22834)证明任意 `k`-directional affine disperser 的乘法复杂度（只计 AND 门，XOR/线性门免费）至少为 `3n/2−k`；使用 Li–Zhong 的 `O(log n)` 显式构造，首次把单输出显式 Boolean 函数的已知乘法复杂度下界从 `n−1` 提高到 `3n/2−O(log n)`，并把多输出下界提高到 `5n/2−O(log n)`。论文同时列出近期 general-B2 下界已推进到约 `4n−O(log n)` 与该文的 `4.5624n` 级结果。它们仍只是线性下界，且目标函数在 P 中，不能分离 NP。
