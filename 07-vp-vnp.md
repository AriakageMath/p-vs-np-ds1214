# 07 2026-12-15 文献关卡：VP/VNP 到布尔复杂度

## 原始来源与证据级别

1. [Anthropic 原始发布](https://raw.githubusercontent.com/anthropics/formal-math/main/vp-vnp/README.md)：11 月 23 日公布的材料主张任意域的有向 Hamilton 回路多项式、以及特征非 2 时的 permanent，即使作逼近也需要 m^(Ω((log m)^(1/3))) 门。提交了 Lean 4；README 明说未经过人类数学家审查，并把 Lean 的证明检查与定理陈述是否忠实分开。
2. [OpenAI 11 月 24 日加强稿](https://github.com/openai/math/blob/main/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/intro.tex)：声称无深度限制的同两族下界 exp(c (log N)^2/(log log N)^2)，甚至在只逼近 N 次分量、允许其他次数任意的 Zariski 闭包模型中。读取了主定理和模型定义，未复核整套关键引理。其技术结构包括张量价格、对所有均衡割的统一放置、压缩与计数；不是恒深下界的直接代换。
3. [Anthropic issue #63](https://github.com/anthropics/formal-math/issues/63)：外部作者提交 Lean 桥，报告两个定性的 VP≠VNP 陈述等价。它的证据不覆盖两个原证明的完整独立审核，也没有证明定量界或不同闭包类相同。
4. [LST 原稿](https://eccc.weizmann.ac.il/report/2021/081/)是恒深下界基线。[Kabanets–Impagliazzo](https://www.cs.sfu.ca/~kabanets/Research/poly.html)的通用整数 PIT 去随机化给的是 NEXP ⊄ P/poly **或** permanent 无多项式算术电路；即使第二支已成立，也不能据此推出第一支。[2026 年低次 PIT 论文](https://eccc.weizmann.ac.il/report/2026/313/)的常数无关二择一也不自动给 NP 对 P 的分离。

## 已核查的迁移障碍

- 设 A_G 为 0/1 邻接矩阵。有向 Hamilton 回路存在性只需要判断整数 HC(A_G)>0；多项式的形式计算强得多。以 permanent 为参照：0/1 二分图 perfect matching 的存在性可用增广路求解，而同一 0/1 矩阵的 permanent 输出的是所有匹配的数量。存在性和计数必须分开；这是桥不自动成立的例子，不是独立性定理。
- 在有限域里，形式多项式与它诱导的函数不是一回事。F₂ 上 x²−x 在全部布尔输入上为零，却不是零多项式。Hamilton 回路计数还可能在模 2 后变零：三个顶点的无自环完全有向图有两条有向 Hamilton 回路（循环位移不重复计），故 HC(A_G)=0 mod 2，然而明确存在回路。
- 布尔门可原地算术化：AND=xy，OR=x+y−xy，NOT=1−x，门数常数倍增长。这个电路只承诺在 {0,1}^n 上对。做规范化必须模掉 x_i²−x_i；不能假设求规范多线性代表只增加多项式代价。仅“次数可能暴涨”不构成不可能性证明，因为很多电路能直接简化。

## 更明确的未证桥

若目标是从特征 2 的 VP≠VNP 导出布尔结论，一个具体候选是证明：任意能在布尔立方体上算出指定 VNP 多线性族的布尔电路，经某个统一多线性提取构造，给出同一形式族的多项式大小算术电路。这还要求从 P=NP 得到该族的布尔求值；对 Hamilton 多项式在 F₂ 上是计数奇偶性而非存在性，不能假定 P=NP 给出它。

短期先比较两种替代：(a) 从布尔分解直接构造函数型秩证明（对 quotient 乘法的重叠变量与抵消必须有上界）；(b) 找减弱假设但仍能处理重叠的精确提取定理。不得把有限域上的布尔函数等价与任意域上的形式恒等混用。
