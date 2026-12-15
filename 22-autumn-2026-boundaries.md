# 22 2026 秋季复杂度结果的布尔边界

截至 2026-12-15，Clay 的 P vs NP 条目仍标为 Unsolved。2026 年 9–12 月的若干预印本和 Lean 仓库改变了若干周围 conjecture 的状态，但都没有给出 P=NP 或 P≠NP 的无条件证明。这里只记录与当前目标直接相关的方向，避免把别的分离误接成 P vs NP。

## 固定宽度 SAT 的次指数算法

2026 年 10 月关于固定宽度 CNF 的工作声称给出 SAT 判定与精确计数算法，运行时间形如

`2^{O(n (log log n)^2 / sqrt(log n))}`，

并据此声称否定 ETH 与 SETH。若该证明成立，它仍只是**次指数但不是多项式**的上界：`2^{n/f(n)}` 随 `f(n)→∞` 增长，与 P=NP 相容，也与 P≠NP 相容。它使所有直接依赖 ETH/SETH 的下界论证失去依据，但并不产生 `NP⊆P`。

来源与证据状态见 [OpenAI 的 ETH 预印本与 Lean 范围](https://github.com/openai/math/blob/main/lean/docs/378.md)、[Anthropic 的 eth 项目](https://github.com/anthropics/formal-math/tree/main/eth)以及[公开审视记录](https://ethdiscussion.blog/2026/10/26/eth-refutation-examination-and-discussion/)；这些声明均非已发表、经同行审查的结果。

## NP-hardness 不等于 PTIME 下界

同一时期的 Unique Games、2-to-1 Games、近似 Max-Cut/Vertex Cover/着色等结果，形式上是“从 3SAT 到目标 gap/近似问题的确定性多项式时间归约”。这类陈述是

`3SAT ∈ P ⇒ 目标问题 ∈ P`，

而不是 `3SAT ∉ P`。即使归约完全无条件成立，当 P=NP 时两端都在 P，逻辑上并不矛盾。因此这些 NP-hardness 结果不能单独作为 P≠NP 的证明。相关范围见 [OpenAI family 102](https://github.com/openai/math/blob/main/lean/docs/102.md)。

## `VP≠VNP` 与布尔下界的方向

正特征下已知 `VP=VNP ⇒ P^#P⊆P/poly`，故 `P^#P⊄P/poly` 会推出 `VP≠VNP`；逆向不成立。2026 年所称的 `VP≠VNP` 因而没有给出 `NP⊄P/poly` 或任何 `E^NP`/`NE` 的布尔电路下界。第 17–18 节与第 21 节把它严格转化为多线性化、两遍程序和树宽方面的障碍，但布尔判定程序本身仍在 P。

同样，TR26-313 的结论是析取

`NE⊄SIZE[2^n/(2n)]` 或 `VP⁰ℤ≠VNP⁰ℤ`。

单个域上的 `VP≠VNP` 已使第二支成立，但不能从“第二支为真”反推第一支。这是一个容易混淆的肯定后件错误。

## 障碍现状

- **自然证明。** 2026 年的算术下界只有拟多项式或 `exp(c(log m)^{4/3})` 级；代数自然证明障碍目前要求更强得多的指数硬度，尚不足以触发该障碍，但也不提供布尔分离。
- **Algebrization/relativization。** 新的算术下界利用形式多项式与压缩-对角化；尚未形成对传统布尔类的非相对化下界，也没有经过完整形式化审核。
- **Promise/advice 类。** 新近的近最大电路下界针对 `ENP`、promise-MA 或带 advice 的类；它们包含 NP 之外的能力，不能下推到 NP。

结论：这些结果是有价值的结构与模型进展，但当前最严格能说的仍是：没有新的 P vs NP 证明，也没有已知定理把 2026 年的 VP/VNP、ETH 或 UGC 结果直接变成 P≠NP。
