# 03 后续研究

## 对齐目标
- 上界路线：给出显式 3-SAT 的、所有实例正确且统一确定性多项式时间的算法。SAT 自归约不是该算法本身。
- 下界路线：给出某个 NP 语言不在 P 的证明；NP 不包含于 P/poly 也足够，但更强。
- 文献基线：[Clay 问题说明](https://www.claymath.org/millennium/p-vs-np/)、[Williams: Non-uniform ACC Circuit Lower Bounds](https://people.csail.mit.edu/rrw/acc-lbs-journal-final.pdf)、[Aaronson–Wigderson: Algebrization](https://www.scottaaronson.com/papers/alg.pdf)。Williams 的结论涉及 NEXP 与受限电路，不能换成 NP 对一般电路。自然证明障碍需要相应伪随机性假设；不宜简称为所有组合证明都不可能。

## 优先子问题
尝试超出“精确保留所有解”的约束：是否允许只保证保留至少一个解、可恢复一个见证，或用多项式个可检查子问题覆盖解空间？先证明一类具体压缩不能做到，再检查这个限制是否真的覆盖预期算法。对宽度有界、Schaefer 类或结构化实例的结论不得外推到无结构 3-SAT。

第二条独立候选是算法到下界：对比受限电路到通用电路的闭包、见证压缩和 SAT 节省量，定位哪些前提是已有结果，哪些依然是目标。不要把假定已有的通用超多项式节省当作推导结论。
