# 27 其他复杂度路线的严格靶点与边界

本文件记录此前未纳入档案的证明复杂度、有界算术、元复杂度、通信与查询复杂度路线。它们没有无条件解决 P vs NP，但给出了若干方向正确的反证靶点。

## 元复杂度：两个精确等价

### 1. `MINnKT`

[ECCC TR25-203](https://eccc.weizmann.ac.il/report/2025/203/)考虑限制在多项式时间程序上的非确定性时间有界 Kolmogorov 复杂度 `nKt`，证明

`MINnKT ∈ BPP ⇔ NP ⊆ BPP`。

因此证明 `MINnKT∉BPP` 会推出 `P≠NP`；反过来，若 `P=NP`，它必然在 BPP。它没有直接给出现成下界工具：判定要求“所有计算路径要么正确要么失败”的全局性质，不能由 SAT 判定器直接计算。

### 2. 条件多字符串链式法则

[ECCC TR25-089](https://eccc.weizmann.ac.il/report/2025/089/)证明：`Kt` 的条件 `o(N)` 误差多字符串链式法则等价于

`E ⊄ io-SIZE[2^{o(n)}]` 且 `GapMcKtP ∈ promise-P`。

若存在子指数安全的 witness encryption，`GapMcKtP` 为 NP-hard，此时链式法则失败与否等价于 `P≠NP`。当前阻塞在指数电路下界和 NP-hardness 两端。

## 固定时间界 Kolmogorov 对称信息性

[Longpré–Watanabe](https://doi.org/10.1006/inco.1995.1120)与 [Hirahara（CCC 2022）](https://drops.dagstuhl.de/storage/00lipics/lipics-vol234-ccc2022/LIPIcs.CCC.2022.26/LIPIcs.CCC.2022.26.pdf)表明：`P=NP` 会推出固定时间界 `K_t` 的对称信息性（SoI）。若能显式构造一对字符串违反该固定时间界 SoI，就直接推出 `P≠NP`。

需要严格区分定义：

- [ECCC TR26-021](https://eccc.weizmann.ac.il/report/2026/021/)无条件反驳的是 Levin 型 `rKt/pKt` 的 SoI；
- [ECCC TR26-290](https://eccc.weizmann.ac.il/report/2026/290/)给出 `pnKt` 的平均情形反例及若干强元复杂度下界；
- 这些结果把时间计入复杂度，不等同于 Longpré–Watanabe 允许多项式时间放大、时间界固定的 `K_t`。因此它们**不能直接推出 P≠NP**。

这给出目前较具体的未用靶点：把 2026 年 Levin 型 SoI 失败的对角化技术迁移到固定时间界 `K_t`。障碍是构造短程序枚举时同时控制枚举器自身运行时间。补充的定量结果见 `NOVEL_FINDINGS.md` NF-9：运行时间 `t`、程序长度 `O(log t)` 生成的对在 `p(t)` 下自动满足固定时间 SoI，而任何多项式时间单向函数都会推出 SoI 失败。

## 证明复杂度与有界算术

- Cook–Reckhow 给出 `NP=coNP` 当且仅当存在多项式有界的命题证明系统。因此 `NP≠coNP ⇒ P≠NP`，但对某一个固定系统证明下界不足以得到 P≠NP，因为 P=NP 只要求至少存在一个多项式有界系统。
- **可行插值**能从 Resolution、Cutting Planes、特定代数片段等固定系统下界推出相应受限电路下界；它不覆盖一般 Boolean 电路。
- 有界算术中的独立性没有已知定理能直接转换为 P≠NP；描述复杂度 `P=FO(LFP)`、`NP=∃SO` 也未给出可证下界。
- [Santhanam–Tzameret](https://www.doc.ic.ac.uk/~itzamere/IPS-natProofs.pdf)证明：奇素数域上，`VNP≠VP` 等价于显式迭代下界 CNF 无穷多次没有多项式 IPS 证明。结合 2026 年所声称的 `VP≠VNP` 会得到该 IPS 下界，但不能升级为 `NP≠coNP`：这些 CNF 是否重言式未定，IPS 验证本身依赖 PIT，且 IPS 尚未被证明是 Cook–Reckhow 系统。
- [Hakoniemi–Limaye–Tzameret（arXiv:2605.04544）](https://arxiv.org/abs/2605.04544)给出对 roABP-IPSLIN 片段的无条件指数下界；仍只覆盖受限证明系统。

## 通信、查询与 promise 路线

- Karchmer–Wigderson 只刻画公式深度与通信游戏，落在 NC1/公式模型；一般电路/多项式时间算法不由此分离。
- 查询复杂度和第 02 节 `2^n` 下界只限制把公式隐藏的点值 oracle；显式 SAT 算法能读取公式结构。
- [Leitmeir（2026-11-26，含 Lean 核验）](https://github.com/lleit/affine-hulls-and-np-query-compression)证明 Naik–Selman Hypothesis B 的精确形式：

  `FP_∥^NP = FP^NP[O(log n)] ⇔ P=NP`。

  关键是并行 NP 查询可在多项式时间内恢复电路所有满足赋值的仿射包；若该总函数能用 `O(log n)` 次自适应 NP 查询完成，枚举多项式多个答案转录就得到候选仿射空间列表，再用共维下降搜索找出见证。于是证明这两个查询类不等价是一个与 P≠NP 等价的正式靶点；它把问题转成非自适应/对数自适应 NP 查询压缩下界，但尚无已知分离工具。

  本项目新增的 `lean/QueryCompressionKernel.lean` 已在裸 Lean 4.19 中独立核验有限核心：GF(2) 仿射候选的常值掩码计数、同时劈分高维候选的位条件期望构造、不会误报、空实例返回无解，以及抽象 `formed/lists` 契约下的见证搜索等价与最多 `n+1` 轮上界。`lean/QueryCompressionBridge.lean` 与 `lean/QueryCompressionAssembly.lean` 进一步核验显式仿射归一化、答案树合并及单一端到端有限定理 `mergedTree_search_iff_true_path`；抽样多随机种子树时由 `sampledTrees_search_iff_one_good_seed` 证明只需至少一棵好种子的真路径含真包候选。完整 oracle 机器、概率误差界、RREF 批查询协议和复杂度类等式仍未本地形式化，不能把有限装配结果表述为完整类定理已在 Lean 中闭合。
- `UP=P` 或 `NP=RP` 均不推出 P=NP；证明 `UP≠P` 或 `MINnKT∉BPP` 可以反证 P=NP，但尚无工具。
- 2026 年 UGC、2-to-1 Games、着色与近似阈值都是 NP-hardness 归约；P=NP 时归约仍成立，因此不能单凭它们推出 `P≠NP`。
- 2026 年 ETH 反驳给出 `#SAT` 的随机/确定次指数上界，并支持多项式空间；它把 SAT 放进 SUBEXP，但不给出多项式时间或 Boolean 电路超多项式下界。
- [Aggarwal（arXiv:2612.19657）](https://arxiv.org/abs/2612.19657)提出替代已失效 ETH 的 **Linear Witness Hypothesis（LWH）**：存在 `c>0`，使得不存在以至少 `2^{−cn}` 概率为每个可满足 3-CNF 找出见证的随机多项式时间 OPP 算法；等价地，满足赋值不能压缩到 `cn` 位。`LWH` 在 sparsification 下保持，且 `LWH ⇒ P≠NP`，因为 P 中 SAT 算法会以概率 1 输出见证。Hamiltonian Path 对应 QLWH。ETH 反驳算法只计数且含抵消，尚不能给出 `2^{−o(n)}` 成功率的 OPP；但 LWH 本身仍是未证假设。

## 优先次序

当前比继续修补一般计数求值更有希望的三类可证目标：

1. 固定时间界 `K_t` 的 SoI 反例（成功即 `P≠NP`）。
2. `MINnKT∉BPP` 或条件链式法则失败（需要新的下界技术）。
3. 将公开集群的“承诺图 4n 单调表示下界”推进到某个显式图族；这是另一条直接通向 NP⊄P/poly 的条件链。
4. 证明 `FP_∥^NP` 严格大于对数自适应查询类，从而由 Leitmeir 定理推出 `P≠NP`；需要新的 NP oracle 查询下界。
5. 证明 LWH 或 QLWH 中任一压缩下界；它们比 P≠NP 更强，且不与 ETH 反驳冲突，但目前没有可证工具。

三者目前都没有已知闭环，且都不能用 2026 年现成结果直接代入。
