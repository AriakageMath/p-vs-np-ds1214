# Lean 核验覆盖表

规则：只有表中明确列出可编译 Lean 文件与定理名的行，才计作“Lean 已验证”。其余行只代表纸面推导、外部 Lean 仓库或尚待形式化的复杂度接口；不得在对外结论中混写为机器验证定理。

所有本地文件使用官方 Lean 4.19.0、无 Mathlib；验收要求退出码 0，且无 `sorry`、`admit` 或自建 `axiom`。标准公理允许 `propext`、`Quot.sound` 及有限选择产生的 `Classical.choice`。

## 已闭合的有限内核

| 主张 | Lean 文件与主定理 | 已核验范围 | 不在内核中的部分 |
|---|---|---|---|
| NF-4：固定有限域上的 99% 黑箱反例 | `lean/GenericBlackboxCounterexample.lean`：`allAssignments_nonzero_count`、`zero_blackbox_accuracy_at_least_99pct`、`generic_blackbox_accuracy_and_distinction`、`q2/3/4/5_first_99pct_threshold_is_7/12/17/21`；`lean/GF4Counterexample.lean` 给出 `F₄` 特例 | 任意 `q≥2` 的 `q^n` 全枚举、无重复、零支撑恰 `(q-1)^n`、整数正确率界、AND 与恒零黑箱区分、`q=2,3,4,5` 首个阈值 | 实数对数表达；黑箱与真实程序/算法的对应条件 |
| NF-1：两遍复制的投影恒等式 | `lean/MultilinearProjection.lean`：`projection_identity`、`interpolate_table_unique`、`acceptToSat_satToAccept` | 任意 `m,K`、任意 3-CNF、组到代表位的 `parent` 映射；两遍接受集合与原满足赋值双射；整数缩放的 `2^(N-m)` 投影恒等式及插值唯一性 | Hrubeš 的显式 VNP-完全族、统一公式构造、VP/VNP 电路下界和复杂度归约 |
| NF-5：同序/反序确定性两遍程序 | `lean/SameOrderDP.lean`：`sameDP_eq_spec`、`sameDP_entry`、`reverseDP_eq_spec`、`reverseDP_entry` | 任意交换半环、同序三元状态 DP、反序状态对 DP、每层 `2w³`/`2w²` 转移数、位串共 `2^n` | 机器执行每条转移的实际域运算计时；外部声称的 3,360 组对照没有随附测试脚本 |
| NF-5：反序稠密矩阵递推 | `lean/TwoPassRecurrence.lean`：`revDP_eq_directSum`、`nat_revDP_eq_directSum` | 任意交换半环上矩阵代数、反序递推与全位串直接展开恒等式 | 具体图灵机时间模型；同序稠密情形 `O(nw⁴)` 的运行时间界 |
| NF-5：同序稠密 `O(nw⁴)` 递推 | `lean/DenseSameOrder.lean`：`denseDP_eq_pathSum`、`denseDP_entry`、`denseLayerOps_eq`、`denseTotalOps_le` | 任意交换半环上的双轴稠密收缩恒等式；每层精确计数 `4w^4+3w^3`，总计 `≤ |layers|·8w^4` | 图灵机/电路指令级运行时间模型；非交换半环与非严格同序读序 |
| NF-6：配对环与完整配对程序恒等式 | `lean/PairedRingGeneral.lean`：环单位/符号/奇偶判据；`lean/PairedProgramIdentity.lean`：`cnf_pairedProgram_weighted_identity`、`cnf_pairedProgram_weighted_identity_parity` | 任意 `m≥2`、任意 3-CNF 与出现位置布局；接受赋值与满足赋值双射、每个接受权重 `(-1)^N`、总权重等于符号倍满足计数 | `Mod_m P` 归约、Valiant–Vazirani 和复杂度类/`P=NP` 推论 |
| NF-7/28：树宽 2 排列完整分类 | `lean/TwTwoperm.lean`：`tw2_permutation_theorem`、`twLE2_iff_avoids_forbidden`、`twLE2_iff_two_permutations`、`forbidden_k4Minor`、`no_k4_of_simplicial` | 精确图 `H_σ`、宽度 2 的单纯消去/弦完成模型、K4 子式阻塞、两种允许排列的消去序、完整排列刻画 | 将 `TwLE2` 接回张量网络及域运算门数估计 |
| 仿射包见证搜索内核 | `lean/QueryCompressionKernel.lean`：`bad_mask_incidence_bound`、`avoiding_mask_spec`、`high_dimensional_common_split`、`search_never_false`、`empty_reports_none`、`search_iff`、`search_rounds_le` | 显式 GF(2) 候选、坏掩码计数、位条件期望同时劈分、最多 `n+1` 轮、抽象 `formed/lists` 契约下 soundness/completeness | 从完整 oracle 机器、RREF 批查询和每个限制实例生成 `lists` 的外部接口 |
| 固定随机种子的转录边界 | `lean/OracleTree.lean`：`candidate_list_bound` | 深度 `k` 二元决策树至多 `2^k` 个叶子，真实答案路径输出在叶表中 | 图灵机查询带编码与多项式时间解释 |
| 仿射归一化与转录合并桥 | `lean/QueryCompressionBridge.lean`：`FiniteAffineSpace.candidate_spec`、`bounded_answerTable_spec`、`mergedAnswerTable_length_le`、`mergedTree_yield_kernel_hypotheses_all_leaves`、`mergedTree_yield_kernel_hypotheses_true_path` | 显式仿射表示可归一化为精确 `Shaped`/`Genuine` 候选；转录树叶子界、真路径/全叶子/非空表族均得到内核所需两项契约 | 从任意 CNF/电路/闭包谓词提取显式方向行；完整 RREF 唯一性、并行 NP 协议和单个 oracle 带解码 |
| 查询压缩端到端有限装配 | `lean/QueryCompressionAssembly.lean`：`finiteAffineSpace_toKernel_candidate_spec`、`mergedTree_search_iff_true_path`、`sampledTrees_search_iff_one_good_seed` | 将 Bridge 的候选、决策树、合并叶表转换为 Kernel 类型，并调用 `search_iff`；抽样多随机种子树时只需至少一棵好种子的真实路径含真包候选 | 概率下界/ε 误差分析、完整 oracle 机器/NP 协议/运行时间未形式化 |
| NF-8：OpenGoat 阈值算术排除 | `lean/OpenGoatBoundary.lean`：`eventual_openGoat_bound`、`representation_eventually_below_barrier`、`excludes_eventual_openGoat_route`、`polynomial_circuit_eventually_below_barrier` | 任意 `d≥1,C,c`，`s≤Ck^c` 时编码上界最终严格低于 `4·2^k+2^k/d`；`s≤k^c` 特例；显式转入外部转换前提 | 邻接电路到单调表示的 OpenGoat 转换链本身；从图族得到一般电路大小下界 |

## 尚在收尾或未闭合

| 项目 | 状态 |
|---|---|
| NF-2 树宽收缩算法 | 目前只有文字算法与 Python 小例校验；尚无 Lean 版一般树分解消元定理 |
| NF-3 `P=NP ⇔ #SAT FPTAS` | 经典复杂度等价；本项目尚未形式化完整图灵机复杂度类，不得标成 Lean 已验证 |
| NF-9 短描述不等式与固定时间模拟 | 目前为纸面模拟与文献推论；尚无 Lean 程序编码模型 |
| Leitmeir 四个复杂度外推（相对化、非一致、随机化、固定函数下界） | 有限内核、转录界与桥接可验证；完整的 `P/NP/FP/BPP/poly` 类语义尚未本地形式化，当前只能标为“有限证明内核已验证 + 类级归约待 Lean 化” |

## 必须保持的陈述修正

- 反序/同序 `O(nw³)` 对确定性转移成立；同序任意稠密转移的直接三元更新是 `O(nw⁴)`。
- 随机化查询压缩版本成立依赖“多项式次抽样固定随机种子后展开 oracle 答案树”，不是枚举全部随机带；文献审计中的相反初判已纠正。
- NF-6 的同式环已有 Tully（2026-12-03）先例；新意在配对权重应用。
- NF-8 只排除一般电路大小 `o(n)`（充分条件为 `poly(k)` 标签规则）；仅 `poly(n)` 规则不自动被排除。
- NF-9 指 Longpré–Watanabe/Hirahara 的多项式时间放大 SoI，不是完全同时间界等式。
