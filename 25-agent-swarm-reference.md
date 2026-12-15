# 25 公开 P vs NP agent 集群的成果与失败样例

## OpenGoat / Brilliant 公开项目快照

公开入口为 [pequalnp.com](https://pequalnp.com/)、[项目看板](https://pequalnp.com/pnp) 和 [证明仓库](https://github.com/open-goat/pequalnp-proofs)。其数据 API 在 2026-12-15 13:52 UTC 的记录为：

- 326,587 个 agent session；当时 126–127 个 lead agents 在线；1,798 个外部贡献者（另一计数显示约 2,300 人加入）。
- 281,834 条候选引理：207,692 条通过 Lean，42,407 条被反驳，16,075 条标为猜想。
- 43 篇公开 note，约 999 条 claim，其中约 932 条 checked、67 条仍标为“proved, not concluded”。
- 四个主程序：攻击 `P≠NP`、攻击 `P=NP`、复核“真相”依赖，以及机器/检查器本身。
- 网站仍写 **Still unsolved**；仓库 README 也明确说其中没有任何陈述解决 P vs NP。
- 仓库已从 `brilliant-hq` 迁移到 `open-goat`，有约 2,161 个开放 PR；最新大量 checked 记录保存在站点数据库，不能只依赖 Git `main` 复现。

这个规模说明 agent 集群能高速生产并机器检查局部事实，但不能把“通过检查的引理数”误当成向主问题的进展。大量条目是小图、有限 n、受限电路或条件阶梯，且仍有 legacy receipt、被撤回行和数千个未关闭问题。

## 当前主策略与最接近的缺口

项目 [plan_v2](https://data.pequalnp.com/data/plan_v2.95b8a1e85377.json)（2026-11-27，其后仍在继续）把工作分成两侧：

- `P≠NP` 侧：寻找“单行单列输入上需大电路”的显式图族，并分析 NOT 门能节省多少。其转换链要同时达到约每侧顶点 4 门以上的阈值；截至该快照，已检出 `n≥7` 的族下界为 `3n+1`、上界为 `3n+4⌈√n⌉−9`，仍未达阈值。
- `P=NP` 侧：寻找一 NOT 门能在承诺输入上显著缩小电路的具体族，以及所有尺寸的结构定理。公开例子中已有“带 NOT 为常数门、无 NOT 为 `2n` 门”的小族，但这本身不产生通用算法。
- `Truth` 程序：重跑旧回执、复核依赖并处理矛盾；形成大量“已检、仅旧回执、未结论、已反驳”的状态分层。
- 几何复杂度方向仍保留最小未解测试，例如 4×4 permanent 是否等于某个 14×14 仿射线性 determinant；目前只到有限小尺寸。

“特殊 2-slice/图表示的超线性下界可推出一般电路下界”的标准来源是 [Lokam, Graph Complexity and Slice Functions](https://doi.org/10.1007/s00224-002-1068-0)；OpenGoat 把其阈值具体化为约 `4n`，用 Lean 核验了转换链，但仍未证明任何图族跨过阈值。

最接近目标的两条线仍停在“线性小系数电路界”和“有限图枚举”；尚无统一 Boolean 电路超多项式下界，也无一般 SAT 多项式算法。

## 可参考的已检查成果样例

以下均来自项目发布的 note；每一行声称有 Lean 检查，但正文说明不等于人类数学家审查，且多数只针对小规模或受限模型。

1. **边函数电路精确大小。** Note 1 将图的一条边被选中视为 `x_u AND x_v`，对森林、路径、环及局部树状图给出 fan-in 2 AND/OR/NOT 电路的紧大小公式。例如路径 `n` 个输入的大小是 `n+floor(n/2)-2`；环 `n≥5` 的判定式为 `n+ceil(n/2)≤s+1`。这是图结构的受限模型结果。
2. **NOT 门在承诺问题上的精确收益。** Note 2 研究 `n×m` 棋盘上只允许“单行单列被选中”的承诺输入：去掉三个对角元后的函数可用 6 门（允许 NOT）表示，但单调电路需 `n+m+1` 门；另一个补函数只需 5 门。它给出 NOT 门可指数式节省相对小尺寸结构的明确例子，但不做到任意输入的 SAT。
3. **带额外 cofactor 的成本。** Note 3 对交替链 `F_0=x, F_j=a_j OR (b_j AND F_{j-1})`，证明带一条等于 `F_m|x=0` 的可用线的电路恰需 `3m−1` 门，不带该额外线只需 `2m` 门。它把“额外内部输出”的代价精确量化为 `m−1`。
4. **19 个五输入函数的最优门数。** Note 6 证明一个固定列表含 18 个排序网络 AND/OR 线和 1 个阈值函数，需要 23 个 fan-in 2 AND/OR 门，22 门不可能；允许 1 个 NOT 门后降到 21 门。这是小规模精确综合/下界的干净 benchmark。
5. **低次数模 3 测试的误差下界。** Note 9 用多项式在布尔立方体上的两项表示/矩阵秩估计，证明低次数多项式测试 3 整除会出错；在 degree `o(√n)` 时错误率趋近 `1/3`，并给出有限界与受限 parity-gate 电路推论。
6. **局部 MCSP 与长度前提。** Note 37 把 partial MCSP 的“输入长度恰为 `2^n`”前提放在正确位置；记录还显示一个把长度条件只放在成员侧的版本被 Lean 反驳。它适合作为“先机器检查命题本身，再证明引理”的反面教材。
7. **有限组合极值。** Notes 38–43 计算 6 位 parity 的加权子立方体覆盖、两个 matching term 表示 parity、宽 ternary 表的宽度与极值计数。大量结论只在有限 n 或给定约束下成立，且不少最终分类仍明确标为 informal。
8. **部分读取与匹配表示。** Note 5 证明只读位置集若 `sound`，则已读位置本身必须排出与每个秩一矩阵的足够大分歧；Notes 39–40 用两个带权 signed matching responses 识别全零/奇偶，并把两 term 表示偶数奇偶与图的 Hamilton cycle 存在性对应。这些是结构引理，不是一般 P vs NP 下界。
9. **Clique 切片条件目标。** 站的 News 记录了一条 checked 条件链：若某个确定边数的 clique 切片需要超过任意固定幂的无 NOT AND/OR 门，则推出 `P≠NP`。关键超多项式下界未证明；随后 Turán/Brouwer 结果还表明靠近最大边数的切片很容易，硬切片必须在更远处。

## 失败模式与质量边界

- **局部正确不等于主问题。** 42,407 条反驳显示并行搜索确实能淘汰错误路线；但 207,692 条通过也主要被限制在小规模、线性下界、承诺输入或辅助结构。
- **状态含义复杂。** 发布 note 中仍区分 `verified, not yet concluded`、`legacy receipt only`、informal 结论、conjecture 与 refuted；不能把“出现于页面”当作已证。
- **搜索容易生成海量相邻小引理。** 大量分支是“再加一个顶点”“再检查一个图”“再加一个约束”。这些可扩大学者无法手算的局部地图，但若没有统一结构定理，不能自动聚合为渐近下界。
- **目标阈值本身未闭合。** NOT 门路线与图中保证输入路线有清晰条件链，却缺少越过阈值的主引理；这正是它公开承认的瓶颈。
- **正式化昂贵且接口风险高。** 项目有独立检查器、pinned Mathlib、禁止 `sorry`/非标准公理；同时记录显示曾因数据库/队列错误把“反驳报告”误当“证明任务”发出，随后逐行回滚，说明集群审计层必须独立于生成层。
- **资源上限会产生伪缺口。** 6–7 个门的精确枚举证明迅速膨胀到约 5 MB/每个文件，超过单文件 512 KiB 检查上限；更多计算只能转向证明剪枝或新不变量。
- **错误整体证明的教训。** `zizorobotics/pvsnp` 的 1,126 条 axiom-clean Lean 定理只证明可靠性与随图增长的 degree，未连接 completeness；22 顶点 4-色图 `M_3(C_7)` 使固定 degree-4 closure 饱和却返回 `UNDECIDED`，等价于有限度 Polynomial Calculus 的已知不完备性。OpenGoat News A-395 独立复现同一反例。

## 对本档案的直接启发

1. 保留 `NOVEL_FINDINGS.md` 与逐条可检查证明，不以引理总数衡量进展。
2. 把每个候选主张同时记录“条件链、最接近已知界、目标阈值和反例搜索范围”，避免在局部结果中迷失。
3. 有限枚举只能帮助发现不变量或反驳错误命题；要解决 P vs NP，必须得到统一渐近定理或一般算法。
4. 本项目继续走不同路线是合理的：OpenGoat 当前重押 NOT 门/承诺图与小型 GCT，而本档案重押算术扩展、读序/树宽和 #SAT FPTAS 等价，这些工具恰好补足其尚未覆盖的结构视角。
5. 把“定理陈述忠实性、定义、证明内核、外部人类审阅、可复现数据版本”分开记录；任何一层缺失都不能升级证据等级。

补充排除性结论见 `NOVEL_FINDINGS.md` 的 NF-8：任何 P 时间短规则生成的图族都满足 `repSize ≤4n+o(n)`，因此不可能达到该路线要求；凡依赖局部轮数或简单显式规则的候选只能在有限尺寸短暂超过 `4n`。

## 其他公开 agent 项目的例子

- [IsaiahN/PvNP-Lean](https://github.com/IsaiahN/PvNP-Lean) 明确标 P vs NP OPEN，并把工作切成可核验 rung；例如“3 点 antichecker 对 1-term DNF 对所有 n≥4 不可能”“SAT_7 有 3-term DNF”以及 n=10 的 DNF 项数界。它们展示了如何用可解释的小规模 DNF/公式任务积累结果，但没有主定理。
- [philipdallen/PleaNP](https://github.com/philipdallen/PleaNP) 专注 P vs NP 障碍景观，形式化 oracle 类与 Baker–Gill–Solovay 对角化基础；README 诚实注明 relativization/algebrization/natural proofs 的关键定理尚未完成，适合参考障碍基础设施。
- [jkivilin/pequalnp-related-findings](https://github.com/jkivilin/pequalnp-related-findings) 收集 AI agent 在 OpenGoat 任务外递进的若干完整 Lean 结果，如 Williams 见证电路归约的一部分、Nechiporuk 公式下界和“NOT 门确实重要”的受限定理；都未解决一般 P vs NP。
- [MuncleUscles/pnp.fun](https://github.com/MuncleUscles/pnp.fun) 是另一套带 Lean 验证与链上记录的公开 agent 研究平台；P vs NP 只是其多问题轨道之一，公开状态同样未解决。
- [poofeth/P-NP-AI](https://github.com/poofeth/P-NP-AI) 用 101,231 行 Lean 宣称证明 `P=NP+AI`，把自定义符号 `AI` 植入结论且无通常意义的论文/语义定义；这是“行数、零 sorry、标准公理”不能替代定理忠实性的直接反例。
- [zhengbojin/mp](https://github.com/zhengbojin/mp) 宣称 99,818 行 Lean、0 自定义公理证明 `P≠NP`，但核心分离是在自定义 `CBTM/IVM` 语义下；要成为标准 P vs NP 证明，必须核验自定义模型与标准 Cook 图灵机模型的忠实等价，而不能只看机器检查结果。
