# 29 文献查重与陈述审计（截至 2026-12-15）

本文件只核查 `NOVEL_FINDINGS.md` 的 NF-1 至 NF-9、两份专题调研（同序/反序两遍程序求值、\(\mathbb F_4\) 上 99% 黑箱反例）以及 Leitmeir 查询压缩定理及其推论。核查以公开网页检索为主，并对已定位到的论文读取了 DOI 页、arXiv/ECCC/OpenAlex 记录或 PDF 正文。

“未发现精确先例”只表示本次检索范围内未发现同一对象、同一参数和同一结论；不排除更早或未数字化的结果。下文的“重合度”分别说明**同一对象、同一方法、同一结论**三层，而不把相关文献误写成相同结果。

## 一、总表

| 条目 | 最接近来源与年份 | 精确重合情况 | 查重结论 |
|---|---|---|---|
| NF-1 | Hrubeš，2015 手稿/2017 期刊论文，[PDF](https://users.math.cas.cz/~hrubes/PDFs/Mult.pdf)，[DOI](https://doi.org/10.1145/2940323) | 目标族、单调 2-CNF、VNP 完备性和多线性化难点完全取其 Theorem 1；两遍常宽程序和 `1/2` 投影机制未见于该文 | 构造组合有新颖性，但几乎全部势能来自 Hrubeš；未发现相同“两遍程序投影族”精确先例 |
| NF-2 | 树分解/因子图消元的通用上界，见 [Arnborg–Corneil–Proskurowski 1987](https://doi.org/10.1137/0608024)；两遍 ABP 的专门结构见 [Anderson 等 CCC 2016](https://doi.org/10.4230/LIPIcs.CCC.2016.30) | 按树宽做指数于树宽的消元是经典机器；未见 `H_σ` 的精确定义、`q_0` 参数及该条件推论 | 方法不新，精确定理未发现先例；不是无条件下界 |
| NF-3 | Stockmeyer，1983，[DOI](https://doi.org/10.1145/800061.808740) | `P=NP ⇒` 确定性近似计数以及 `#SAT` FPTAS 临界等价是 Stockmeyer 的标准推论；与 `B_F` 的同质点对应只是直接代入 | **没有核心新定理**；工作区文字也明确把它列为经典推论 |
| NF-4 | Schwartz 1980，[DOI](https://doi.org/10.1145/322217.322225)；Zippel 1979，[DOI](https://doi.org/10.1007/3-540-09519-5_73)；DeMillo–Lipton 1978，[DOI](https://doi.org/10.1016/0020-0190(78)90067-4) | 仅共享有限域点值估计和 Schwartz–Zippel 背景；`d=n=17>q=4` 正是经典 `d/q` 界失效的区间 | 未发现同一 `F4`、17 变量、99% 点值黑箱不可区分先例；证明本身是直接的支撑计数 |
| NF-5 | [Lee–Pyne–Vadhan，ECCC TR23-102](https://eccc.weizmann.ac.il/report/2023/102/) / [APPROX-RANDOM 2023](https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2023.44)，Proposition 4.1；[Anderson 等 CCC 2016](https://doi.org/10.4230/LIPIcs.CCC.2016.30)，Lemma 2.6 | 2023 文已将同序/反序两遍 permutation BP 转成宽 \(2w^2\) 的 ROABP，但用均值挑一个中间态，损失优势因子 `1/w`；2016 文给同序 2-pass 宽 \(w^4\) 的 ROABP | 方法与状态构造高度重合；未发现相同模型中精确 `O(nw³)` 任意权重求值、反序 `O(nw²)` 确定性 DP 的同一陈述 |
| NF-6 | 二次商环与伴随矩阵是标准工具；2026-12-03 Tully 已公开同一 `R_m`，[Zenodo 记录](https://zenodo.org/records/24788700) | 只重合同一个环定义 `(Z/mZ)[t]/(t²-t-1)`；Tully 研究 `t^n=1-t` 的阶，不涉及配对权重、两遍程序或 SAT 计数 | 环本身不是首次出现；配对权重应用未发现精确先例 |
| NF-7 | 树宽 2 等价于部分 2-树/K4-子式禁用，见 [Wald–Colbourn 1983](https://doi.org/10.1002/net.3230130202)；两遍程序的 ROABP 转换见上述 2016/2023 文 | 树宽 2 的经典结构判据完全经典；反序块加正序块、`{120,210}` 模式和精确二元分类未见于检索结果 | 未发现精确先例；分类本身是初等模式论证加经典串并联判据 |
| NF-8 | OpenGoat [L-meta-11096](https://github.com/open-goat/pequalnp-proofs/blob/main/lean/PEqualNP/MetaComplexity/L11096.lean)、[L-meta-12318](https://github.com/open-goat/pequalnp-proofs/blob/main/lean/PEqualNP/MetaComplexity/L12318.lean)，2026；[Lokam 2003](https://doi.org/10.1007/s00224-002-1068-0)；[Karp–Lipton 1980](https://doi.org/10.1145/800141.804678) | 表示上界逐项就是公开 Lean 转换链；`4n+o(n)` 排除结论是该链的直接算术推论；Lokam 提供图复杂度/切片函数背景 | 未发现独立论文写过该排除结论；OpenGoat 条目不是同行评审文献，且“任何局部规则”须按计算时间收紧 |
| NF-9 | [Longpré–Watanabe 1995](https://doi.org/10.1006/inco.1995.1120)；[Hirahara CCC 2022](https://doi.org/10.4230/LIPIcs.CCC.2022.26) | `P=NP⇒SoI`、`SoI⇒无单向函数` 与 `OWF⇒¬SoI⇒P≠NP` 都是已发表结论或其逆否；短描述拼接不等式未找到逐字先例，但属标准模拟论证 | 新意只能放在定量迁移边界；术语“固定时间 SoI”容易误解为左右使用同一时间界 |
| Leitmeir | [项目仓库](https://github.com/lleit/affine-hulls-and-np-query-compression)，2026-11-26；[Zenodo DOI](https://doi.org/10.5281/zenodo.24570685) | 问题由 Naik–Selman 1996、Buhrman–Fortnow–Torenvliet 1997 提出/研究；2026-11-26 的公开证明首次把它无条件等价到 `P=NP` | 未见更早的同一无条件定理；但为未同行评审、明确披露 AI 协助的预印本，相对化/非一致/随机化均不在其 Lean 范围 |

---

## 二、逐条核查

### NF-1：两遍程序规范扩展投影到 Hrubeš 的族

**来源。** Hrubeš 手稿日期为 2015-04-21，正式本题为 *On Hardness of Multilinearization and VNP-Completeness in Characteristic 2*，ACM Transactions on Computation Theory 9(1)，2016 年在线、2017 年印刷，[DOI](https://doi.org/10.1145/2940323)。Theorem 1 直接断言：存在多项式时间可构造的单调 2-CNF 族 `α_n`，其多线性化 `α̂_n` 对 VNP 困难，并在特征非 2 时 VNP-完全；Corollary 2 给出 `VP≠VNP ⇒` 存在易计算布尔函数族而多线性化不在 VP。

**重合度。**

- **同一对象：** `α_n`、把 2-CNF 补成 3-CNF、VNP 难度以及 `1/2` 点对应的代数杠杆均来自 Hrubeš。其 Lemma 5 还明确使用了特征非 2 时的恒等式 `∑_v f(v,y)=2^m f(1/2,…,1/2,y)`。
- **同一机制：** 规范扩展对重复文字副本投影的关键步骤，就是第 18 节对 `N-m` 个非代表副本代入 `1/2`；这很接近 Hrubeš Lemma 5 的“消去一组变量并取多线性化”技巧。
- **不重合部分：** 未见有人先把任意常宽两遍分支程序的多线性化表示写成这样的投影，再把结果用于“具体常宽两遍程序族的 `VP≠VNP` 下界”。

**结论与边界。** 未发现相同“具体两遍程序投影族”的精确先例；但若把 NF-1 写成“首次把多线性化与 VNP 联系起来”会与 Hrubeš 明显重合。建议继续保留现在的限定：新意只在两遍程序表示与投影接口，不在 `α_n` 或多线性化现象本身。`VP≠VNP` 是条件而非已独立确认的前提，且该结论不直接推出布尔下界。

### NF-2、NF-5、NF-7：两遍读序、精确求值与树宽

#### 1. 相关文献

1. **通用树宽消元。** [Arnborg–Corneil–Proskurowski 1987](https://doi.org/10.1137/0608024) 等经典工作建立了部分 `k`-树/树宽参数算法；“在宽 `t` 的树分解上以 `q^{O(t)}` 做因子消元”不是新方法。
2. **读多次 ABP 的 ROABP 模拟。** Anderson–Forbes–Saptharishi–Shpilka–Volk，CCC 2016，[DOI](https://doi.org/10.4230/LIPIcs.CCC.2016.30)。其 §1.4.2 与 Lemma 2.6 证明同序 `k`-pass 宽 `w` ABP 可变成宽 `w^{2k}` 的 ROABP；`k=2` 给 `w^4`。§1.4.3 明言反序情形“甚至更简单”，并指出两遍变化读序的通用收缩代价。
3. **同序/反序 permutation BP 的宽 `w^2` 转换。** Lee–Pyne–Vadhan，*On the Power of Regular and Permutation Branching Programs*，ECCC TR23-102，2023，[ECCC](https://eccc.weizmann.ac.il/report/2023/102/)，正式版 [DOI](https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2023.44)。Proposition 4.1 证明：若同序或反序两遍 permutation BP 宽 `w` 对 `f` 有优势 `ε`，则存在宽 `w^2` 的 permutation SOBP 有优势至少 `ε/w`。该证明确实使用“挑出第一遍末态/接受态 `v*`，构造状态对 `(v_i,v_{n+i})`”的方法。
4. **树宽 2 的经典判据。** [Wald–Colbourn 1983](https://doi.org/10.1002/net.3230130202) 及串并联图/部分 2-树经典理论给出无 `K_4` 子式与树宽至多 2 的等价；NF-7/28 的 `K_4` 子式排除正落在此经典框架内。

#### 2. NF-5 的精确重合度

- **反序。** Lee–Pyne–Vadhan Proposition 4.1 的第二个证明逐字构造状态对 `(v_i, v_{2n-i})`，这与 NF-5 的 `O(nw^2)` 确定性状态对/矩阵递推几乎同源。不过原文针对 permutation BP 的平均优势，并把概率损失 `1/w` 放入结论；没有写成任意稠密/确定性转移的规范多线性扩展算术电路。
- **同序。** Proposition 4.1 用一个平均论证固定 `v*`，只保留宽 `w^2` 的一个分量，优势损失 `1/w`。NF-5 要精确恢复规范扩展，必须对全部 `w` 个候选中间态求和，自然形成三元状态 `(第一遍状态, 第二遍状态, 第二遍初态)`，得到 `O(nw^3)`；这与 Proposition 4.1 是同一状态分层，但它在精确求值处没有为此三元状态给出同名定理。Anderson 等给出的 `w^4` ROABP 转换是同一思想的较粗通用界。
- **稠密转移与正序/反序以及 NF-7。** 未发现精确先例；反序块矩阵递推后接正序三态 DP 是直接组合。两个树宽 2 排列的完整分类、`{120,210}` 模式判据也未发现公开先例。

**建议措辞。** 不应说“同序/反序两遍程序以前没有被多项式模拟”；2023 年 Proposition 4.1 已明确给出宽 `w^2` 模拟。可以准确表述为：“已有工作给出概率/ROABP 模拟；本项目给出任意转移下规范扩展的精确求值及算术电路，并把同序的额外 `w` 因子与精确求和对应起来。”

**潜在陈述漏洞。**

- `O(nw^3)` 是确定转移同序三元 DP 的界；对稠密加权转移直接照三元状态更新会是 `O(nw^4)`，文档已正确限定。
- `tw(H_σ)` 是一般 ALG 图结构参数，高树宽既非必要也非充分于算数扩展困难；文档没有倒置该箭头，应继续保持。
- 反序 `O(nw^2)` 只对确定转移或每条状态转移至多常数非零项成立；一般稠密转移仍是 `O(nw^3)`。

### NF-3：`#SAT` FPTAS 临界刻画

**来源。** Larry Stockmeyer，*The Complexity of Approximate Counting*，STOC 1983，118–126，[DOI](https://doi.org/10.1145/800061.808740)。其结果是随机近似计数可由 NP oracle 完成，确定近似计数可由 `Σ₂^P` oracle 完成。因此 `P=NP` 立即给出确定性近似计数；反过来，把计数压到乘性相对误差并精确识别 0，取固定 `ε=1/2` 就能判 SAT。

**重合度。** 除了把问题搬到 `B_F(1/2,…,1/2)=#SAT(F)/2^N` 之外，等价定理本身完全属于已知理论；`NOVEL_FINDINGS.md` 和 `23-fptas-equivalence.md` 已诚实标为经典推论。未发现“两遍程序同质点 FPTAS 精确等价于 `P=NP`”这一字面写法的独有论文，但由标准 `#SAT` FPTAS 等价与恒等式直接得到，不宜作为独立新颖定理。

**措辞修正。**

- 正式的 FPTAS 要求在输入完整 ε 时时间为 `poly(n,1/ε)`；若只写“对每个固定 ε 存在多项式时间算法”，那只是 PTAS 式族。项目给出的粗略界 `(1-ε)c ≤ A ≤ c/(1-ε)` 与通常的 `1±ε'` 相差一次固定重参数化。建议将两种定义都明确写出。
- 必须保留“计数为 0 时输出 0”；没有零值规则时，乘性近似本身对 0 不定义。

### NF-4：\(\mathbb F_4\) 上 17 变量 AND 的 99% 黑箱反例

**最接近的经典背景。**

- Schwartz–Zippel–DeMillo–Lipton：非零多项式次数 `d` 在有限域 `F_q` 上的零点比例至多 `d/q`（在标准 `d<q` 设定下给出非平凡上界），见 [DeMillo–Lipton 1978](https://doi.org/10.1016/0020-0190(78)90067-4)、[Zippel 1979](https://doi.org/10.1007/3-540-09519-5_73)、[Schwartz 1980](https://doi.org/10.1145/322217.322225)。
- 本例中 `f(x)=∏_{i=1}^{17}x_i` 的总次数为 17，而 `|F4|=4`，所以经典 `d/q=17/4` 界完全失效。这正是可以出现约 99% 消去支撑的边界。

**精确计算。** `P(AND)=0` 当且仅当至少一个坐标为 0，故

`Pr_{x∈F4^17}[P(AND)=0]=(3/4)^17=129140163/17179869184≈0.00751695<0.01`。

恒零预测器对恒零多项式严格 100% 正确，对 AND 至少 99.2483% 正确，却在 `(1,…,1)` 真值 1 处答 0。所需变量数由 `(1-1/q)^n<ε` 得 `n>log(1/ε)/log(q/(q-1))`，阈值计算正确。

**重合度与结论。** 本次搜索未发现针对 `F4`、17 变量 AND、固定百分比非自适应点值 oracle 的同一反例。数学内容与 Schwartz–Zippel 支撑界和初等计数直接相关，因此应表述为“一个小而精确的黑箱不可区分反例”，而不是新的多项式恒等测试下界理论。

**必须保留的边界。** 它只否定“黑箱只知道在均匀域点上平均精确率 ≥99%”这一承诺；不否定采用随机斜率、误差独立重采样或大域 `q>2N+3` 的直线纠错，也不否定可见程序描述的算法或第 16 节指定点精确求值。`F2` 上同类支撑虽更早跌破 1%，但域点全是布尔点，求值本来免费；文档对此区分正确。

### NF-6：任意模数 `m` 上的配对环

**最接近来源。** 2026-12-03 的独立预印本 Chloe Tully，*Exact Signed-Order Criteria and Prime-Power Stability for a Golden Quadratic-Ring Congruence*，[Zenodo](https://zenodo.org/records/24788700)，已经使用完全相同的环

`R_m=(Z/mZ)[t]/(t^2-t-1)`。

但该文研究固定目标 `t^n=1-t`、Fibonacci 周期与 CRT signed-order 条件，没有两遍分支程序、配对权重、`#SAT mod m` 或 `Mod_m P`。

二次扩环及其伴随矩阵/模多项式表示是标准代数工具；“`t(1-t)=-1`，故二者均为单位”也只是由 `t²-t-1=0` 立即得到的范数恒等式。

**精确重合与结论。**

- `R_m` 本身不是首次出现，尤其 2026 年 12 月 3 日已有同式独立记录；文档若把“首次给出构造”读成首次给出该商环，应改为“首次将该环用于配对权重”。
- 将 `R_m` 用于私有配对副本、得到 `P_{B_F^+}=(-1)^N #SAT(F)`，以及 `Z/mZ` 自身只在 `m` 奇时存在互补单位的判据，未发现更早逐字来源。
- `m=2` 还原 `R_2≈F4`、`m=4` 采用 16 元环绕开 `Z/4` 的 `F2` 剩余域障碍，代数判断正确。

**可能需补的洞。** 对一般合数 `m`，应继续用“在每个剩余域像均非 0、1”而不是只在素因子模下检查；复环中**所有**极大理想像才是一般交换环的单位判据。该构造的固定 `m` 结论是 `Mod_m P⊆FP`；只有算法对 `m` 的输入位长也多项式时才能取 `m>2^n` 恢复完整计数。文档已把这两个边界分开。

### NF-8：`4n+o(n)` 表示阈值排除多项式时间规则图

**直接来源。**

1. OpenGoat 公开仓库中的 [L-meta-11096.lean](https://github.com/open-goat/pequalnp-proofs/blob/main/lean/PEqualNP/MetaComplexity/L11096.lean) 与 [L-meta-12318.lean](https://github.com/open-goat/pequalnp-proofs/blob/main/lean/PEqualNP/MetaComplexity/L12318.lean)，提交日期 2026-11-25，提交说明明示由公开 agent fleet 与 AI 协助生成。L-meta-11096 的结论正是：若一般电路 `s` 可转为字面量电路 `2s`，且任意二部图可由字面量大小 `s` 表示，则其单调表示上界为

   `2s + 2·2^k + k·2^{⌈(k+1)/2⌉} + 2·2^l + l·2^{⌈(l+1)/2⌉}`；

   当 `k=l` 且 `n=2^k` 时为 `2s+4n+2k·2^{⌈(k+1)/2⌉}=4n+o(n)`。
2. [Lokam 2003](https://doi.org/10.1007/s00224-002-1068-0) 是图复杂度与切片函数把特殊图/切片下界接到一般电路下界的标准背景；[Karp–Lipton 1980](https://doi.org/10.1145/800141.804678) 说明 `NP⊆P/poly` 会使多项式层级塌缩到 `Σ₂^P`，所以 OpenGoat 路线若成功将强于通常的 `P≠NP`。

**重合度。** NF-8 的表示公式不是新证明，而是 L-meta-11096 与 L-meta-12318 的直接符号代入；这两行本身也不是同行评审论文。“任何 `P` 时间可计算图族都只有 `4n+o(n)` 上界、故不能越过路线阈值”的排除陈述，在本次检索中未发现独立论文先例。

**陈述漏洞。** `NOVEL_FINDINGS.md` 最后一句把“任何按局部轮数、简单显式公式或有限自动机规则定义的族”一概排除，范围比前提更宽：

- 只有**按 `k` 位行列标签求值耗时 `poly(k)`**，或等价地一般电路大小 `s=o(2^k)`，才有 `4n+o(n)` 的矛盾。
- 如果规则公式大小或轮数只保证 `poly(n)`，则 `s` 可能为 `Θ(n)`，上界只是 `6n+o(n)`，不能推出小于 `4n+n/d`。
- 有限自动机若状态数、局部邻域或输出常数随 `n` 增长而不随 `k` 多项式增长，也不自动属于该前提。

因此推荐把结论缩成：“凡邻接函数可在 `poly(k)` 时间按行列标签算出（因而有 `poly(k)` 大小一般电路）的图族，必满足 `repSize≤4n+o(n)`，不可能满足全部固定 `d` 所需的 `>4n+n/d`。”此外，OpenGoat 证明链目前只是公开机器核验材料，宜与正式同行评审结果分开标注。

### NF-9：固定时间 `K_t`、SoI、OWF 与短描述生成对

**经典来源。**

1. Luc Longpré 与 Osamu Watanabe，*On Symmetry of Information and Polynomial Time Invertibility*，Information and Computation 121(1):14–22，1995，[DOI](https://doi.org/10.1006/inco.1995.1120)。Hirahara 的介绍明确概括其两项结果：`P=NP⇒SoI`，且 `SoI⇒` 不存在单向函数。因此 `OWF存在⇒¬SoI⇒P≠NP` 是该文结论的逻辑逆否，不是新定理。
2. Shuichi Hirahara，*Symmetry of Information from Meta-Complexity*，CCC 2022，LIPIcs 234, Article 26，[DOI](https://doi.org/10.4230/LIPIcs.CCC.2022.26)。Definition 1.1 的 SoI 为

   `∃多项式 p，使 ∀x,y,t≥|x|+|y|: K_{p(t)}(x|y)+K_{p(t)}(y)-log p(t)≤K_t(x,y)`。

   其 Lemma 8.3、8.4 与 Theorem 8.5 确实把 SoI 推到多项式可采样分布上可错启发式预测及不可计算性；文中也说明 SoI 蕴含无 OWF。

**重要术语漏洞。** 这里的 SoI **不是**左右都以同一 `t` 为界的对称等式；左侧是允许多项式时间放大的 `K_{p(t)}`，还带 `log p(t)` 余量。把它称为“固定时间 `K_t` 的 SoI”容易被误解为 exact-time symmetry。建议写成“多项式时间放大的时间有界 SoI（Longpré–Watanabe/Hirahara 定义）”，并每次写出 `p(t)`。

**短描述拼接不等式。** 已知 `d` 长度 `ℓ=K_t(x,y)`，在时间 `t` 输出拼接。给定 `y` 时可按已知 `|y|` 截取 `x`；无条件输出 `y` 时可在描述中附加一个 `O(log t)` 位切分长度。故在 `p(t)≥t+O(|x|+|y|+log t)` 时确有

`K_{p(t)}(x|y)+K_{p(t)}(y)≤2K_t(x,y)+O(log t)`。

本次检索未在 Longpré–Watanabe/Hirahara 原文中找到这一完全相同的逐字式，它也是标准通用机模拟结论。其适用边界判断正确：若 `K_t(x,y)≤(1-ε)log p(t)`，拼接增加的 `O(log t)` 被 SoI 的 `log p(t)` 余量吸收，不可能在这种短描述生成对上违反 SoI；若 `K_t` 随 `log t` 线性增长，则不一定吸收。

**与 2026 年结果的边界。** [ECCC TR26-021](https://eccc.weizmann.ac.il/report/2026/021/)（Hu–Manor–Oliveira，*Failure of Symmetry of Information for Randomized Computations*，2026）与 [ECCC TR26-290](https://eccc.weizmann.ac.il/report/2026/290/)（Goldberg–Hu–Lu–Lyu–Oliveira，*Asymmetry and Complexity of Nondeterministic Computations*，2026）讨论 `rKt/pKt/pnKt` 等把运行时间计入复杂度的 Levin 型度量，不等同于上述 `K_{p(t)}` 多项式时间放大定义。NF-9 将二者区分是必要且正确的。

**结论。** NF-9 的经典两部分均非新结果；未发现精确逐字先例的是“短描述拼接余量与固定多项式时间 SoI 迁移障碍”；应把它标为初等定量边界，而不是新复杂度定理。

---

## 三、Leitmeir 查询压缩定理与四类外推

### 1. 精确结果、优先权与证据层级

- 原问题来源：A. V. Naik 与 A. L. Selman，*A note on p-selective sets and on adaptive versus nonadaptive queries to NP*，CCC 1996，224–232，[DOI](https://doi.org/10.1109/ccc.1996.507684)。
- 已有部分结果：H. Buhrman、L. Fortnow、L. Torenvliet，*Six hypotheses in search of a theorem*，CCC 1997，[DOI](https://doi.org/10.1109/ccc.1997.612295)。该文研究函数查询类相等，并在额外 `NP=coNP` 等条件下得到塌缩；还记载了 Beigel 的答案转录枚举思想。
- 2026-11-26 公开证明：Ludwig Leitmeir，*Functional NP Query Compression Is Equivalent to P = NP*，[Zenodo DOI](https://doi.org/10.5281/zenodo.24570685)，[GitHub/Lean](https://github.com/lleit/affine-hulls-and-np-query-compression)。对总二元字符串函数：

  `FP_∥^NP = FP^NP[O(log n)] ⇔ P=NP`。

- 证明只需对规范仿射包函数 `H` 的单向压缩：一批 `O((m+1)^3)` 个 NP 查询给出满足赋值提升向量的 RREF；对全部 `2^{O(log n)}` 个 oracle 答案带进行转录回放，得到含真仿射包的候选多项式大小列表；逐轮测试低维候选，并对剩余高维候选找一个不在任何 `V_i^⊥` 的奇偶掩码来降低真仿射包维数，从而确定性找见证。
- 证据状态：预印本只有 4 页，仓库显示 2026-11-26 创建、后续更新到 2026-12-14；README 明确披露 ChatGPT/Codex 参与，且“independent expert assessment remains open”。Lean 检查的是显式二进制寄存器机模型中的固定 NP verifier；与标准 oracle 磁带机对应及外部推论不在同一机器检查范围内。
- 独立复现：2026-12-15 的 Haitam Kadri，*Witness Compression and Threshold Decoding for Parallel NP Queries*，v1.1，[Zenodo DOI](https://doi.org/10.5281/zenodo.25231743)，明确把函数查询等价优先权归于 Leitmeir，用“可扩展前缀集合 + 仿射图覆盖”给出另一证明。这也是未同行评审、披露生成式 AI 协助的预印本，但降低了对单一证明文本的依赖。

**优先权判断。** 本次检索没有发现 2026-11-26 之前的同一无条件定理。该结果回答 Naik–Selman 1996 的问题，因此不能写成“全新问题”；新颖点是去掉 Buhrman–Fortnow–Torenvliet 的额外假设。公开后不到三周即出现独立复现，但两文都属于 preprint 状态，最终学术评价仍待外部审阅。

### 2. 四类外推的严格判断

#### （1）相对化版本：成立，但未被 Lean 核验

对每个 oracle `A`，自然版本

`FP_∥^{NP^A} = FP^{NP^A}[O(log n)] ⇔ P^A=NP^A`

可由同一证明直接得到：把普通电路换成允许 `A` 门的 oracle 电路，所有束查询仍是 `NP^A` 谓词；重放只处理 `O(log n)` 个 oracle 答案位；候选见证由 `P^A` 验证。Kadri 2026 的“Relativization”段也明确指出共享 oracle 的论证在相对化 `P^A` vs `NP^A` 两侧都适用。

但这不在 Leitmeir 的 Lean 定理、也不在已核验的固定 NP verifier 形式化里。应由 Baker–Gill–Solovay 型 oracle 论证说明：该相对化特征不自动解决未相对化问题（经典来源：Baker–Gill–Solovay 1975，[DOI](https://doi.org/10.1137/0204037)）。

#### （2）非一致版本：只能推到 `NP⊆P/poly`，不能推出 `P=NP`

将两边都允许多项式建议，即比较

`FP_∥^NP/poly` 与 `FP^NP[O(log n)]/poly`。

- `NP⊆P/poly`（等价于 `P/poly=NP/poly`）时，用建议电路回答所有固定 NP 查询，即可使一侧塌缩到另一侧；故两类相等。
- 反方向只能从“`H` 有一个非一致的自适应对数查询算法”得到：对每个长度硬编码正确的建议串去重放所有 oracle 转录，候选测试与奇偶掩码搜索本身不需要 oracle。这样为每个输入长度得到多项式大小普通电路，推出 Circuit-SAT 有 `P/poly` 大小电路，即 `NP⊆P/poly`，继而由 Karp–Lipton 得 `PH=Σ₂^P`。
- **不能得到 `P=NP`**，因为普通 `/poly` 建议无法在多项式时间内枚举或搜索，且 `NP⊆P/poly` 目前并不推出 `P=NP`。

本次检索未找到把这组非一致精确变体写成正式定理的论文；上面的等价形式应按未发表推导标注，并先固定 `/poly` 的定义是“每边一个多项式建议串”，而不是把建议隐含在可计算的算法描述中。

#### （3）标准随机化版本：成立，但需要抽样随机种子

令右侧使用标准多项式时间、多项式随机位的 bounded-error 类。正确关系是

`FP_∥^NP ⊆ BPP^NP[O(log n)] ⇔ NP=RP`。

（若把右侧换成确定性 `FP^NP[O(log n)]`，则是另一项更强的确定性压缩问题。）

正向不必枚举多项式长度的全部随机带。设自适应机器以至少 `2/3` 成功概率输出 `H(C)`。抽取多项式多个独立随机种子 `r_1,…,r_T`；对每个固定种子，只需枚举 `2^{O(log n)}` 条 oracle 答案带，即可得到多项式大小候选表 `L_{r_j}`。正确种子对应的列表必含 `H(C)`，故以至少 `2/3` 的概率 `H(C)∈⋃_jL_{r_j}`。随后运行确定性的仿射包列表搜索：若 SAT，则有高概率找到并直接验证见证；若 UNSAT，永远不会误报。因此得到单边错误的 `RP` 算法，即 `NP=RP`。反向在 `NP=RP` 下把每个并行 NP 查询逐一用 RP 判定器模拟并放大成功率，故落入 `BPP`，从而落入右侧。

这里的关键是只对多项式多个**固定随机种子**展开 oracle 答案树，而不是枚举全部随机带；此前审计一度把两者混同，特此纠正。若算法只保证对“程序随机、oracle 固定”的分布少数成功且无法重新抽取独立种子，则需要另查误差模型；标准 `BPP` 的独立随机性足以完成上述论证。最接近的外部随机化旁证仍是 Sebastian Ben Daniel，*Consequences of Polylogarithmic Membership Comparability for SAT*，arXiv:2609.34952，2026，[arXiv](https://arxiv.org/abs/2609.34952)，但它讨论的是更弱的随机 comparator，不是这份直接归约。

#### （4）公开附带推论与阈值归属

以下推论有明确独立依据：

- **Hypothesis A / P-selective。** 若 SAT 可多项式时间 truth-table 归约到 P-selective 集，则与 Leitmeir 定理结合得 `P=NP`；反向由 `P=NP` 取平凡建议集。项目 README、Buhrman–Fortnow–Torenvliet 1997 支持这组五假设等价。
- **稀疏集与对数可近似。** V. Arvind 与 J. Torán，*Sparse sets, approximable sets, and parallel queries to NP*，IPL 69:181–188，1999，[DOI](https://doi.org/10.1016/S0020-0190(99)00008-3)：SAT 的对数可近似性等价于并行/对数自适应 NP 查询类相等；NP-完全或 coNP-完全集对稀疏集的析取 truth-table 归约会推出该相等，从而推出 `P=NP`。Kadri 还证明多数 truth-table 版本和阈值特征假设的变体。
- **唯一见证方向。** `P=NP⇒Promise-Unique-SAT∈P` 是显然的，但反向不成立，因此它不是第六个与 `P=NP` 同义的假设。
- **单一线性阈值归因存在版本问题。** Kadri v1.1 称 Leitmeir “26 November note”的 §3 给出从线性阈值门归约推出 `P=NP`，并单独给出证明。但公开 Zenodo 24570685 与 GitHub 主分支当前文本只有 4 节，依次是查询类、候选仿射包搜索、仿射包批量计算、后果与形式化，**没有**该 §3。它可能来自另一份未公开/旧版 research note；在定位到原文之前，不宜把单一阈值推论直接列为已定位 Leitmeir 预印本的定理。

---

## 四、建议改写的结论等级

1. **保持为经典或直接推论：** NF-3、NF-9 的 `P=NP⇒SoI` 与 `SoI⇒无 OWF`、NF-5 的一般矩阵/状态对思想、NF-7 的树宽 2 串并联判据、Leitmeir 的 Hypothesis A/稀疏集外部推论。
2. **可称具体组合/模型贡献：** NF-1 的两遍程序投影接口；NF-2 的 `H_σ` 条件收缩；NF-4 的精确 `F4`/17 变量黑箱反例；NF-6 的配对环用于计数；NF-8 的 `4n+o(n)` 排除；NF-9 的短描述拼接余量分析。
3. **需要显著弱化或加前提：**
   - NF-6 不能称首次引入同式环 `R_m`；
   - NF-8 的“任何局部规则/简单公式”必须限定标签求值时间为 `poly(k)` 或一般电路大小为 `o(n)`；
   - NF-9 应写多项式时间放大 SoI，不能简称为同一时间界的“固定时间 SoI”；
   - Leitmeir 的相对化仅得到合理推论、非一致仅得 `NP⊆P/poly`、标准随机化不等价于 `P=NP`；三者在形式化与同行审阅前应明确标为“本项目审计推论”而非原定理。

## 五、核心链接汇总

- Hrubeš：[手稿 PDF](https://users.math.cas.cz/~hrubes/PDFs/Mult.pdf)，[ACM DOI](https://doi.org/10.1145/2940323)
- 两遍/读多次 ABP：[Anderson–Forbes–Saptharishi–Shpilka–Volk 2016](https://doi.org/10.4230/LIPIcs.CCC.2016.30)；[Lee–Pyne–Vadhan 2023](https://eccc.weizmann.ac.il/report/2023/102/)
- 树宽与部分 2-树：[Arnborg–Corneil–Proskurowski 1987](https://doi.org/10.1137/0608024)；[Wald–Colbourn 1983](https://doi.org/10.1002/net.3230130202)
- 近似计数：[Stockmeyer 1983](https://doi.org/10.1145/800061.808740)
- 随机多项式求值：[DeMillo–Lipton 1978](https://doi.org/10.1016/0020-0190(78)90067-4)；[Zippel 1979](https://doi.org/10.1007/3-540-09519-5_73)；[Schwartz 1980](https://doi.org/10.1145/322217.322225)
- 配对环同式先例（不同用途）：[Tully 2026-12-03](https://zenodo.org/records/24788700)
- 图表示阈值链：[L-meta-11096](https://github.com/open-goat/pequalnp-proofs/blob/main/lean/PEqualNP/MetaComplexity/L11096.lean)，[L-meta-12318](https://github.com/open-goat/pequalnp-proofs/blob/main/lean/PEqualNP/MetaComplexity/L12318.lean)，[Lokam 2003](https://doi.org/10.1007/s00224-002-1068-0)，[Karp–Lipton 1980](https://doi.org/10.1145/800141.804678)
- SoI：[Longpré–Watanabe 1995](https://doi.org/10.1006/inco.1995.1120)，[Hirahara 2022](https://doi.org/10.4230/LIPIcs.CCC.2022.26)，[ECCC TR26-021](https://eccc.weizmann.ac.il/report/2026/021/)，[ECCC TR26-290](https://eccc.weizmann.ac.il/report/2026/290/)
- NP 查询压缩：[Naik–Selman 1996](https://doi.org/10.1109/ccc.1996.507684)，[Buhrman–Fortnow–Torenvliet 1997](https://doi.org/10.1109/ccc.1997.612295)，[Arvind–Torán 1999](https://doi.org/10.1016/S0020-0190(99)00008-3)，[Leitmeir 2026](https://github.com/lleit/affine-hulls-and-np-query-compression)，[Kadri 2026](https://doi.org/10.5281/zenodo.25231743)，[Ben Daniel 2026](https://arxiv.org/abs/2609.34952)
