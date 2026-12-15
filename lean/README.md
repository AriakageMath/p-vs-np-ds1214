# Lean 4 可复核证明

本目录使用官方 Lean 4.19.0，不依赖 Mathlib。每个独立文件可按以下方式检查：

```bash
LEAN=/tmp/lean419.FHwosa/lean-4.19.0-darwin_aarch64/bin/lean
"$LEAN" lean/Main.lean
```

新增加的证明均检查无 `sorry`、`admit` 或自定义 `axiom`；可接受的标准公理为 `propext`、`Quot.sound` 及有限选择产生的 `Classical.choice`。完整主张与边界见仓库根目录 `LEAN_COVERAGE.md`。

## 既有内核

- `Main.lean`：`PNP.no_exact_projection` 量化任意辅助变量类型，排除把三文字析取精确投影成 2-CNF；不包含 SCC 指数覆盖下界、奇偶查询下界或 P vs NP。
- `BooleanBridge.lean`：整数 Shannon 插值及布尔点正确性。
- `Frontier.lean`：活跃集合更新、缓存命中及一致读取时的轨迹一致性；不形式化完整编译器或共享电路计数。
- `Residual.lean`：限制变量后不产生新的本质变量，已固定变量不再本质。
- `CloneBits.lean`：两遍复制程序的一致性检查谓词。
- `StructuralMerge.lean`：交换测试次序仍得同一 XOR 函数且测试仍本质。
- `PairedWeights.lean`：GF(4) 域公理及配对权重恒等式。

## 2026-12 新增核验

- `GenericBlackboxCounterexample.lean`：任意 `q≥2` 的 `q^n` 枚举/去重、`(q-1)^n` 零支撑计数、整数正确率界、AND 与恒零黑箱区分以及 `q=2,3,4,5` 首个阈值。
- `GF4Counterexample.lean`：`F₄` 上 17 变量的具体反例、精确计数与阈值特例。
- `PairedRingGeneral.lean`：任意 `m≥2` 的 `R_m=(Z/mZ)[t]/(t²-t-1)` 单位关系、任意长度配对乘积的 `(-1)^N` 恒等式、`Z/mZ` 互补单位的奇偶判据。
- `PairedProgramIdentity.lean`：任意 3-CNF 的配对两遍程序接受/满足赋值双射与前缀权重恒等式，总权重等于 `(-1)^N` 倍满足计数。
- `MultilinearProjection.lean`：任意 `m,K`、任意 3-CNF 的两遍复制接受集合双射、整数缩放投影恒等式 `projection_identity` 与插值唯一性。
- `TwoPassRecurrence.lean`：任意交换半环上反序稠密矩阵递推等于全部位串直接展开。
- `SameOrderDP.lean`：任意交换半环上确定性同序三元状态 DP（`sameDP_eq_spec`）、反序状态对 DP（`reverseDP_eq_spec`）、`2^n` 位串计数及每层转移数。
- `DenseSameOrder.lean`：任意交换半环上同序稠密双轴收缩恒等式、每层 `4w^4+3w^3` 项及 `O(|layers|w^4)` 计数上界。
- `OpenGoatBoundary.lean`：NF-8 的阈值算术排除；外部电路到单调表示的转换以显式前提进入，不由该文件重证。
- `TwTwoperm.lean`：`tw2_permutation_theorem`，完整核验 `H_σ` 宽度 2 当且仅当反序或交换首两项、以及 `{120,210}` 模式判据；包括 K4 子式阻塞和显式消去序。

## 查询压缩有限链

- `AvoidUnion.lean`：有限坏集合的位条件期望规避引擎。
- `OracleTree.lean`：深度 `k` 二元决策树叶子数 `≤2^k`，真实路径输出属于叶表。
- `QueryCompressionKernel.lean`：GF(2) 候选的坏掩码计数、同时劈分、`search_never_false`、`empty_reports_none`、`search_iff`、`search_rounds_le`。
- `QueryCompressionBridge.lean`：显式仿射空间的高斯归一化得到精确 `Shaped/Genuine` 候选；答案树与合并叶表转换成内核两项契约。
- `QueryCompressionAssembly.lean`：通过真实模块导入把 Bridge 与 Kernel 接通，主定理 `mergedTree_search_iff_true_path` 与多随机种子有限版 `sampledTrees_search_iff_one_good_seed`。

由于 `QueryCompressionAssembly.lean` 导入前两个模块，检查它需要先生成 `.olean`：

```bash
BUILD=$(mktemp -d /tmp/pnp-query-assembly.XXXXXX)
"$LEAN" --root=lean -o "$BUILD/QueryCompressionKernel.olean" lean/QueryCompressionKernel.lean
"$LEAN" --root=lean -o "$BUILD/QueryCompressionBridge.olean" lean/QueryCompressionBridge.lean
LEAN_PATH="$BUILD" "$LEAN" --root=lean -o "$BUILD/QueryCompressionAssembly.olean" lean/QueryCompressionAssembly.lean
```

这条链只核验有限 GF(2) 搜索、候选归一化、转录叶表和类型转换。完整 oracle/寄存器机语义、完整 RREF 唯一性、任意 NP verifier 到显式仿射表示的提取，以及相对化/非一致/随机化的复杂度类等式不在 Lean 内核中，仍属于显式假设或纸面归约。
