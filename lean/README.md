# Lean 4 可复核引理

使用官方 Lean 4.19.0，不依赖 Mathlib。仓库根目录运行：

    lean lean/Main.lean

已实际执行成功，退出码 0；顶层定理 PNP.no_exact_projection 的 #print axioms 输出仅为 [propext]，没有 sorryAx。定理量化任意辅助变量类型，排除把三文字析取精确表示为一个 2-CNF 的存在投影。该形式化不包含 SCC 指数覆盖下界、奇偶查询下界或 P vs NP。

另运行 `lean lean/BooleanBridge.lean` 和 `lean lean/Frontier.lean`。后者核验活跃集合更新的来源、缓存命中及正确读取时的整段轨迹一致性。它没有形式化完整编译器、共享电路计数或任意域的复杂度界。

`lean lean/Residual.lean` 核验限制变量后不产生新的本质变量，以及已固定变量不再本质。合并图的存在性与 coNP 完全性仍由第 12 节文字证明。

`lean lean/CloneBits.lean` 核验一致性检查谓词；两遍程序、解的双射和复杂度归约由第 14 节正文证明。
