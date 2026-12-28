# Tight bounds on ten and twelve wires · 十线与十二线的精确界

[ThreeLayers.lean](ThreeLayers.lean) combines lower bounds for arbitrary comparator sequences with explicit networks of the same sizes. The outputs within each group may appear in any order.

[ThreeLayers.lean](ThreeLayers.lean) 将针对任意比较器序列的下界与达到下界的具体网络合并。两组输出各自的内部顺序不限。

| Theorem in `ThreeLayers` 定理 | Wires 线数 | Largest values 取最大数目 | Minimum gates 最少门数 |
|---|---:|---:|---:|
| `exactTenFour` | 10 | 4 | 20 |
| `exactTwelveFive` | 12 | 5 | 26 |
| `exactTwelveSix` | 12 | 6 | 26 |

The [reference repository](https://github.com/alenlili/selection-network-13-6/tree/37eae2cbe7912d122746f21552462bb6fa003a7c) uses these sizes in its proof of 30 for six of thirteen. The three equalities above establish the sizes independently in Lean. For thirteen wires the new estimates permit deleting at most three gates along either extreme path of a hypothetical 29-gate network. The theorems `routeLimit` and `optimalProjection` apply to every prefix. A mixed exit permits at most two hits. Three hits, or two with a mixed exit, force an optimal 26-gate completion on the restriction. The [29-gate lower bound](PINBOUND.md) therefore also follows from the two twelve-wire bounds by `PathBounds.three`. **These three equalities do not rule out 29 gates on thirteen wires.** In particular they do not certify the lists of viable prefixes in the reference trees.

[原仓库](https://github.com/alenlili/selection-network-13-6/tree/37eae2cbe7912d122746f21552462bb6fa003a7c)的十三线选六 30 门证明用到了这三个规模。此处独立地在 Lean 中证明三个等式。两个十二线界说明，假如存在恰用 29 门的十三线网络，沿任意极小或极大路径都最多能删去三门。`routeLimit` 和 `optimalProjection` 对任意前缀都成立。若路径出口仍在变化，则至多命中两门。已命中三门，或命中两门且出口仍在变化时，固定该输入得到的投影前缀必须能补成恰用 26 门的最优网络。通过 `PathBounds.three`，还能由它们重新推出[十三线至少 29 门](PINBOUND.md)。**三个等式仍未排除十三线恰用 29 门的情况。** 它们也未证明原树中可行前缀列表的完备性。

## Evidence · 证明内容

* [GapBounds.lean](GapBounds.lean) gives separate deletion allowances for fixing a zero, a one or two input bits. It invokes the proved suffix charge in [PathCharges.lean](PathCharges.lean). For fixed inputs, every comparator that acts as one uniform permutation can be removed. Each listed output column must vary on the full layer and be fixed to the stated common bit on the restriction. Such columns force additional removals in the suffix.
* [TenFourDeep.lean](TenFourDeep.lean) and [TenFour.lean](TenFour.lean) exclude all networks of size at most 19 on the weight-four layer. The bounds for deleting a zero or a one are 17 and 15 on nine wires. Hence the maximum path is allowed **four** gates. The two files together cover 1,719 prefixes.
* [TwelveFiveDeep.lean](TwelveFiveDeep.lean) and [TwelveFive.lean](TwelveFive.lean) exclude size at most 25 on the weight-five layer over 1,878 prefixes. The new ten-wire bound gives 22 for four of eleven by deleting two gates. Five of eleven needs 23. Their respective deletion allowances are three and two. The balanced twelve-wire case follows from the two complementary eleven-wire cases.
* Every expanded prefix checks all unordered wire pairs. Reversing a gate is absorbed by relabelling its outputs and the suffix. Each reference checks equality of the full image under one permutation, with a proved child for equal lengths or a smaller representative contradicting the lower bound already in force.
* [TightExamples.lean](TightExamples.lean) checks all 1,024 or 4,096 binary inputs per network using the predicate in [LayerCuts.lean](LayerCuts.lean). The examples use prefixes from `u10_4.tree`, `u12_5.tree` and `u12_6.tree`, completed by comparing the last two varying wires. The comparator lists are explicit. The Lean files read no data files and invoke no search program.

* [GapBounds.lean](GapBounds.lean) 对固定零、固定一、固定两个输入分别给出可删门数上限，并调用 [PathCharges.lean](PathCharges.lean) 中的后缀计数定理。固定输入后，等同于统一置换的门都能删去。证书中列出的每个输出列必须在整个重量层中变化，在受限输入中则全部固定为同一指定值。这些列保证后缀中还能删去相应数目的门。
* [TenFourDeep.lean](TenFourDeep.lean) 和 [TenFour.lean](TenFour.lean) 在重量为四的输入层上排除所有至多 19 门的网络。删去一个零和一个一后，九线下界分别是 17 和 15，因此极大路径允许经过**四门**。两份证书共覆盖 1,719 个前缀。
* [TwelveFiveDeep.lean](TwelveFiveDeep.lean) 和 [TwelveFive.lean](TwelveFive.lean) 在重量为五的输入层上通过 1,878 个前缀排除所有至多 25 门的网络。十线新界配合删两门规则给出十一线选四至少 22 门。十一线选五至少 23 门。相应的可删门数上限分别是三门和两门。十二线选六由十一线的两个互补情形推出。
* 每个展开前缀核查所有无序线对，反向门通过交换输出并对后缀重标号来覆盖。每次引用都检验经同一置换后的完整像集相等。等长时必须有已证明的子结论，严格较短时用先前下界排除。
* [TightExamples.lean](TightExamples.lean) 依照 [LayerCuts.lean](LayerCuts.lean) 的二值选择条件，对每个网络核验全部 1,024 或 4,096 个输入。三条构造分别取自上述原提交中对应树的前缀，最后比较余下两条仍在变化的线。门序列直接列在源文件中，Lean 复验无需数据文件或搜索程序。

## Replay · 复验

Use Lean 4.24.0 and the core libraries only. Place the files in one directory with the earlier sources indicated below. Start in that directory with a clean build. In PowerShell first run `$env:LEAN_PATH = '.'`. In a POSIX shell run `export LEAN_PATH=.`.

使用 Lean 4.24.0 及其自带库。在干净目录中放入本组文件和下列命令所需的早期源文件。先按上段设置当前目录为 Lean 搜索路径，再逐条执行。

```text
lean -j1 -o LayerCuts.olean LayerCuts.lean
lean -j1 -o RouteBound26.olean RouteBound26.lean
lean -j1 -o PrefixAudit.olean PrefixAudit.lean
lean -j1 -o PathCharges.olean PathCharges.lean
lean -j1 -o PinNine.olean PinNine.lean
lean -j1 -o PinEleven.olean PinEleven.lean
lean -j1 -o GapBounds.olean GapBounds.lean
lean -j1 -o TenFourDeep.olean TenFourDeep.lean
lean -j1 -o TenFour.olean TenFour.lean
lean -j1 -o TwelveFiveDeep.olean TwelveFiveDeep.lean
lean -j1 -o TwelveFive.olean TwelveFive.lean
lean -j1 -o TightExamples.olean TightExamples.lean
lean -j1 -o ThreeLayers.olean ThreeLayers.lean
```

All commands should exit with code 0. Look for the following lines in the last command's output. The named dependencies are standard Lean axioms.

各命令正常退出码为 0。最后一步的输出应包括以下三行，列出的依赖均为 Lean 标准公理。

```text
'ThreeLayers.exactTenFour' depends on axioms: [propext, Classical.choice, Quot.sound]
'ThreeLayers.exactTwelveFive' depends on axioms: [propext, Classical.choice, Quot.sound]
'ThreeLayers.exactTwelveSix' depends on axioms: [propext, Classical.choice, Quot.sound]
```
