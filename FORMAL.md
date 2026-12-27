# Kernel-checked bounds for six of thirteen · 十三选六的形式化界

The two independent Lean files establish **22 ≤ U₆(13) ≤ 30**. They also prove several rules used by the larger certificate. The [reference repository](https://github.com/alenlili/selection-network-13-6/tree/37eae2cbe7912d122746f21552462bb6fa003a7c) obtains the exact lower bound 30 by checking ten trees. The Lean results do **not** certify that exhaustive search.

两个独立的 Lean 文件证明 **22 ≤ U₆(13) ≤ 30**，并验证大证书中的若干推理规则。[参考版本](https://github.com/alenlili/selection-network-13-6/tree/37eae2cbe7912d122746f21552462bb6fa003a7c)给出的精确下界 30 依赖十棵树的完整核查。Lean 证明尚未覆盖那次穷尽搜索。

## Two upper bounds in the same model · 两份上界构造

[SelectThirteen.lean](SelectThirteen.lean) uses the exact comparator order from [D9](top6_of_13_L30D9.json) and [D10](top6_of_13_L30D10.json). See [SNpy-LICENSE.txt](SNpy-LICENSE.txt) for the source notice. Each gate sends the smaller value to its first endpoint. The output group is wires 7–12, with no internal sorting requirement.

* `shapes` checks 30 gates per network and distinct endpoints per gate. The names refer to the source files. Depth is outside the theorem.
* `coverage` proves that recursively constructed truth-table columns represent every binary input. `allBits` uses bitwise AND and OR on those columns, proving the selected group dominates the rejected group on all 8,192 inputs per network. Lean checks the bitwise identities and their pointwise interpretation.
* `preserves` gives mutually inverse wire maps, preserving multiplicities. `threshold` proves that a threshold commutes with the network. Taking each rejected value as threshold gives `selectors` for any decidable total preorder, including ties.

[SelectThirteen.lean](SelectThirteen.lean) 逐门采用 D9、D10 两个 JSON 的原始顺序，小值送往第一个端点，输出取 7 至 12 号线，组内无需排序。来源许可见 [SNpy-LICENSE.txt](SNpy-LICENSE.txt)。

* `shapes` 核查每份网络恰好 30 门、每门端点不同。名称沿用源文件，深度未形式化。
* `coverage` 证明递归构造的真值表列覆盖全部二值输入。`allBits` 用列上的按位与、按位或和逐位语义，证明两份网络各自对全部 8,192 个输入都满足输出组支配未选组。
* `preserves` 给出互逆的线号映射，保留重数。`threshold` 证明阈值化与网络执行可交换。取每个未选值为阈值，`selectors` 即得到任意可判定全预序上的结论，包括相等值。

## A numerical lower bound and certificate rules · 数值下界与证书规则

[LayerCuts.lean](LayerCuts.lean) works with binary rows on arbitrary wire types. Endpoints are ordered, so both orientations are allowed. `lower22` quantifies over every network on 13 wires and every list of six distinct designated outputs. Success on all binary inputs is necessary for general selection. The proof uses no tree data.

| Lean result | Content |
|---|---|
| `singleton` | Any selector collapses the layer with exactly k ones to one word. |
| `rowCut`, `columnCut` | A suffix of r gates that collapses a set can start with at most 2ʳ distinct words and 2r varying wires. |
| `reuse`, `shorter` | A single wire bijection transferring whole rows transfers the suffix. A shorter such prefix gives a shorter solution. Column counts alone do not meet the hypothesis. |
| `usefulInShortest`, `reverseGate` | Every gate in a shortest collapsing network sees both unequal bit patterns. Reversing a gate permits a suffix of the same length after relabelling. |
| `bypass`, `deleteSplit` | Following an input fixed to 0 or 1 removes its path gates. The smaller network leaves the deleted wire idle. A common relabelling describes the projected prefix for all rows. The filter tests the **original** input bit. |
| `costCut`, `tightProjection` | Given a smaller bound L, a path is charged for every gate touched plus one further gate if its current column varies. At budget L+r, a charge of r forces a projected prefix in an optimum of length L. |
| `raiseBound`, `threeStep`, `lower22` | The first gate and a varying extreme output force two charges. Repeated deletion gives the unconditional bound 22. The three-selection increment is also proved for an arbitrary preceding bound. |

The numerical proof starts at two active wires with one high bit. It adds one gate to reach (3,2), then two per step through (9,2), (10,3), (11,4), (12,5) and (13,6). Each step proves that all required weight patterns survive on the remaining active wires. The idle wires cannot be reused.

[LayerCuts.lean](LayerCuts.lean) 对任意线号类型上的二值行建模，允许比较器的两种朝向。`lower22` 量化任意 13 线网络及任意六条互不重复的指定输出线。一般选择器必须在全部二值输入上成功。该证明无需读取证书树。

* `singleton` 证明选择器必须把恰有 k 个 1 的整层压到同一字。`rowCut` 和 `columnCut` 证明剩 r 门时至多有 2ʳ 个不同字、2r 条变化线。
* `reuse` 和 `shorter` 证明在统一线号双射下转移整组字即可复用后缀，更短的同类前缀可缩短解。仅有列计数一致不足以使用这条规则。
* `usefulInShortest` 和 `reverseGate` 证明最短压缩网络中的每门都要见到两种不等位序。反转门的朝向后可对后缀重编号，保持门数。
* `bypass` 和 `deleteSplit` 证明固定原输入位为 0 或 1 后可以删去极值路径经过的门，所删线保持闲置。所有行共用同一重编号。投影按**原始输入位**筛选。
* `costCut` 和 `tightProjection` 以较小问题的下界 L 为前提。当前路径列仍变化时，除已经过的门外至少再计一门。预算为 L+r 且已迫使路径消耗 r 门时，投影前缀必须出现在某个长度 L 的最优解中。
* `raiseBound`、`threeStep` 和 `lower22` 给出首门及其变化极值输出所迫使的门数。从两线选一开始，加一门到三线选二，再逐步加两门至九线选二、十线选三、十一线选四、十二线选五和十三线选六，得到无条件下界 22。每步都证明余下有效线覆盖所需重量层，闲置线不能重新参与比较。

### Boundary of the certificate proof · 证书覆盖边界

The original bound 30 still depends on the [executable checks](README.md#run-the-checks). These Lean files do not parse the ten trees, certify the stored profiles, prove that every omitted branch is discharged, or verify the live/dead labels and reader implementations. In particular, the final 343-node tree relies on earlier stages. No claim of optimal depth is made.

原仓库的下界 30 仍依赖[可执行核查](README.md#run-the-checks)。Lean 文件未解析十棵树、认证实际存储的特征表、证明所有省略分支均已排除，或验证活死标签及读取器实现。最后一棵树的 343 个节点仍依赖前序各阶段。未主张深度最优。

## Replay · 复验

Use Lean 4.24.0 with its bundled `Std` at the repository root. The files are self-contained and can be checked in either order. 在仓库根目录使用 Lean 4.24.0 及其自带的 `Std`，两个文件可分别复验。

```sh
lean -j1 SelectThirteen.lean
lean -j1 LayerCuts.lean
```

Both commands should exit with status 0. Expected output in the order shown follows. 两条命令的正常退出码均为 0，依次输出如下。

```text
'Select13.coverage' depends on axioms: [propext, Classical.choice, Quot.sound]
'Select13.shapes' depends on axioms: [propext]
'Select13.allBits' depends on axioms: [propext, Classical.choice, Quot.sound]
'Select13.threshold' depends on axioms: [propext, Quot.sound]
'Select13.preserves' depends on axioms: [propext]
'Select13.selectors' depends on axioms: [propext, Classical.choice, Quot.sound]
'LayerCuts.singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
'LayerCuts.rowCut' depends on axioms: [propext, Classical.choice, Quot.sound]
'LayerCuts.columnCut' depends on axioms: [propext, Classical.choice, Quot.sound]
'LayerCuts.reuse' depends on axioms: [propext, Quot.sound]
'LayerCuts.shorter' depends on axioms: [propext, Quot.sound]
'LayerCuts.usefulInShortest' depends on axioms: [propext, Classical.choice, Quot.sound]
'LayerCuts.reverseGate' depends on axioms: [propext, Quot.sound]
'LayerCuts.bypass' depends on axioms: [propext, Quot.sound]
'LayerCuts.deleteSplit' depends on axioms: [propext, Quot.sound]
'LayerCuts.costCut' depends on axioms: [propext, Classical.choice, Quot.sound]
'LayerCuts.tightProjection' depends on axioms: [propext, Classical.choice, Quot.sound]
'LayerCuts.raiseBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LayerCuts.threeStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'LayerCuts.lower22' depends on axioms: [propext, Classical.choice, Quot.sound]
```
