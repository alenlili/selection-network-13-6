# A necessary condition at 29 gates · 29 门解的必要条件

**Every solution with at most 29 gates for six of thirteen would give a completion of at least one of 63 explicit twelve-wire prefixes.** The completion must have total length 26, including the prefix. This is the theorem `Frontier.necessary` in [ConcreteFrontier.lean](ConcreteFrontier.lean). It quantifies over all comparator sequences and every choice of six distinct output wires.

**十三线选六若存在至多 29 门的解，则列出的 63 个十二线前缀中至少一个可补成总长恰为 26 门的网络。** 总长包括前缀。[ConcreteFrontier.lean](ConcreteFrontier.lean) 中的 `Frontier.necessary` 对任意比较器序列及任意六个互异的指定输出成立。

## What is left · 剩余条件

[ConcreteFrontier.lean](ConcreteFrontier.lean) contains the literal list `cases12` and proves it has 63 distinct entries. A pair consists of a weight flag and a prefix integer. False denotes six ones and true denotes five. Read the integer one byte at a time, least significant byte first. In each byte the high nibble is the wire receiving the minimum and the low nibble receives the maximum. Wires start at zero. Thus `(false, 0x201)` denotes weight six with gates (0,1) and (0,2), in that order.

[ConcreteFrontier.lean](ConcreteFrontier.lean) 中的 `cases12` 直接列出 63 项，Lean 已证明它们互异。每项给出重量标志和前缀整数。false 表示六个 1，共 25 项。true 表示五个 1，共 38 项。整数从低字节向高字节依次解码。每个字节的高四位表示接收较小值的线，低四位表示接收较大值的线。线号从零开始。例如 `(false, 0x201)` 表示重量为六，依次使用 (0,1)、(0,2) 两门。

A `Completion` appends any suffix on twelve wires that maps all binary rows of the indicated weight to a single output row. Its total length is 26. The smaller lower bounds in [TIGHTLAYERS.md](TIGHTLAYERS.md) justify equality here. The output pattern need not be specified. To obtain 30 by this route, it remains to rule out **each** such completion. The theorem `Frontier.reduced` takes those exclusions as explicit premises in `Remaining`. These files do not prove that premise or the completeness of the reference profile tables. The unconditional lower and upper bounds for six of thirteen remain **29 and 30**. The [reference result](https://github.com/alenlili/selection-network-13-6/tree/37eae2cbe7912d122746f21552462bb6fa003a7c) resolves the last case with a separate computation.

`Completion` 允许添加任意十二线后缀，要求指定重量的全部二值输入最后变为同一个输出字，无须预定该字。总长度恰为 26，这一点由[三个小规模精确界](TIGHTLAYERS.md)保证。要按此路线推出 30 门下界，仍须**逐项排除**这些补全。`Frontier.reduced` 将这些排除条件显式列入 `Remaining`。这批文件尚未证明该前提，也未证明原特征表的完备性。此处十三线选六的无条件下界和上界仍分别是 **29 和 30**。[原仓库](https://github.com/alenlili/selection-network-13-6/tree/37eae2cbe7912d122746f21552462bb6fa003a7c)使用另外的计算处理最后一种情况。

## Proof mechanism · 证明方法

1. [LayerEmbedding.lean](LayerEmbedding.lean) pads twelve-wire inputs with one fixed bit. On the balanced layer it can complement the other bits and reverse each comparison. A shortest suffix never needs to touch the fixed column. Restriction to the other twelve labels preserves its action there.
2. The full image after such a prefix, optional extra gates and one wire permutation must be a nonempty subset of the actual thirteen-wire prefix image. On the restricted image the proved suffix charge applies to any listed mixed columns frozen to the same bit. The check accounts for all extra gates and for the difference of three between the budgets. Row counts alone cannot justify this step.
3. [ConcreteRules.lean](ConcreteRules.lean) verifies the fixed-input costs on twelve wires. [FrontierCases.lean](FrontierCases.lean) first lists 85 exclusions as premises and supplies 18 others by direct cost tests. The remaining certificate checks the full branching from the empty thirteen-wire prefix. There are 481 internal nodes and 5,870 referenced terminal cases, including 4,186 uses of the embedding. An equal-length link needs a proved child. A shorter link contradicts the established lower bound. The code requires no external data or profile table.
4. [SmallExclusions.lean](SmallExclusions.lean) discharges two of the 85 cases without premises by checking 4 and 293 nodes. [ConcreteFrontier.lean](ConcreteFrontier.lean) supplies another 20 from members of the final list. Each transfer appends zero, one or two gates and uses a common permutation to check full image inclusion and length. Every reference goes directly to a retained case. This leaves 25 prefixes for six of twelve and 38 for five of twelve. No minimality claim is made about this list.

1. [LayerEmbedding.lean](LayerEmbedding.lean) 在十二线输入上补一个固定比特。在平衡层还可对其他位取反并反向比较。最短后缀无需碰固定列，因而可以限制到其余十二个标签。
2. 先运行补位后的前缀，允许再接若干门并作一次统一置换。所得完整像集必须非空且包含于实际十三线前缀的像集。在受限像集中冻结为同一比特的变化列可以应用已证明的后缀计数定理。核查包括所有附加门和两个预算相差的三门。只知道行数不足以推出这一结论。
3. [ConcreteRules.lean](ConcreteRules.lean) 核验十二线固定输入的费用上限。[FrontierCases.lean](FrontierCases.lean) 先列出 85 项前提，另外用费用规则直接排除 18 项。后续证书从空前缀开始核验十三线的全部分支，共 481 个内部节点、5,870 个被引用的末端，其中 4,186 个应用补位规则。等长引用必须有已证子结论，严格较短的引用与已有下界矛盾。复验不读外部数据或特征表。
4. [SmallExclusions.lean](SmallExclusions.lean) 用 4 个和 293 个节点无条件解决其中两项。[ConcreteFrontier.lean](ConcreteFrontier.lean) 再用最终清单内的前缀推导 20 项。每次添加零到两门，经统一置换核查完整像集包含关系及长度。所有引用都直接指向保留项。余下十二线选六 25 项、选五 38 项，没有假设该清单已达最小规模。

## Replay · 复验

Use Lean 4.24.0 with its core libraries. Run the commands in [TIGHTLAYERS.md](TIGHTLAYERS.md) first, in the same directory and shell, including the `LEAN_PATH` setting. Then run the following commands in order.

使用 Lean 4.24.0 自带库。先按 [TIGHTLAYERS.md](TIGHTLAYERS.md) 在同一空目录、同一终端中完成搜索路径设置和全部依赖的编译，再按顺序执行下列命令。

```text
lean -j1 -o LayerEmbedding.olean LayerEmbedding.lean
lean -j1 -o ConcreteRules.olean ConcreteRules.lean
lean -j1 -o SmallExclusions.olean SmallExclusions.lean
lean -j1 -o FrontierCases.olean FrontierCases.lean
lean -j1 -o FrontierImages.olean FrontierImages.lean
lean -j1 -o FrontierFees.olean FrontierFees.lean
lean -j1 -o FrontierLinksA.olean FrontierLinksA.lean
lean -j1 -o FrontierLinksB.olean FrontierLinksB.lean
lean -j1 -o FrontierLinksC.olean FrontierLinksC.lean
lean -j1 -o ThirteenReduction.olean ThirteenReduction.lean
lean -j1 -o ConcreteFrontier.olean ConcreteFrontier.lean
```

Expect exit status 0 at each step. The final output includes the lines below. Both the necessity theorem and the conditional implication are checked in the kernel.

每一步正常退出码为 0。最后一步会输出下列内容。必要条件定理与带前提的推论都经过内核复验。

```text
'Frontier.reduced' depends on axioms: [propext, Classical.choice, Quot.sound]
'Frontier.necessary' depends on axioms: [propext, Classical.choice, Quot.sound]
```
