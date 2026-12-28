# One more balanced exclusion · 又一个平衡层排除

The twelve-wire prefix `0x4668785641132301` has **no completion within 26 total comparisons** on inputs with six ones. The theorem `JointLayer.exclude68` checks all suffixes and imposes no output pattern. The first comparison is the least significant byte, with the minimum sent to the wire in the high nibble. See [FRONTIER.md](FRONTIER.md) for the full encoding.

十二线前缀 `0x4668785641132301` 在六个 1 的输入层上**不存在总长至多 26 门的成功补全**。`JointLayer.exclude68` 不预定输出字，对一切后缀成立。第一门是最低字节，较小值送到高四位指定的线，编码规则见 [FRONTIER.md](FRONTIER.md)。

The proof uses the full row images and relies on the previous balanced modules for shared child proofs. The new files contain 1,303 prefix declarations, including 937 complete branches with 61,842 pair checks. The others use a proved restriction or transfer. No external computation or table is assumed by Lean.

证明使用全部实际输入行的像集，部分子证明直接引用先前的平衡层模块。新增 1,303 个前缀声明，其中 937 个展开全部分支，共核查 61,842 个线对。其他声明通过已证的输入限制或转用规则排除。Lean 不要求外部计算或表格假设。

## What remains · 剩余条件

`JointLayer.necessary58` proves that a selector of six of thirteen with at most 29 comparisons and any six distinct output wires would require at least one completion from a list of **58** entries. Of these, 22 have weight six and 36 have weight five. The total length must be 26, including the prefix. The implication `lower30_of_58` still requires all 58 exclusions. The unconditional bounds in Lean remain 29 and 30. The [reference computation](https://github.com/alenlili/selection-network-13-6/tree/37eae2cbe7912d122746f21552462bb6fa003a7c) treats the final gap separately.

`JointLayer.necessary58` 证明，任意指定六个互异输出的十三线选六网络若在至多 29 门内成功，则剩下的 **58** 项里至少一项可以补成总长恰为 26 门的网络。总长包括前缀。重量六有 22 项，重量五有 36 项。要由 `lower30_of_58` 推出 30 门下界，仍须证明这 58 项均不能补全。Lean 的无条件范围仍为 29 至 30。[原计算](https://github.com/alenlili/selection-network-13-6/tree/37eae2cbe7912d122746f21552462bb6fa003a7c) 另外解决了最后一门。

## Replay · 复验

Use Lean 4.24.0 with its core libraries. From a clean directory first run the commands in [BALANCED59.md](BALANCED59.md) and its dependencies. Keep that directory on `LEAN_PATH` in the same shell. Then run the following commands.

使用 Lean 4.24.0 自带库。在干净目录先按 [BALANCED59.md](BALANCED59.md) 复验此前全部依赖。在同一终端保留当前目录在 `LEAN_PATH` 中，再执行下列命令。

```text
lean -j1 -o TwelveB1.olean TwelveB1.lean
lean -j1 -o TwelveB2.olean TwelveB2.lean
lean -j1 -o TwelveB3.olean TwelveB3.lean
lean -j1 -o TwelveB4.olean TwelveB4.lean
lean -j1 -o JointSieve58.olean JointSieve58.lean
```

Each step exits with status 0. The final two steps print these lines.

各步退出码均为 0，末两步的输出如下。

```text
'JointLayer.exclude68' depends on axioms: [propext, Classical.choice, Quot.sound]
'JointLayer.closed58' depends on axioms: [propext, Classical.choice, Quot.sound]
'JointLayer.distinct58' does not depend on any axioms
'JointLayer.necessary58' depends on axioms: [propext, Classical.choice, Quot.sound]
'JointLayer.lower30_of_58' depends on axioms: [propext, Classical.choice, Quot.sound]
```
