# Three more excluded prefixes · 再排除三个前缀

A selector of the six largest values on thirteen wires with at most 29 comparators would imply a 26-comparator completion of one of **60** specific twelve-wire prefixes. There are 24 prefixes at weight six and 36 at weight five. [StageSieve.lean](StageSieve.lean) proves this implication as `StageCharges.necessary60` for arbitrary networks and any six distinct output wires. The prefix is included in the count of 26.

十三线选六若有至多 29 门的成功网络，则剩下的 **60** 个十二线前缀中至少一个可以补成总长 26 门的网络。重量六有 24 项，重量五有 36 项。[StageSieve.lean](StageSieve.lean) 中的 `StageCharges.necessary60` 对任意网络和任意六个互异的指定输出成立。26 门包括前缀。

## Removed cases · 排除的前缀

These three exclusions hold without any premise about the remaining list. The prefix notation is the one in [FRONTIER.md](FRONTIER.md). A completion must take every binary input of the given weight to the same output word.

下列三项均独立排除，证明不需要假设其余前缀不可补全。前缀编码见 [FRONTIER.md](FRONTIER.md)。补全要求把指定重量的全部二值输入变成同一个输出字。

| Weight 重量 | Prefix 前缀 | Theorem in `StageCharges` 定理 |
|---|---|---|
| 6 | `0x188915576745132301` | `exclude86` |
| 5 | `0x698978462445022301` | `exclude91` |
| 5 | `0x577989672545022301` | `exclude107` |

[UnifiedCharges.lean](UnifiedCharges.lean) allows two successive restrictions of the suffix. First fix a varying column in the entire prefix image. Check that a second column **still varies** among the retained rows. The rows obtained by fixing one or two input bits must form a nonempty subset of this first restriction and fix the second column to the opposite bit. Applying the suffix deletion lemma twice saves two gates, even though the bits differ. Each prefix gate that acts as a single permutation on the restricted inputs can also be removed. The total saving contradicts the proved smaller lower bound in each application.

[UnifiedCharges.lean](UnifiedCharges.lean) 允许依次限制后缀。先在完整前缀像集中固定一个变化列，检查另一个列在保留的行中**仍会变化**。将一或两个输入位固定后所得的像集必须非空，包含在第一次限制中，并将第二列固定为相反的值。这样依次使用两次后缀删门引理，即使两次固定的值不同，也可共省两门。前缀中在受限输入上等同于统一置换的每一门也可以删去。每次应用都通过已证明的较小规模下界检验总节省量是否产生矛盾。

[StageEightySix.lean](StageEightySix.lean) checks all 66 unordered next pairs at each of 175 prefixes. Of the 11,550 pair checks, 4,771 are inactive, 1,208 use the extreme path limit, 4,575 use a single common value for the suffix charge, 90 use successive restrictions and 906 reuse a proved child with the same image up to one wire permutation. The other two roots need only the successive restriction rule.

[StageEightySix.lean](StageEightySix.lean) 在 175 个前缀各核验 66 个无序线对。共 11,550 项中，4,771 项不活动，1,208 项使用极值路径上限，4,575 项使用同一值的后缀扣减，90 项使用依次限制，906 项通过统一置换后的像集相等复用已证子结论。其余两个根只需依次限制规则。

## Scope · 范围

`StageCharges.remaining` filters the three entries out of `Frontier.cases12`. The theorem `lower30_of_60` requires a proof of `Closed remaining`, ruling out every suffix within budget for each remaining prefix. This premise is still open. The unconditional bounds in Lean remain **29 to 30**. The [reference computation](https://github.com/alenlili/selection-network-13-6/tree/37eae2cbe7912d122746f21552462bb6fa003a7c) obtains 30 separately. These files require no tree labels, profile tables or external programs.

`StageCharges.remaining` 从 `Frontier.cases12` 中过滤上述三项。要通过 `lower30_of_60` 推出 30 门下界，还需证明 `Closed remaining`，即对每个剩余前缀排除预算内的任意后缀。该前提尚未证明，Lean 内无条件范围仍为 **29 至 30**。原仓库的[独立计算](https://github.com/alenlili/selection-network-13-6/tree/37eae2cbe7912d122746f21552462bb6fa003a7c)给出 30。这里的证明不读树标签、特征表或外部程序。

## Replay · 复验

Use Lean 4.24.0 with its core libraries. First follow [FRONTIER.md](FRONTIER.md) including its dependencies. Keep the same directory and shell with the current directory on `LEAN_PATH`.

使用 Lean 4.24.0 自带库。先按 [FRONTIER.md](FRONTIER.md) 在干净目录编译其全部依赖和所列各文件。保持同一目录和终端，保留当前目录在 `LEAN_PATH` 中。

```text
lean -j1 -o UnifiedCharges.olean UnifiedCharges.lean
lean -j1 -o StageEightySix.olean StageEightySix.lean
lean -j1 -o StageSieve.olean StageSieve.lean
```

Each step exits with status 0. The final command prints the following lines.

每一步正常退出码为 0，末条命令输出如下。

```text
'StageCharges.closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'StageCharges.distinct60' does not depend on any axioms
'StageCharges.necessary60' depends on axioms: [propext, Classical.choice, Quot.sound]
'StageCharges.lower30_of_60' depends on axioms: [propext, Classical.choice, Quot.sound]
```
