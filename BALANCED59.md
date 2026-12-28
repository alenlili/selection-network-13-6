# Balanced twelve-wire exclusions · 十二线平衡层排除

**59** of the 60 entries in [STAGED.md](STAGED.md) remain. For any selector of the six largest values on thirteen wires, with six distinct output wires and at most 29 comparisons, `JointLayer.necessary59` would give a completion of one of these 59 prefixes. There are 23 with six ones and 36 with five ones. The completion length is exactly 26, including its prefix.

[STAGED.md](STAGED.md) 的 60 个前缀还剩 **59** 项。任意十三线选六的正确网络若有六个互异的指定输出且至多使用 29 门，则 `JointLayer.necessary59` 保证所余前缀中至少有一项可以补全。重量六剩 23 项，重量五剩 36 项。补全后总长恰为 26 门，包括前缀本身。

## Unconditional exclusions · 无条件排除

In each row, no suffix can collapse all weight-six inputs on twelve wires to one output word within 26 total comparisons. Codes follow [FRONTIER.md](FRONTIER.md), with the first comparison in the least significant byte.

下表每个十二线前缀在 26 门总预算内都不能把重量六的全部输入压成同一个输出字。编码沿用 [FRONTIER.md](FRONTIER.md)，第一次比较放在最低字节。

| Prefix 前缀 | Theorem in `JointLayer` 定理 |
|---|---|
| `0x4668785624022301` | `exclude75` |

* [ChargeStep.lean](ChargeStep.lean) permits an excluded prefix to be one comparison longer if its entire image, after a single wire permutation, is nonempty, is contained in the current image and fixes one previously varying column. Any successful suffix on the larger image could then be shortened by one on the subset. This argument needs only one such witness.
* [MirrorLayer.lean](MirrorLayer.lean) complements all twelve bits and reverses every comparison. This preserves weight six and allows one proof to be reused on the complemented image.
* [LayerReplay.lean](LayerReplay.lean) checks constants for the input layers and masks and proves that the specialized tests imply the original node rule. It has no external inputs.
* The certificate contains 1,956 prefix declarations. Of these, 1,413 check all 66 unordered pairs, giving 93,258 pair checks. The others use a proved smaller case, an input restriction or a suffix deletion. The roots use 1,883 declarations transitively. The other 73 intermediate results are also kernel checked. Image reuse requires actual row equality or inclusion under a common permutation.

* [ChargeStep.lean](ChargeStep.lean) 允许被引用的前缀多一门。此时它的完整像集经同一线置换后必须非空、包含在当前像集中，并将原来变化的一列固定。当前像集若有成功后缀，在这个子集上便可至少删去一门。有一条这样的见证即可得出矛盾。
* [MirrorLayer.lean](MirrorLayer.lean) 把十二位全部取补并反转每次比较的方向。重量六保持不变，故可以复用补集上的证明。
* [LayerReplay.lean](LayerReplay.lean) 核验输入层与位掩码常量，证明通过专用检查就能使用原来的通用节点定理。复验不读外部数据。
* 证书有 1,956 个前缀声明。其中 1,413 个逐一核查全部 66 个无序线对，共 93,258 次。其他声明使用已证子结论、输入限制或后缀删门规则。根结论直接或间接使用 1,883 个声明，其余 73 个中间结果也均通过内核。复用像集必须验证统一置换下的实际逐行相等或包含。

## Remaining obligation · 仍待证明

The implication `JointLayer.lower30_of_59` requires `StageCharges.Closed JointLayer.remaining59`. It does not prove that premise. The unconditional Lean bounds for six of thirteen are still 29 and 30. The [reference result](https://github.com/alenlili/selection-network-13-6/tree/37eae2cbe7912d122746f21552462bb6fa003a7c) uses a separate computation. The proofs here use no completeness assumption about its profile tables.

`JointLayer.lower30_of_59` 还要求证明 `StageCharges.Closed JointLayer.remaining59`，即排除剩下的所有前缀。这里尚未解决该前提，十三线选六的无条件 Lean 下界与上界仍是 29 和 30。[原仓库](https://github.com/alenlili/selection-network-13-6/tree/37eae2cbe7912d122746f21552462bb6fa003a7c) 另有独立计算。这里的证明没有假设原特征表完备。

## Replay · 复验

Use Lean 4.24.0 and its core libraries. First follow [STAGED.md](STAGED.md) with all its dependencies. Keep the same shell and directory with the current directory on `LEAN_PATH`. Run these commands in order.

使用 Lean 4.24.0 及其自带库。先按 [STAGED.md](STAGED.md) 在干净目录内复验全部依赖。保持同一终端和目录，保留当前目录在 `LEAN_PATH` 中，依次执行下列命令。

```text
lean -j1 -o ChargeStep.olean ChargeStep.lean
lean -j1 -o LayerReplay.olean LayerReplay.lean
lean -j1 -o MirrorLayer.olean MirrorLayer.lean
lean -j1 -o LayerA1.olean LayerA1.lean
lean -j1 -o TwelveA1.olean TwelveA1.lean
lean -j1 -o TwelveA2.olean TwelveA2.lean
lean -j1 -o TwelveA3.olean TwelveA3.lean
lean -j1 -o TwelveA4.olean TwelveA4.lean
lean -j1 -o TwelveA5.olean TwelveA5.lean
lean -j1 -o JointSieve59.olean JointSieve59.lean
```

Expect status 0 for every step and these final lines.

各步退出码均为 0，最后一步输出如下。

```text
'JointLayer.closed59' depends on axioms: [propext, Classical.choice, Quot.sound]
'JointLayer.distinct59' does not depend on any axioms
'JointLayer.necessary59' depends on axioms: [propext, Classical.choice, Quot.sound]
'JointLayer.lower30_of_59' depends on axioms: [propext, Classical.choice, Quot.sound]
```
