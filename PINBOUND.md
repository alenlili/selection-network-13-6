# A lower bound of 29 for six of thirteen · 十三选六至少需要 29 门

[PinThirteen.lean](PinThirteen.lean) proves **29 ≤ U₆(13)**. Together with the 30-gate constructions in [SelectThirteen.lean](SelectThirteen.lean), this gives **29 ≤ U₆(13) ≤ 30** in Lean. The proof covers every ordered sequence of comparators and any six distinct designated outputs. Each gate sends the smaller value to its first wire. Within each output group the order is free.

[PinThirteen.lean](PinThirteen.lean) 证明 **29 ≤ U₆(13)**。结合 [SelectThirteen.lean](SelectThirteen.lean) 的 30 门构造，Lean 已验证 **29 ≤ U₆(13) ≤ 30**。下界允许任意顺序、任意方向的比较器及任意六个互异的指定输出。每门将较小值送往第一条线，两组输出各自的内部顺序不限。

The [reference result](https://github.com/alenlili/selection-network-13-6/tree/37eae2cbe7912d122746f21552462bb6fa003a7c) rules out 29 gates by checking ten trees. **The case of exactly 29 gates remains open in this Lean proof.** These files extend the [26-gate proof](EXTENDED14.md) with independent finite certificates. They read no trees, profile tables or search results at replay time.

[原仓库的计算结论](https://github.com/alenlili/selection-network-13-6/tree/37eae2cbe7912d122746f21552462bb6fa003a7c)使用十棵树排除 29 门。**这里的 Lean 证明尚未排除恰好 29 门。** 这组文件在 [26 门下界](EXTENDED14.md) 的基础上增加独立的有限证书。复验时无需读取树文件、前缀特征表或外部搜索结果。

## Results · 结论

| Lean file 文件 | Theorems 定理 | Result 结论 |
|---|---|---|
| [PinNine.lean](PinNine.lean) | `Order9.nine`, `Routes17.shape`, `Routes17.correct` | U₄(9) = 17 |
| [PinEleven.lean](PinEleven.lean) | `Order11.eleven`, `Routes23.shape`, `Routes23.correct` | U₅(11) = 23 |
| [PinThirteen.lean](PinThirteen.lean) | `Order13.lower29` | U₆(13) ≥ 29 |

The statements use the binary selection predicate in [LayerCuts.lean](LayerCuts.lean). Correct selection on the whole binary cube forces all rows of weight *k* to reach the same row. This necessary condition suffices for lower bounds. The two smaller witnesses are checked on all 512 and 2,048 binary inputs respectively. In each witness every minimum path has exactly two gates and every maximum path has at most three. On nine wires only three gates compare two previously untouched wires. This rules out a shortcut that would assume four such pairs. The budget is essential.

定理采用 [LayerCuts.lean](LayerCuts.lean) 中的二值选择条件。能正确选择所有二进制输入的网络，必把全部恰含 *k* 个 1 的输入送到同一个输出字。这个必要条件足以推出下界。两份小规模构造分别在全部 512 和 2,048 个二进制输入上验证。两者的每条最小值路径都恰好经过两门，最大值路径均至多经过三门。九线构造中，只有三门同时使用两条此前未用过的线。因此不能预设四个这样的配对，也不能脱离门数预算单靠短路径排除网络。

## Proof · 证明

[PathCharges.lean](PathCharges.lean) proves the rules used at every prefix.

1. **Exact images.** Bit *z* of a natural number records membership of binary row *z*. Lean proves the meaning of the initial masks, comparison updates and wire swaps. A reference to another prefix checks equality of the full sets after one common wire permutation. A shorter representative contradicts minimality. For a representative of the same length the proof invokes an earlier theorem.
2. **Fixed inputs.** Fix one or two original inputs before running the prefix. On that restriction a comparator seeing only one order acts as a fixed permutation and can be removed by relabelling. Let *r* be the number already removable and *L* the proved lower bound for the remaining smaller selection problem.
3. **Future removals.** Choose *s* distinct columns that still vary in the full image and are all fixed to the same bit on the restricted image. A gate touching one of them is removable on the restriction. When it touches two, at least one output retains the property. The suffix must therefore supply at least *s* more removable gates. The theorem `PinCuts.feeLower` gives **length ≥ L + r + s**. Both directions of extreme paths give additional quick tests.
4. **Exhaustion.** Each node exhibits a varying column and checks all unordered next pairs. Reversing a comparator is absorbed by swapping its outputs and renaming the suffix. A self-comparison or a gate with only one input order contradicts shortest length. Every other pair requires a proved rejection or a reference. The roots start with no gates. The lower bounds are transported to arbitrary active wire labels and to complemented rows when needed.

[PathCharges.lean](PathCharges.lean) 证明每个前缀所用的规则。

1. **完整像集。** 自然数的第 *z* 位表示二进制字 *z* 是否在集合中。Lean 证明初始位集、比较器更新和线号交换的语义。引用另一前缀时，须经同一个线号置换后完整像集相等。更短的代表与最短性矛盾，等长代表需要引用已证定理。
2. **固定输入。** 在执行前缀之前，固定一个或两个原始输入。若一门在受限输入上只出现一种相对次序，就可把它作为固定置换，通过重编号删去。记前缀中已可删的门数为 *r*，相应小规模问题的已证下界为 *L*。
3. **后缀可删门数。** 选出 *s* 条不同的线，它们在完整像集中仍然变化，在受限像集中都固定为同一个比特。触及其中一条线的门在受限问题中可删。若同时触及两条，输出中至少仍有一条保持该性质。因此后缀至少还要有 *s* 门可删。`PinCuts.feeLower` 给出 **总门数 ≥ L + r + s**。最小值与最大值路径还提供快速排除条件。
4. **穷尽。** 每个节点给出一条仍有变化的线，并检查所有无序线对。比较器反向可通过交换其输出并重编号后缀处理。自比较和只出现一种输入次序的门都与最短性矛盾。其余选择须逐项证明可排除，或给出有效引用。根节点使用空前缀。已得下界可以搬到任意有效线号，必要时还可取补。

| Wires 线数 | Weight 重量 | Budget excluded 排除的门数上限 | Prefixes 前缀 | Equal length 等长引用 | Shorter 较短引用 | Fixed-input tests 固定输入排除 |
|---:|---:|---:|---:|---:|---:|---:|
| 9 | 4 | 16 | 114 | 421 | 2 | 296 |
| 11 | 5 | 22 | 519 | 1,602 | 28 | 834 |
| 13 | 6 | 28 | 1,586 | 4,575 | 0 | 3,560 |

The counts describe the supplied certificate. Other pairs close by the one-order or extreme-path tests. The three new steps take the balanced lower bounds 14, 20 and 26 on 8, 10 and 12 wires to 17, 23 and 29 on the next odd widths. The intermediate even widths use the proved three-gate increment in [RouteBound26.lean](RouteBound26.lean).

表中为本证书的记录数。其余线对由单一次序或极值路径规则排除。三个新步骤分别从 8、10、12 线的平衡选择下界 14、20、26 推到下一奇数线规模的 17、23、29。中间偶数线步骤使用 [RouteBound26.lean](RouteBound26.lean) 中已证明的增加三门规则。

## Replay · 复验

Use Lean **4.24.0** with its bundled library. Copy the seven Lean files below into one empty directory. Set `LEAN_PATH` to the current directory with `export LEAN_PATH=.` in a POSIX shell or `$env:LEAN_PATH='.'` in PowerShell. Run each command in order, stopping on a nonzero exit.

使用 Lean **4.24.0** 自带的标准库。将下列七个 Lean 文件放在同一空目录中。POSIX 终端先执行 `export LEAN_PATH=.`，PowerShell 先执行 `$env:LEAN_PATH='.'`。随后依次运行，任一步退出码非零即停止。

```text
lean -j1 -o LayerCuts.olean LayerCuts.lean
lean -j1 -o RouteBound26.olean RouteBound26.lean
lean -j1 -o PrefixAudit.olean PrefixAudit.lean
lean -j1 -o PathCharges.olean PathCharges.lean
lean -j1 -o PinNine.olean PinNine.lean
lean -j1 -o PinEleven.olean PinEleven.lean
lean -j1 PinThirteen.lean
```

Successful runs exit with code 0. The four new files print 16, 6, 6 and 2 axiom reports. Each uses a subset of `[propext, Classical.choice, Quot.sound]`. The last two lines are shown below. The final check is the longest and may run quietly for many minutes.

成功时每步退出码均为 0。新增四份文件依次打印 16、6、6、2 条公理报告，依赖均在 `[propext, Classical.choice, Quot.sound]` 范围内。最后一步耗时最长，可能连续多分钟没有输出。最后两行如下。

```text
'Order13.certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Order13.lower29' depends on axioms: [propext, Classical.choice, Quot.sound]
```
