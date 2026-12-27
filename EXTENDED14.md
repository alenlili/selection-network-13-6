# A lower bound of 26 and rules for the larger proof · 26 门下界与大证书规则

These files extend [LayerCuts.lean](LayerCuts.lean) in the [13-wire selection model](README.md). They check **26 ≤ U₆(13)** without external computation. Together with [SelectThirteen.lean](SelectThirteen.lean) the unconditional Lean interval is **26 ≤ U₆(13) ≤ 30**. A separate theorem gives explicit sufficient checks for the lower bound of 30. The proofs of all those checks on the published data are still missing.

这两个文件在 [LayerCuts.lean](LayerCuts.lean) 上继续证明[十三线选择问题](README.zh-CN.md)的下界。Lean 独立证明 **26 ≤ U₆(13)**，结合 [SelectThirteen.lean](SelectThirteen.lean) 得到 **26 ≤ U₆(13) ≤ 30**。另有条件定理列出达到下界 30 所需的核查。公开大证书尚未全部转成满足这些条件的证明。

The tree data and the original algorithms are from [commit 37eae2c](https://github.com/alenlili/selection-network-13-6/tree/37eae2cbe7912d122746f21552462bb6fa003a7c). 原始树数据与算法以该提交为准。

## A small unconditional certificate · 独立小证书

[RouteBound26.lean](RouteBound26.lean) contains all the data for the new numerical bound. It does not read the tree files.

1. **Seven wires.** Use the 35 words with three ones. A solution within ten gates could spend at most two gates on any forced extreme path, because either six-wire deletion costs at least eight. Two spent gates on a still varying wire already exceed the budget. The certificate has 18 prefixes and 62 retained transitions. Lean checks the exact sets of rows, every omitted pair, and the common wire permutation for each reference. The proof covers both gate directions. No shortest solution fits. This independently establishes the numerical conclusion of the seven-wire stage using a different certificate.
2. **First repeated wire.** Until a wire is reused, each output depends on at most two inputs. The first gate to reuse a wire therefore depends on at most four. If both bit values are available at least four times, its two incoming wires can be set simultaneously to either bit on the required weight layer. A path has now used two gates and its current wire still varies. It needs a third gate. A network with no repeat cannot collapse the layer.
3. **Deletion and duality.** The proof transports the seven-wire result to either polarity and to arbitrary active wire labels. The three-gate increment uses a lower bound in **both** deletion directions. Between these steps the first-gate argument in `LayerCuts` adds two. The full chain is shown below. The final theorem `LiftSeven.lower26` allows any six distinct designated output wires.

[RouteBound26.lean](RouteBound26.lean) 自带数值下界所需的全部证书，不读取树文件。

1. **七线基础情形。** 取恰有三个 1 的 35 个字。删去任意极值路径后，两个方向的六线问题都至少需要八门。在十门预算下，每条极值路径至多消耗两门。若已用两门而所在线仍变化，就必然超出预算。小证书含 18 个前缀和 62 条保留转移。Lean 核查每组完整行、所有省略线对及每次引用所用的统一线号置换，并覆盖比较器的两种方向。由此独立证明七线选三至少需要十一门，使用的证书与公开树不同。
2. **首次重复用线。** 重复之前每条输出至多依赖两个输入。首次重复用线的一门至多涉及四个原始输入。当 0 和 1 各至少有四个时，可以在该重量层内让两条入线同时为 0 或同时为 1。此时有一条极值路径已经过两门，所在线仍会变化，因而至少还要一门。全程没有重复用线的网络无法把整层压到一个字。
3. **删除与对偶。** 将七线结论转移到任意有效线号和两种极性。增加三门的步骤同时需要两个删除方向的下界。其余步骤沿用首门迫使增加两门的论证。`LiftSeven.lower26` 允许任意六条不同的指定输出线。

| Wires 线数 | Number selected 选取数 | Lower bound 门数下界 |
|---:|:---|---:|
| 7 | 3, 4 | 11 |
| 8 | 4 | 14 |
| 9 | 4, 5 | 16 |
| 10 | 5 | 19 |
| 11 | 5, 6 | 21 |
| 12 | 6 | 24 |
| 13 | 6 | 26 |

## What would certify 30 · 下界 30 的核查条件

[PrefixAudit.lean](PrefixAudit.lean) proves soundness of a proof system for postorder certificates. It works in a common wire space. Removed wires are constant padding. A profile records depth, the number of distinct rows and their column sums up to relabelling. A table may safely overestimate the profiles that occur.

* `Checked` requires a justification for every useful pair. A child can terminate at the budget, be expanded or pruned, or use an earlier proof. A live child forces a live parent. A strictly shorter prefix can eliminate a candidate by minimality. At equal lengths, transferring a live label requires equivalence of entire row sets under a single wire bijection. `move` transfers the profiles at **all subsequent depths**.
* `absent` tests a projected profile against a table from a proved smaller stage. It filters by the original input bit. `frozen` handles a varying column that becomes constant in a tight deletion. `polarity` handles duality and constant padding. `Ledger` only admits previously justified stages and the proved base family.
* `merged` proves that taking the union of original input flags when words coalesce preserves their meaning. `filtered` identifies the resulting distinct rows for each fixed input. `saved_iff` proves the equivalence of the abstract membership test and a lookup using sorted counts for canonical tables. `lookup` removes the forced column, complements counts in the dual case and includes the known constant again as padding. `missingProfile` turns a failed lookup into an exclusion under the budget and earlier-stage conditions.
* `lower30_of_three` reduces the remaining 13-wire check to the three two-gate prefixes in the published tree. It requires `Ledger D` and `Reject D U` for each of `[(0,1),(0,2)]`, `[(0,1),(1,2)]` and `[(0,1),(2,3)]` at budget 29. These are inductive derivations made from local checks. No lower-bound claim is an input to the rules.

The file supplies the rule proofs. It does not parse the published bytes, produce those remaining derivations, or verify the C++ executables. The numerical lower bound of 14 on eight wires does not supply the eight-wire optimum-profile table. For the full computational result see the [original replay instructions](README.md#run-the-checks).

[PrefixAudit.lean](PrefixAudit.lean) 证明了一套按子节点先于父节点核查的证书规则。所有阶段放在同一线号空间，删掉的线作为常量保留。特征由深度、不同字数、允许统一重编号的各列计数组成。特征表可以保守地多收一些记录。

* `Checked` 要求每个有用线对都有依据。子节点可以在预算处终止、继续展开、被规则排除或引用先前证明。活子节点要求父节点为活。严格更短的前缀可由最短性排除候选。等长引用需对整个字集使用同一个线号双射。`move` 证明后续各深度的特征都可以随之转移。
* `absent` 在已证小阶段的表中检查投影特征是否缺失，筛选依据是原始输入位。`frozen` 处理删除预算取紧时，原先变化的列在投影中变为常量的情况。`polarity` 处理对偶和常量补位。`Ledger` 只可使用先前已核查的阶段和已证明的基础情形。
* `merged` 证明多个字合并时按位取并能保留原始输入信息。`filtered` 证明按标记过滤得到准确的投影字集。`saved_iff` 将规范表的抽象成员条件等价为对排序列计数的查询。`lookup` 删除极值路径列，在对偶情形取补计数，并把已知常量作为补位计入统一线数。`missingProfile` 证明在预算和前序阶段条件满足时，查表缺失可以排除分支。
* `lower30_of_three` 将十三线的剩余检查归约到公开树中的三个两门前缀。仍需给出 `Ledger D` 和预算 29 下 `[(0,1),(0,2)]`、`[(0,1),(1,2)]`、`[(0,1),(2,3)]` 各自的 `Reject D U`。这些都是由局部检查构成的归纳证明，规则没有把待证下界直接当成前提。

此文件给出规则证明，未解析原始树字节、生成所有剩余实例或验证 C++ 实现。八线选四的数值下界 14 也不能替代八线最优前缀特征表。完整计算结果可按[原仓库复验步骤](README.md#run-the-checks)核对。

## Replay · 复验

Use Lean 4.24.0 with the bundled `Std`. Put the unmodified `LayerCuts.lean` and these two new Lean files together in a clean directory. On POSIX shells run `export LEAN_PATH=.` first. In PowerShell run `$env:LEAN_PATH='.'` instead.

使用 Lean 4.24.0 和自带的 `Std`。把原有的 `LayerCuts.lean` 和两个新增 Lean 文件放在同一空目录，在此目录下设置搜索路径。POSIX shell 使用 `export LEAN_PATH=.`，PowerShell 使用 `$env:LEAN_PATH='.'`。

```sh
lean -j1 -o LayerCuts.olean LayerCuts.lean
lean -j1 -o RouteBound26.olean RouteBound26.lean
lean -j1 PrefixAudit.lean
```

All three should exit with status 0. The first command prints the `LayerCuts` lines in [FORMAL.md](FORMAL.md). The two additions print the following lines. 三条命令的正常退出码均为 0。首条命令输出 [FORMAL.md](FORMAL.md) 中的 `LayerCuts` 各行，新增两条命令的输出如下。

```text
'PathBounds.three' depends on axioms: [propext, Classical.choice, Quot.sound]
'SevenAudit.close' depends on axioms: [propext, Classical.choice, Quot.sound]
'SevenAudit.transfer' depends on axioms: [propext, Quot.sound]
'SevenAudit.lowerSeven' depends on axioms: [propext, Classical.choice, Quot.sound]
'LiftSeven.restrictRun' depends on axioms: [propext, Classical.choice, Quot.sound]
'LiftSeven.base' depends on axioms: [propext, Classical.choice, Quot.sound]
'LiftSeven.lower26' depends on axioms: [propext, Classical.choice, Quot.sound]
'TreeSound.idle' depends on axioms: [propext, Classical.choice, Quot.sound]
'TreeSound.move' depends on axioms: [propext, Classical.choice, Quot.sound]
'TreeSound.branch' depends on axioms: [propext, Classical.choice, Quot.sound]
'TreeSound.parentRoot' depends on axioms: [propext, Classical.choice, Quot.sound]
'TreeSound.relabel' depends on axioms: [propext, Classical.choice, Quot.sound]
'TreeSound.reversePair' depends on axioms: [propext, Quot.sound]
'TreeSound.checkedSound' depends on axioms: [propext, Classical.choice, Quot.sound]
'TreeSound.polarity' depends on axioms: [propext, Classical.choice, Quot.sound]
'TreeSound.seed' depends on axioms: [propext, Classical.choice, Quot.sound]
'TreeSound.ledgerSound' depends on axioms: [propext, Classical.choice, Quot.sound]
'TreeSound.lower30_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound]
'TreeSound.threePrefixes' depends on axioms: [propext, Classical.choice, Quot.sound]
'TreeSound.lower30_of_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'TreeSound.sortSpec' depends on axioms: [propext, Quot.sound]
'TreeSound.saved_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'TreeSound.dualTable' depends on axioms: [propext, Quot.sound]
'TreeSound.initial' depends on axioms: [propext, Quot.sound]
'TreeSound.merged' depends on axioms: [propext, Quot.sound]
'TreeSound.filtered' depends on axioms: [propext]
'TreeSound.lookup' depends on axioms: [propext, Classical.choice, Quot.sound]
'TreeSound.missingProfile' depends on axioms: [propext, Classical.choice, Quot.sound]
```
