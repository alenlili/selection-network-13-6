# Size and structure of unordered selection networks up to sixteen inputs

[中文说明](README.zh-CN.md) · [English paper](bounds-en.pdf) · [中文论文](bounds-zh.pdf) · [English TeX](bounds-en.tex) · [中文 TeX](bounds-zh.tex) · [Checksums](SHA256SUMS.txt)

[Download the complete supplement](https://raw.githubusercontent.com/alenlili/selection-network-13-6/main/selection-bounds/selection-bounds.zip) · [Project and earlier proofs](https://github.com/alenlili/selection-network-13-6)

Selecting seven of fifteen costs **exactly 37 comparators**. A selector sends the largest $k$ of $n$ inputs to designated outputs in any order. Gate `i:j` sends the smaller key to `i`. Only the number of gates counts. In the five tables below the top group is 0 through $k-1$ and one line of gates is one layer.

| $(n,k)$ | Previous interval | Current interval | Witness | Depth in the comparison data |
|---|---:|---:|---|---:|
| 15, 6 | 35–37 | **36–37** | [37 gates at depth 9](upper/u15_6.txt) | 11 |
| 15, 7 | 36–37 | **37** | [37 gates at depth 12](upper/u15_7.txt) | 14 |
| 16, 6 | 38–40 | **39–40** | [40 gates at depth 9](upper/u16_6.txt) | 12 |
| 16, 7 | 38–41 | **40–41** | [41 gates at depth 11](upper/u16_7.txt) | 13 |
| 16, 8 | 39–42 | **40–42** | [42 gates at depth 11](upper/u16_8.txt) | 14 |

The baseline combines the three-comparator recurrence in [Oliveira v2, Corollary 2](https://arxiv.org/pdf/2612.27521v2) with the previously proved 30 for six of thirteen and 33 for both six and seven of fourteen. The article's Table 1 alone has weaker lower bounds of 34 and 35 for the two fifteen-wire tasks. The last column uses the shallowest equal-cost tables in the pinned [SNpy snapshot](https://github.com/mvsoliveira/SNpy/tree/766ee09b7db39078ef8397dd09eb18767256358c/selection-paper/networks/one-sided), taking duals where necessary. The five costs were already attainable. None of these depth comparisons establishes minimum depth.

## Reading the results

* **Two sufficient conditions for a gap of at least four**, sections 2–10. Subtract the cheaper one-input predecessor from the minimum. The first test uses a constrained cost after two deletions. The second tests source gates and common suffixes on optimal one-input predecessors. In a tie both applicable hypotheses of the second test must hold. The step of four is conditional. The ordinary step of three can be tight.
* **Two restricted minima of 27**, section 9. On twelve inputs select six with at most four origins whose all-low path has length at least three, or select five with all low lengths at most two and at least one equal to one. Both ordinary minima are 26. [Ten examples](recurrence/examples.py) include counterexamples at small sizes. The two tests recover the known optima 30 and 33 for selecting six on thirteen and fourteen wires from smaller premises.
* **Ordinary bounds**, sections 11–17. Extending the two-deletion proof gives 36 and 39 for selecting six. The first two cases for seven of fifteen exclude overlaps. Equal images exclude crosses. Cases 3–11 then treat disjoint merges in decreasing block count. All eleven whole cases exhausted at cost 36, expanding **25,542,321 states** and testing **430,800,942 pairs**. The [main circuit](upper/u15_7.txt) and [five further witnesses](upper/other157.txt) have distinct path histograms. Excluding size 39 for seven of sixteen uses the new fifteen-wire results. The ordinary halver lower bound of 40 follows already from the recurrence.
* **Restricted structures**, sections 17–23. A 40-gate sixteen-wire halver would have at least two three-step origins on each side, at least twelve in total, and at least three possible minimum outlets. Requiring one specified minimum outlet gives 42–44. A 36-gate six-of-fifteen selector would lose at most three gates on each single pin, including off-path erasures, and have at least four three-step low origins and two high ones. In a 40-gate seven-of-sixteen selector all four-step highs would share one entry of one last gate.
* **Fourteen-wire components**, section 22. The 3 and 180 previously closed classes, a [third closed triangle](components/small.txt) and [an outside example](components/example.txt) show at least four components. The last example's 27-class one-step neighborhood need not be closed. There are 4,445 verified distinct optimal six-of-fourteen bases. The 183 old classes, 4,257 more from the pool and five additional neighbors account for 40,034,432 + 935,553,456 + 1,128,416 = **976,716,304** legal ordered triples of labelled edge positions. They all fail to extend by a three-step low. Other bases remain possible.
* **A failed repair**, section 23. The [36-gate candidate](data/near1.txt) fails exactly on `0x4662`, giving `0x403e` for target `0x003f`. The assertion that all six inputs to the initial AND being one forces failure holds **on the weight-six layer**. The all-one row passes. Keeping the first five gates is impossible, as is keeping the contiguous last 25 with any first eleven gates and any interface permutation. This leaves simultaneous changes at both ends open.
* **Marked cuts**, sections 24–26. The four specified pair and replaceable-triple tests for selecting seven or eight on fourteen wires cost exactly 34. On ordinary optimal circuits the arbitrary-cut failure bounds are **at least eight** for removing a one on thirteen wires selecting six, and **at least eleven** for adding one on fourteen wires selecting seven. Attainability is unknown. Count original inputs before any rows merge.
* **Counting**, sections 27–28. At least **1,458,589,261** optimal six-of-thirteen classes are certified. The positive part of the sorter graph yields 669,892,702 unmarked classes. Subtracting two overlap upper bounds adds at least 658,822,902 to the earlier 799,766,359. This argument uses neither graph completeness nor a complete list of all optima. The total remains unknown.

## Offline replay

Use a byte-preserving checkout (`git -c core.autocrlf=false clone`) or unpack the ZIP and enter `selection-bounds`. Python 3.10 or later, standard library including `lzma`, with assertions enabled. From the repository root prefix the script name with `selection-bounds/`. A terminal PASS applies only to the requested tasks.

~~~sh
python -B replay.py manifest
python -B replay.py quick
python -B replay.py full
python -B replay.py 1 cap7
~~~

`manifest` checks the listed SHA-256 values and, if present, the archive's exact membership and bytes. The directory manifest excludes itself and its ZIP. The [repository manifest](https://github.com/alenlili/selection-network-13-6/blob/main/SHA256SUMS.txt) covers both. `quick` adds the witnesses, deletion examples, near miss, graph digest and recorded totals. `full` includes both recurrence computations, the twelve-wire graph check, the comparison tables, scalar and bitwise replays and the independent tail checks. Neither mode reruns the large exclusions. The fourth command compiles and replays two small cases, one on each size.

For computational lower bounds use GCC with C++14 and enough memory for the search tables. Run serially. The profile programs require x86 BMI2. Use `--haswell` only on compatible hardware. `build` compiles all targets. `all` runs `full` and every proof group in the table. Some individual runs take many minutes. The replay writes only to temporary storage unless `--save NEW_DIRECTORY` is specified. Separate invocations start with empty caches. Keep assertions on. Never accept a limit, a witness in an exclusion, a nonzero exit, missing completion or a mismatched counter as success.

| Arguments after `python -B replay.py` | Scope and evidence |
|---|---|
| `roots` | Cases 1 through 11 in proof order. Individual numbers, e.g. `1 2 6`, select a subset. Compare status, prefix, states, trials, memo reuse, depth and rejection counts to [the audited runs](evidence/searches.json). |
| `cap7 cap8 cap81 sum11` | Sixteen-wire exclusions, respectively 9,110, 224,977, 11,464,642 and 91,132 states. Only the first excludes an ordinary cost. |
| `labels` | Differential checks of the projected low and high path rules. |
| `profiles caps quota stitch` | Five-selection profiles, four-step and four-erasure exclusions, single-side caps and counts of long origins, regeneration of the 61,380 prefixes and rejection of 44,245,944 boundary bijections. Use the [reference hashes](evidence/counts.json). |
| `sample` | One insertion trial on a pool base, two fixed examples and closure of the new triangle. |
| `components independent` | Exhaust the 4,445 named bases. The independent implementation also checks exact port-graph deduplication and the two new neighborhoods. |
| `cover seven exempt` | Generate [thirteen shapes](evidence/cover.txt), compare with a separate row-first enumerator, exhaust 3,251,304 nodes and test the exceptional low origin in 245,533 states. `seven` automatically runs `cover`. |
| `classes` | Decompress the certified graph and check closure and orbit counts by two programs. For the other summands see the earlier counting proofs below. |

`--states` and `--seconds` set per-process limits where supported, by default 30,000,000 and 3,600. The exempt-origin program has its own 420,000-node and 55-second caps. The example `python -B replay.py 11 --save root11` creates a fresh directory for the program and its output. Rerun individual completed cases to compare independent machines. The order in which results can be used is given by sections 11–17.

## Dependencies and attribution

The ZIP supplies every input read by these checks. It includes the original [T14 trees](data/l1/), the [twelve-wire graph](data/classes/half12.graph), the [sorter graph compressed without changes](data/sorted3.graph.xz), [circuit pools](data/pool/) and [comparison data](data/baseline/). No private file or external solver is required. To review the mathematical premises, use these published proofs.

1. [Six of thirteen and the T14 trees](https://github.com/alenlili/selection-network-13-6/tree/5b0d387075fc33716ed18f2f2a062b7512dfe85b) and [six of fourteen](https://github.com/alenlili/selection-network-13-6/tree/5cb923ef55a58f1bafd92aabcba22ac4e2279e48/selection-14-6) give the original exact values and upper tables. Use the two original tree checkers on all ten trees for profile coverage.
2. The [classification](https://github.com/alenlili/selection-network-13-6/tree/ce3c068181e9fe3d28a39af29632d30dea604cdb/structure-13-6), [fourteen-wire applications](https://github.com/alenlili/selection-network-13-6/blob/ce3c068181e9fe3d28a39af29632d30dea604cdb/structure-13-6/APPLICATIONS.md) and [counting sections 1–3 and 5](https://github.com/alenlili/selection-network-13-6/blob/ce3c068181e9fe3d28a39af29632d30dea604cdb/structure-13-6/COUNTING.md) supply the structural premises, old components, balanced replacements, four-step low counts and maximum-tree intersections. Use the earlier `low`, `chains`, `trees` and `cones` checks for those terms. The incomplete missing-edge traversal is unnecessary.
3. [Equality in the recurrence](https://github.com/alenlili/selection-network-13-6/tree/9305de8b80b495837666d0010b4972f5252fad6c/equality) supplies the earlier equal-image and path results. The eight-wire example is its dual. The twelve-wire examples use feasible prefixes and a representative of the half-selector graph, with local changes for the two 27-gate witnesses.
4. The larger witnesses came from rearranging and modifying gate sequences, starting from normalized tables and deletion samples. One further optimum was obtained by insertion. [SNpy data](https://github.com/mvsoliveira/SNpy/tree/766ee09b7db39078ef8397dd09eb18767256358c/selection-paper) by M. V. S. Oliveira are distributed under the [included license](SNpy-LICENSE.txt). [The comparison script](baseline.py) verifies the pinned Git blob identifiers. Success of each witness is checked from its final gates.

The major exclusion counts were reviewed by complete cold replays of the same search sources. Separate implementations check the small recurrence hypotheses, gate tables, projected labels, cover enumeration, graph closure, counting and insertions. The earlier mathematical results above retain their own proofs. To typeset the paper, run XeLaTeX twice on either `bounds-en.tex` or `bounds-zh.tex`, or use Tectonic. The Chinese version uses CTeX and Fandol.
