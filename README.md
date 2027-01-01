# Unordered selection networks

[中文总览](README.zh-CN.md) · [Current paper](selection-bounds/bounds-en.pdf) · [中文论文](selection-bounds/bounds-zh.pdf) · [Reproduction guide](selection-bounds/README.md) · [Download ZIP](https://raw.githubusercontent.com/alenlili/selection-network-13-6/main/selection-bounds/selection-bounds.zip) · [SHA-256](SHA256SUMS.txt)

**Selecting seven of fifteen takes exactly 37 comparators.** A fixed network sends the largest $k$ of $n$ keys to prescribed outputs in arbitrary order. The cost $U_k(n)$ counts comparators. Inputs may tie. The remaining four new intervals are inclusive.

| Inputs | Selected | Earlier bounds | Current result | Witness depth |
|---:|---:|---:|---:|---:|
| 15 | 6 | 35–37 | **36–37** | [9](selection-bounds/upper/u15_6.txt) |
| 15 | 7 | 36–37 | **37** | [12](selection-bounds/upper/u15_7.txt) |
| 16 | 6 | 38–40 | **39–40** | [9](selection-bounds/upper/u16_6.txt) |
| 16 | 7 | 38–41 | **40–41** | [11](selection-bounds/upper/u16_7.txt) |
| 16 | 8 | 39–42 | **40–42** | [11](selection-bounds/upper/u16_8.txt) |

The comparison starts from smaller exact values and the published three-comparator recurrence. All five constructions improve depth at the same gate count relative to the [specified SNpy snapshot](selection-bounds/README.md). Minimum depth is open here.

## Size and structure up to sixteen inputs

[English TeX](selection-bounds/bounds-en.tex) · [中文 TeX](selection-bounds/bounds-zh.tex) · [Tables and proof programs](selection-bounds/) · [Audited search counts](selection-bounds/evidence/searches.json)

The paper gives two sufficient conditions for a **four-comparator step** and two exact restricted costs of 27 on twelve inputs. Both unrestricted costs are 26. Eleven complete cases exclude a 36-gate selector for seven of fifteen. Six distinct optimal circuits are exhibited. For sixteen-wire halving, requiring a specified minimum raises the proved lower bound to 42, with a 44-gate witness. The ordinary interval remains 40–42.

The [counting and marking results](selection-bounds/README.md) raise the verified lower bound for six of thirteen to **1,458,589,261 classes** without requiring full coverage of the sorter graph. The exact count remains open. For six of fourteen there are at least four components. All 976,716,304 legal ordered triples of labelled insertion positions failed on 4,445 verified bases. This excludes extensions of those bases only. The two arbitrary-cut failure lower bounds are 8 and 11. Neither is known to be tight. The [near miss](selection-bounds/data/near1.txt) has one erroneous row. Its six-input AND forces that error on the weight-six layer.

With Python 3.10 or newer run these commands from the repository root. The second also needs g++ with C++14. The guide gives the complete serial replay, hardware requirements and the boundary between independent implementations and same-source reruns.

~~~sh
python -B selection-bounds/replay.py quick
python -B selection-bounds/replay.py 1 cap7
~~~

## Earlier papers and certificates

[Equality in the recurrence](equality/README.md) · [Structure and counting](structure-13-6/README.md) · [Six of fourteen](selection-14-6/README.md) · [Six of thirteen](paper/selection.pdf) · [Original tree checker](14-U6-13-replay.zip)

The earlier papers and their original download packages retain the results and evidence available at publication. The current bounds above incorporate the subsequent proofs.

## Equality in the three-comparator recurrence

[Guide and examples](equality/) · [English paper](equality/equality-en.pdf) · [中文论文](equality/equality-zh.pdf) · [English TeX](equality/equality-en.tex) · [中文源码](equality/equality-zh.tex) · [L4 ZIP](equality/selection-network-L4.zip)

For $4\le t\le n-4$, when does selecting the largest $t$ keys cost exactly three more comparators than the cheaper predecessor? Two possible openings and a test at one marked edge characterize equality. The paper also bounds the number of extreme paths of length three and uses two successive deletions to bound the size at the capacity boundary.

Run `python -B equality/verify.py` from the repository root with Python 3.10 or later. The supplement includes all seven examples and two offline checks.

## Structure of optimal six-of-thirteen networks

[Guide and data (Chinese)](structure-13-6/) · [Classification](structure-13-6/CLASSIFICATION.md) · [First two layers](structure-13-6/STRUCTURE.md) · [Class counts](structure-13-6/COUNTING.md) · [Fourteen-wire applications](structure-13-6/APPLICATIONS.md) · [L3 ZIP](structure-13-6/selection-network-L3.zip)

Every optimal 30-comparator selector has a unique code up to isomorphism of directed circuits with distinguished low and high ports and a fixed output group. The ten nonempty types give a generation procedure. The total number of classes is unknown. The original 799,766,359 classes form the base of the [current lower bound of **1,458,589,261**](selection-bounds/README.md). The sorter subfamily used in the new proof needs only verified edges.

Exactly **875 of 2,199** candidate shapes of the first two earliest layers extend to an optimum. In the case of three crossings, each of three forced 23-comparator prefixes admits the same 195 seven-comparator completions. The guide distinguishes the full classification from the portions checked a second time independently.

Run `python -B structure-13-6/replay.py local` from the repository root with Python 3.10 or newer. In the extracted L3 folder use `python -B replay.py local`. The guide also covers integrity checks, indexing and longer replays.

## Selecting six of fourteen takes 33 comparators

[Proof and replay instructions (Chinese)](selection-14-6/README.md) · [Certificate](selection-14-6/closed32.txt) · [Complete package (ZIP)](selection-14-6/selection-network-L2.zip)

**U<sub>6</sub>(14) = 33.** The [first](selection-14-6/upper33.txt) and [second](selection-14-6/upper33_seed16.txt) 33-comparator networks each place the six largest values on wires 0–5 in any order. The computer-assisted lower bound rules out every network of size at most 32 using 285 prefixes and 25,935 branches. It uses the known lower bounds of 30 for six of thirteen, 29 for five of thirteen and 26 for four of twelve.

Run `python -B selection-14-6/verify.py` from the repository root with Python 3.10 or newer. This checks both networks on all 16,384 binary inputs and verifies the certificate given the three cited bounds. The [independent audit](selection-14-6/independent/audit.py) also repeats the exclusion by enumerating layers without the certificate. It requires a C++14 compiler.

## Selecting the six largest of thirteen takes 30 comparators

**U<sub>6</sub>(13) = 30.** Thirteen values enter a fixed network of two-wire compare-exchanges. Six designated output wires must hold the six largest values in any order, including multiplicities. Each comparator costs one and can send the smaller value to either endpoint. There are no extra wires or input-dependent choices.

[Oliveira, Definition 6 and Section 8](https://arxiv.org/pdf/2612.27521#page=12) gives the model and leaves two possibilities, 29 and 30. The upper bound here uses Oliveira's published networks. The lower bound is a finite certificate ruling out **every network of size at most 29**. The ten trees are checked together. The last tree alone cannot establish the bound.

## Paper and supplement

[Paper (PDF)](paper/selection.pdf) · [LaTeX source](paper/selection.tex) · [Paper and supplement (ZIP)](paper/selection-network-L1.zip) · [中文导读](paper/README.zh-CN.md)

Requiring a twelve-wire halver to begin with (0,1) and (0,2), both sending the minimum to wire 0, raises its optimum from 26 to 27. The paper uses this restriction to rule out 29 comparators on thirteen wires. As [Oliveira noted in Section 8](https://arxiv.org/pdf/2612.27521v1#page=12), the thirteen-wire result implies **U<sub>7</sub>(14) = 33**. The [fourteen-wire Lean proof](paper/ExactFourteen.lean) imports `ExactThirteen`.

Run `python -B paper/check_examples.py` from the repository root to check the printed networks. Appendix B explains how to run the [Lean replay script](paper/verify_lean.py) and what the [verification record](paper/verification.txt) covers.

## Formal proof in Lean 4.24.0

[Download the complete Lean sources](ExactThirteen-Lean-4.24.0.zip) · [Verify the download](SHA256SUMS.txt)

The archive proves both bounds in the same model. In `ExactThirteen.lean`, `exactSize` proves the binary case and `exactOrdered` covers decidable total preorders with at least two strictly distinguishable values. The proof of `lower30` rules out every network with at most 29 comparisons, including every permitted choice of six output wires. It does not depend on the C++ readers.

Extract the ZIP into an empty directory. With Python 3.10 or newer, run the first command there to check the manifest and imports. To replay the proof, install Lean 4.24.0 and run the second command. A full replay takes hours.

```sh
python -B replay.py check
python -B replay.py build
```

The build includes all 353 Lean modules required by the final result. Use `python -B replay.py all` instead to include five historical modules as well. See `EXACTTHIRTEEN.md` inside the ZIP for the argument and expected axiom reports. Earlier Lean files in the repository root record intermediate stages.

## Run the checks

Run from the repository root with Python 3.10+ and g++ supporting C++14. No Python packages or downloads are needed.

```sh
python -B verify.py
g++ -O3 -std=c++14 check.cpp -o check
./check .
g++ -O3 -std=c++14 audit.cpp -o audit
./audit .
```

On Windows, use `check.exe` and `audit.exe` as output names and run `.\check.exe .` and `.\audit.exe .`. Both C++ readers take the directory containing the ten trees as their first argument. Each runs on one thread and may take several minutes. Require exit status 0 and the corresponding final line.

| Program | Expected result |
|---|---|
| [verify.py](verify.py) | 8,192 successful inputs for each of two 30-comparator networks |
| [check.cpp](check.cpp) | `VERIFIED: U_6(13) >= 30` |
| [audit.cpp](audit.cpp) | `INDEPENDENT LOWER BOUND U_6(13) >= 30` |

For a scripted replay, extract [the ZIP](14-U6-13-replay.zip) into a new directory. Run these commands **inside that directory**. The archive contains the primary reader, the generator, the full Chinese proof, formal logs and a separate historical inventory. The second reader and its extra tests are at the repository root.

```sh
python -B delivery/replay.py
python -B tools/run_suite.py
python -B tools/rebuild.py
```

The first command verifies file identities, checks both networks, compiles the primary reader in an empty directory and checks its entire output. The second runs a larger suite including this replay, negative tests, and a conditional last-stage check. The third independently regenerates the ten trees for byte comparison. Regeneration is optional. Archived logs and historical caches are never premises of the proof.

## A network of size 30

Use wires 0 through 12. Each pair sends the smaller value to the first wire. Execute rows in order and read wires **7 through 12**. Pairs within one row use disjoint wires.

```text
(0,4) (3,6) (11,12) (7,9) (1,10) (2,8)
(3,5) (6,10) (0,7) (4,9) (8,12) (2,11)
(5,7) (4,8) (1,11) (9,12)
(3,4) (6,9)
(4,11) (0,6) (9,10)
(1,4) (2,6) (7,11) (8,9)
(4,5) (6,7)
(5,6) (7,8)
(6,7)
```

The [depth 9](top6_of_13_L30D9.json) and [depth 10](top6_of_13_L30D10.json) sequences are duals of the [SNpy top-seven constructions](https://github.com/mvsoliveira/SNpy/tree/275c4b33d90dfdc3b91741664859dffbc4e4d253/selection-paper/networks/one-sided). Reversing the order of values exchanges the winning and losing groups. Reflect the wires as well, replacing each pair (i,j) with (12−j,12−i) in the original chronological order. The displayed layers commute disjoint gates of the depth-9 sequence. The [SNpy license notice](SNpy-LICENSE.txt) applies to that source.

Thresholding commutes with min and max. If a rejected value exceeds a selected one, a threshold separates them and gives a binary failure. Conversely, any binary input can be obtained by thresholding distinct values. This covers repeated values too.

## Why 29 cannot suffice

### 1. Work on one weight layer

For a prefix, store the set of distinct words obtained from all inputs with exactly k ones. A selector must reduce this set to one word, whose support gives the fixed output group. Conversely, any lighter input is dominated by such an input, and any heavier input dominates one. Monotonicity and preservation of the number of ones then give selection on every weight. For n = 13, k = 6 the initial layer has 1,716 words.

Assume a shortest successful network within the budget B. A comparator with only one possible ordering on the current set acts as a fixed permutation. Remove it and rename the remaining wires. Thus each useful pair has both orderings, and each pair of active wires needs only one orientation up to relabeling. With r gates left, at most 2ʳ distinct words and 2r nonconstant columns can remain. One gate has at most two preimages per output, and every varying column must be touched again.

### 2. Delete a forced extreme path

For each input, follow it as a strict minimum (e = 0) or strict maximum (e = 1). Its route is determined by the gate directions. If the path touches H gates, bypassing its opponents produces a selector on n−1 wires for the largest k−e values. Hence H is at most B minus the established smaller lower bound. This is the deletion argument in [Oliveira, Lemma 9](https://arxiv.org/pdf/2612.27521).

When the smaller bound is B−3, a path already charged three gates, or charged two and still on a varying wire, must finish at exactly three. The whole network then costs exactly B and the deletion gives a smaller **optimal** selector. At prefix length d, with h path gates used, the projected set must be attainable at length d−h in such an optimum.

To project, keep words that have an original input with the specified bit e, then delete the current route column. Filtering only by the present output bit can retain spurious words. The primary reader tracks which original bits occur among the preimages of each word. The second reader keeps a trace in original input order and filters it directly. Once h = 3, a varying wire that becomes constant under deletion would force a redundant later gate in the smaller optimum.

### 3. Check the smaller tables and all missing branches

The smaller tables store the number of distinct words and the sorted counts of ones in each column, by depth. Duality complements the counts before sorting. A missing profile eliminates a projected prefix. A matching profile only allows it to remain under consideration.

Reusing a suffix requires equality of **whole word sets** under a single wire permutation. A shorter equivalent prefix contradicts minimality. At equal length the same suffix works after renaming, regardless of the earlier extreme paths. The representative must itself satisfy all necessary path conditions. Transferring the label and following the renamed suffix preserves the profile at every depth. A longer prefix cannot eliminate a shorter one.

Inductively, any shortest solution within budget must reach a singleton, possibly via equal-length representatives. An early singleton invalidates the claimed bound. A singleton at the budget contributes a live label that propagates back through parents and equal-length references. Thus the retained tables cover the prefixes of every optimum at that budget. A dead root rules out the entire budget. The base stage excludes ten gates for selecting three of seven. For each subsequent three-selection problem through ten inputs, the first gate's minimum output varies on weight three, forcing a second gate on a minimum path. Deletion raises the lower bound by two at each step.

| Inputs | Select | Budget | Expanded nodes | Lower bound |
|---:|---:|---:|---:|---:|
| [7](u7_3.tree) | 3 | 10 | 256 | 11 |
| [8](u8_4.tree) | 4 | 14 | 3,851 | 14 |
| [9](u9_4.tree) | 4 | 17 | 8,799 | 17 |
| [10](u10_4.tree) | 4 | 20 | 122,295 | 20 |
| [10](u10_5.tree) | 5 | 20 | 46,910 | 20 |
| [11](u11_5.tree) | 5 | 23 | 148,426 | 23 |
| [12](u12_6.tree) | 6 | 26 | 10,280 | 26 |
| [11](u11_4.tree) | 4 | 23 | 2,560,066 | 23 |
| [12](u12_5.tree) | 5 | 26 | 286,748 | 26 |
| [13](u13_6.tree) | 6 | 29 | 343 | 30 |

Each tree starts with `T14`, then four bytes for version 1, n, k and budget. A byte 16i+j introduces an explicit child for i < j. A 0 or 255 closes the current node with a dead or live label. Both readers recompute the labels and must justify every omitted pair. The primary reader compares complete bit sets. The second also tries explicit column bijections and can classify some projection cuts as exact reuses.

The ten trees contain **3,187,974 expanded nodes**. The readers check **112,681,314 active pairs** and recover **1,101,042 profiles** across depths and stages. Of these pairs, 25,175 belong to the 13-wire stage, whose 343 nodes depend on the earlier stages. Its root is dead at budget 29.

## A regression test for unsafe state merging

Two ten-gate prefixes for selecting four of eight produce six words each. Both have sorted column counts (0, 1, 2, 2, 4, 4, 5, 6). Prefix A cannot finish in four more gates. Prefix B can, for example with (1,3), (2,4), (3,6), (3,7).

```sh
python -B profile_test.py
g++ -O3 -std=c++14 suffix.cpp -o suffix
./suffix
g++ -O2 -std=c++14 key_test.cpp -o key_test
./key_test .
```

[The Python test](profile_test.py) explores labeled sets breadth first. [The independent enumeration](suffix.cpp) tests all 56⁴ directed four-gate strings for each prefix without merging. It finds 0 completions for A and 384 for B, with no shorter completion for either. [The key test](key_test.cpp) exercises the primary reader's actual table. It checks that storing A as dead leaves B unseen and that their labels remain distinct.

The lower bound is a computer-assisted proof with two executable readers. Its scope is comparator count for unordered selection. Median selection, sorted outputs and optimal depth are separate questions.
