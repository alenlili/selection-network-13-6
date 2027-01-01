# Equality in the three-comparator recurrence for selection networks

[English paper](equality-en.pdf) · [TeX](equality-en.tex) · [中文论文](equality-zh.pdf) · [中文源码](equality-zh.tex) · [中文说明](README.zh-CN.md) · [Download the supplement](https://raw.githubusercontent.com/alenlili/selection-network-13-6/main/equality/selection-network-L4.zip)

Why does selecting seven of fourteen cost exactly three more comparators than selecting six of thirteen, while selecting six of thirteen costs **four** more than either predecessor? Both problems have optima whose smallest and largest keys each encounter at most three comparators from any input. The difference lies in which inputs can be corrected at a single point in a smaller network.

## The equality test

Let $U_t(n)$ be the minimum number of comparators needed to put the largest $t$ keys on designated wires, in arbitrary order. Put $A=U_t(n-1)$, $B=U_{t-1}(n-1)$ and $m=\min(A,B)$. For $4\le t\le n-4$, Oliveira's bound is

$$
U_t(n)\ge m+3.
$$

Use $k=t$ if $A=m$, or reverse the order and use $k=n-t$ if $B=m$. A tie permits either direction. Take an optimal $k$-selector on $n-1$ wires with binary target $T$. Cut it as $D=PR$ at a marked segment of wire $i$, executing $P$ first. An input set passes if **every** binary row $y$ of weight $k-1$ with ones on that set satisfies

$$
P(y)_i=0,\qquad R(P(y)+\mathbf e_i)=T.
$$

**Theorem 1.** Equality holds exactly when some allowed direction, optimal base and marked segment admit one of these openings. In a gate $a:b$ the smaller output goes to $a$.

- **I.** A pair of distinct inputs $b,c$ passes.
- **II.** Move a source to the front to write $D=(a:b)C$. For a third input $c$, the network $(a:c)C$ must still send every weight-$k$ row to the same $T$. The triple $a,b,c$ must pass at a segment available after that source.

Sections 3–5 give both constructions, their extension to two simultaneous sizes, and the reversible changes that recover all optima at equality. Generation may repeat a circuit. A failed test on one base leaves other bases open. If equality holds, the predecessor costs differ by at most one. When they differ, every extreme path of length three deletes to the cheaper predecessor, and all paths in the opposite direction have length at most two.

**Theorem 2.** If all low and high paths have length at most three, at least $2s-6+\mathbf{1}_{s\ge8}$ have length exactly three, where $s=\min(t,n-t)$. Count once per input per direction. The eight-wire example attains the bound with just two low paths of length three.

**Theorem 3.** At $n=4t+3$, limiting all high paths to three forces $3(t-1)$ residual wires to converge. Even without that limit,

$$
U_t(n)\ge\min\left(B+4,\ U_{t-2}(n-2)+6+\lceil\log_2(4t-4)\rceil\right).
$$

For equality in the original recurrence one needs $B=m$ and $B-U_{t-2}(n-2)\ge3+\lceil\log_2(4t-4)\rceil$. Sections 8–9 also treat the two-gate boundary.

[Oliveira v2, Section 8](https://arxiv.org/abs/2612.27521v2) already gives general insertion up to equivalence and three-comparator generation for tied predecessors at equality. The paper derives the two explicit openings, the shared correction test and the path bounds. Section 12 distinguishes the capacity threshold of [dIHlHIb](https://github.com/dIHlHIb/selection-networks/blob/99d5090ae3c6385ebd238767b9bd7334a9e0adb2/paper.tex) from the distribution and convergence results here.

## Reproduce the examples

Use Python 3.10 or later with the standard library and assertions enabled. From the repository root run `python -B equality/verify.py`. In this directory or in the extracted `selection-network-L4` folder run

```sh
python -B verify.py
```

The last line should read `PASS L4 supplement`. [verify.py](verify.py) checks the 17 entries in [SHA256SUMS.txt](SHA256SUMS.txt), checks all 18 ZIP members if the archive is present, then runs both programs offline. Hashes cover the original bytes. Use the ZIP or add `-c core.autocrlf=false` to the clone command to preserve line endings.

- [check.py](check.py) checks all binary inputs for six networks and all 3,876 weight-four inputs on nineteen wires. On twelve wires it tests 99 choices at one cut, including two examples separating replacement and correction.
- [review.py](review.py) compares the [gate lists](networks/) with the shared data in `check.py`. It uses independent bit-column simulation on all seven binary cubes, checks the path profiles and follows the two largest keys together on nine and nineteen wires. It compares every marked choice below with direct simulation of the lifted circuit.

| Wires | Opening | Successful choices | Choices tested |
| ---: | :---: | ---: | ---: |
| 8 | I | 16 | 609 |
| 6 | II | 12 | 51 |
| 12 | II | 1 | 495 |
| 14 | II | 3 | 781 |

Each row uses one fixed base, with a fixed source for II. The totals count marked choices. The 76-comparator network on nineteen wires illustrates the path bound and convergence. Its optimality remains unproved here. The general proofs are combinatorial. Both programs take the cited minimum sizes as given.

## Data and sources

Gate lists use zero-based indices and run from left to right. The file name gives the number of inputs followed by the selection size or sizes. The six-wire list reverses the ports of [Oliveira's two-size network](https://github.com/mvsoliveira/SNpy/blob/766ee09b7db39078ef8397dd09eb18767256358c/selection-paper/networks/two-sided/g6_2_4_L10.txt). The twelve-, thirteen- and fourteen-wire lists follow the [earlier appendix](https://github.com/alenlili/selection-network-13-6/blob/5b0d387075fc33716ed18f2f2a062b7512dfe85b/paper/selection.tex), the last two originating in SNpy. See the [SNpy license](SNpy-LICENSE.txt). The other three lists are test constructions for this paper.

Each TeX file stands alone. Compile a copy twice with XeLaTeX in a full TeX Live installation or once with Tectonic and its bundle. The Chinese version uses `ctex` and Fandol. Both papers use the same section and equation numbers.
