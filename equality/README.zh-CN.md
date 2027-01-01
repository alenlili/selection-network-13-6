# 无序选择网络三比较器递推的取等条件

[中文论文](equality-zh.pdf) · [中文源码](equality-zh.tex) · [English paper](equality-en.pdf) · [TeX](equality-en.tex) · [English guide](README.md) · [下载完整压缩包](https://raw.githubusercontent.com/alenlili/selection-network-13-6/main/equality/selection-network-L4.zip)

十四选七比十三选六恰好多用三个比较器，为什么十三选六比它的两个前项都要多用**四个**？两道题各有一个最优网，无论最小值或最大值从哪个输入进入，都至多经过三门。区别在于能否在较小网络的同一处，修正一整组输入。

## 取等判据

记 $U_t(n)$ 为将最大的 $t$ 项送到指定输出线、组内无序所需的最少比较器数。令 $A=U_t(n-1)$、$B=U_{t-1}(n-1)$、$m=\min(A,B)$。在 $4\le t\le n-4$ 时，Oliveira 给出的下界为

$$
U_t(n)\ge m+3.
$$

若 $A=m$，可取 $k=t$。若 $B=m$，可将大小方向对调并取 $k=n-t$。两项相等时两种方向都可用。取一个在 $n-1$ 条线上选出最大 $k$ 项的最优底网，记其二值目标为 $T$。在线 $i$ 上标记一条边，沿经过该边的切口把底网写成 $D=PR$，先运行 $P$。称一组输入通过检验，若在这组输入上全为一的**每个**重量 $k-1$ 的二值行 $y$ 都满足

$$
P(y)_i=0,\qquad R(P(y)+\mathbf e_i)=T.
$$

**定理 1**　数值取等当且仅当存在一个允许方向、一个最优底网和一条标记边，能采用以下两类开头之一。门 $a:b$ 把较小值送到 $a$。

- **I 型**　有一对不同的输入 $b,c$ 作为一组通过检验。
- **II 型**　将一个源门前移，写成 $D=(a:b)C$。存在第三个输入 $c$，使 $(a:c)C$ 仍把所有重量 $k$ 的行送至同一目标 $T$。三元组 $a,b,c$ 在该源门之后可用的一条边上通过检验。

第 3 至 5 节给出两类构造、双重量推广以及恢复全部取等最优网所需的可逆变换。生成可能重复，单个底网失败也不足以排除其他底网。取等时两前项至多相差一。若两项不同，三门极值路径只能删至较小前项，另一方向的每条路径都至多两门。

**定理 2**　若所有低路和高路均至多三门，则至少有 $2s-6+\mathbf{1}_{s\ge8}$ 条恰为三门，其中 $s=\min(t,n-t)$。同一输入每个方向各计一次。八线例仅有两条三门低路，达到该界。

**定理 3**　在 $n=4t+3$ 时，若所有高路均至多三门，则 $3(t-1)$ 条余线必须汇合。无需预设高路长度上限，也有

$$
U_t(n)\ge\min\left(B+4,\ U_{t-2}(n-2)+6+\lceil\log_2(4t-4)\rceil\right).
$$

原递推取等要求 $B=m$ 且 $B-U_{t-2}(n-2)\ge3+\lceil\log_2(4t-4)\rceil$。第 8 至 9 节还给出两门情形的对应结论。

[Oliveira 第二版第 8 节](https://arxiv.org/abs/2612.27521v2) 已有等价意义下的一般插线定理，以及两前项相等且递推取等时的三门生成。本文给出两类具体开头、共用标记边的补一判据和路径界。第 12 节区分了 [dIHlHIb](https://github.com/dIHlHIb/selection-networks/blob/99d5090ae3c6385ebd238767b9bd7334a9e0adb2/paper.tex) 的容量阈值与本文的分布界及汇合结论。

## 复验实例

使用 Python 3.10 或更高版本，只需标准库，保留断言。在仓库根目录运行 `python -B equality/verify.py`。在本目录或解压后的 `selection-network-L4` 目录运行

```sh
python -B verify.py
```

末行应为 `PASS L4 supplement`。[verify.py](verify.py) 先核对 [SHA256SUMS.txt](SHA256SUMS.txt) 中的 17 项。若旁边有压缩包，还会逐字节核对包内全部 18 个文件。随后离线运行两套程序。校验值按原始字节计算。可直接使用压缩包，或在克隆时加上 `-c core.autocrlf=false` 保持换行符不变。

- [check.py](check.py) 穷尽六个较小网络的二值输入和十九线的 3,876 个重量四输入。在十二线上检查同一切口的 99 个选择，含两个区分源门替换与补一检验的反例。
- [review.py](review.py) 将[门表](networks/)与 `check.py` 中的共用数据比对，再以独立的位列算法检验七张表的全部二值输入及路径分布，在九线和十九线上同时跟踪最大与次大值。下表的每个标记方案都与直接构网模拟的结果比对。

| 线数 | 开头 | 成功数 | 检验总数 |
| ---: | :---: | ---: | ---: |
| 8 | I | 16 | 609 |
| 6 | II | 12 | 51 |
| 12 | II | 1 | 495 |
| 14 | II | 3 | 781 |

每行固定一个底网，II 型另固定源门，统计对象为带标记的选择方案。十九线 76 门例用于检验路径界与汇合，未证明其门数最优。一般性定理由组合论证给出。两套程序均沿用所引文献和既有成果中的最优值。

## 门表与源码

门表用从零开始的线号，按从左到右的次序运行。文件名依次列出输入数和选取数。六线表将 [Oliveira 的双重量网络](https://github.com/mvsoliveira/SNpy/blob/766ee09b7db39078ef8397dd09eb18767256358c/selection-paper/networks/two-sided/g6_2_4_L10.txt) 的大小端对调。十二、十三、十四线表沿用[十三选六论文附录](https://github.com/alenlili/selection-network-13-6/blob/5b0d387075fc33716ed18f2f2a062b7512dfe85b/paper/selection.tex)，后两表源自 SNpy。随附 [SNpy 许可](SNpy-LICENSE.txt)。其余三表为本文的检验构造。

两份 TeX 均可单独编译。可将源码复制到空目录，使用完整的 TeX Live 运行两次 XeLaTeX，或使用配有资源包的 Tectonic 运行一次。中文论文使用 `ctex` 与 Fandol 字体。两种语言的章节与公式编号相同。
