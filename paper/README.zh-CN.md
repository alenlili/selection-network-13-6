# 十三选六恰需 30 个比较器

[英文论文](selection.pdf) · [可编辑 LaTeX 源稿](selection.tex) · [复验输出摘录](verification.txt) · [包内文件摘要](SHA256SUMS.txt)

## 中文导读

一个比较器 `(i,j)` 把较小值送往线 `i`，把较大值送往线 `j`。所有连线、方向和获选输出组事先固定。两组内均可无序，不加辅助线。本文计算比较器总数。结论覆盖含严格值对的可判定全预序，允许相等的输入。若只要求互异键，按大小为零位和一位分别分配秩即可实现任意二值测试。

核心问题是十三选六能否只用 29 门。若能，则十二线平分有一条 26 门线路，以 `H=(0,1)(0,2)` 开头，两次小值均送到线 0。第 7 节用有限排除证明这样的线路不存在。附录 A 给出 30 门上界。由对偶和三门递推立即得到十四线平分的下界 33，且有匹配的 33 门线路。

| 问题 | 精确门数 | 关键位置 |
|---|---:|---|
| 十三选六 | 30 | 定理 1、计算引理 6–7、附录 A |
| 十四线平分 | 33 | 定理 1、引理 3、附录 A |
| 十二线平分 | 26 | 第 6.2、8.2 节、附录 A |
| 十二线平分并指定前缀 H | 27 | 定理 10，计入 H 的两门 |
| 十一线标记问题 | 24 | 命题 8、定理 10，只计前后两段比较器 |

**为什么会多一门。** H 把重量六的 924 行压到 546 行。假设总预算为 26 门，删去首线的最小路径后，462 个普通行已经要求十一线用满 23 门。剩下 84 个额外行必须在同一个切点、同一条线上先满足零条件，再补一个一，与普通行共享接线和最终目标。这个置位描述十二线门的作用。十二线受限问题与十一线标记问题在上述预算下等价。十三线到十二线只用单向归约。第 5 节的第 3 至第 22 门窗口以 23 门和标记规范化为前提。

**哪些测试不能省。** 固定全部普通行后，84 个额外行构成包含极小的不可行族。去掉其中任意一行，均有单独选取的 23 门见证只错该行，接线和输出组可随所去掉的行改变。指定 H 的十二线 26 门候选因此有 84 个必测输入，546 个测试足够。解除前缀限制后，924 个重量六输入才构成唯一最小的通用二值测试集。详见第 6 节。

**数值下界的另一条证明。** 第 8 节在删线恰达下界时，按原输入位取受限像，在较小问题的正确长度查最优前缀的行数和排序列和。表中缺项可以排除，命中仅满足必要条件。相同轮廓的两个八线前缀分别还需 5 门和 4 门。正文用连通分量的重量守恒给出短证。

十三线结果、归约与见证取自[固定公开版本](https://github.com/alenlili/selection-network-13-6/tree/00b8be100b60f0d35d2c31776ca252d35697aed7)。[Oliveira 第 8 节](https://arxiv.org/pdf/2612.27521v1#page=12)已指出 30 推出 33。两项上界均来自 [SNpy](https://github.com/mvsoliveira/SNpy/tree/275c4b33d90dfdc3b91741664859dffbc4e4d253/selection-paper/networks/one-sided)，附[十四线原表](top7_of_14_L33D9.txt)及[许可](SNpy-LICENSE.txt)。第 4.2 节说明与 [Tomar 命题 8.2](https://doi.org/10.5281/zenodo.23801189)插入判据的关系。附录 B 区分既有形式化、正文的纸面推导和本包的[十四线 Lean 增量](ExactFourteen.lean)。

## 离线短检查

在解压目录运行，需 Python 3.10 及以上版本，只用标准库。

```sh
python -B check_examples.py
```

脚本从源稿读取门表，遍历十二、十三、十四线三个上界的全部二值输入，核查单错与修补、三门像相等、`r208` 投影和八线反例。成功时末行是 `All printed examples passed.`。短检查不承担大型排除证明。若需重新排版，使用含标准宏包和 Computer Modern 字体的 TeX 发行版，运行 `tectonic selection.tex` 或两次 `pdflatex selection.tex`。

## 形式化证明

另取[固定版 Lean 源码包](https://github.com/alenlili/selection-network-13-6/blob/00b8be100b60f0d35d2c31776ca252d35697aed7/ExactThirteen-Lean-4.24.0.zip)，可直接把下面命令中的 ZIP 文件名换成其本地路径。脚本校验 SHA-256 `ef35271cc0208888132e0afaa8c8194175214de979719df0e1615546713c9e52`。只检查包内清单、主导入和声明计数时运行

```sh
python -B verify_lean.py ExactThirteen-Lean-4.24.0.zip
```

要核验证明，令 `lean --version` 显示 4.24.0，选择不存在的短目录名，运行

```sh
python -B verify_lean.py ExactThirteen-Lean-4.24.0.zip --build work
```

这会单独解压，调用原包 `replay.py all` 串行编译 358 个模块，包括主导入外的 `BoundMark` 和 `EveryTest`。随后在补充包中编译 `ExactFourteen.lean`，末行应为 `ExactFourteen checked.`。过程需数小时，建议至少留 2 GiB 磁盘。原包只另依赖 Lean 自带模块。保留单独目录可避免更改原包的源码集合。

已有可信的 `lean-build-…` 目录时，可将 `--build work` 换为 `--compiled /path/to/lean-build-…`。这会检查 353 个编译依赖是否齐全，输出其摘要，只重新检查十四线增量。摘要标识所用的二进制文件，不能证明缓存来源。

## 十棵树的独立数值复验

另取[同一提交的仓库根目录](https://github.com/alenlili/selection-network-13-6/tree/00b8be100b60f0d35d2c31776ca252d35697aed7)，用[线上清单](https://github.com/alenlili/selection-network-13-6/blob/00b8be100b60f0d35d2c31776ca252d35697aed7/SHA256SUMS.txt)核对十个 `.tree`、两个读取器、两个 JSON 和 `verify.py`。在该仓库的工作副本根目录运行

```sh
python -B verify.py
g++ -O3 -std=c++14 check.cpp -o check
./check .
g++ -O3 -std=c++14 audit.cpp -o audit
./audit .
```

PowerShell 下把两个执行命令写作 `.\check.exe .` 和 `.\audit.exe .`。每步都应返回零，两个读取器末行都须给出 `U_6(13) >= 30`。若使用原项目另附的 `14-U6-13-replay.zip`，需核实其 SHA-256 为 `e33e15df5547b0e4ad1a7044b54ce850a31ac4ff3cb4d45eabfce520bf3ada3b`，并从上述提交另取 `audit.cpp`。Lean 证明独立于这两个读取器。

## 本次复验范围

两套 C++ 读取器均重新编译并完整通过十棵树。358 份 Lean 源码均与过往分批记录核对。本次复编其中 15 份，包括主导入的 13 份及 `BoundMark`、`EveryTest`，所得文件与既有缓存逐字节相同。主导入其余 340 份沿用缓存。十四线增量基于编译好的十三线依赖单独通过 Lean 4.24.0。本次未从空目录全编 358 份。读者需要独立核验全部形式化证明时，使用上面的 `--build` 命令。
