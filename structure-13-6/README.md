# L3　十三选六最优比较网络的结构分类

> **后续证明**　十三选六最优类的可靠下界为 **1,458,589,261**，精确总数未知。十四选六至少四个分量，已验证 4,445 个不同类。十三选六去一及十四平分补一的任意切口至少失败 8 行、11 行，均未证可达。下文及原 ZIP 记录本篇发表时的结果。 [最新论文](../selection-bounds/bounds-zh.pdf) · [复验入口](../selection-bounds/README.zh-CN.md) · [项目总览](../README.zh-CN.md)

十三条输入，预先固定六条输出承载最大六项，组内无序，无辅助线。门 `a:b` 将小值送到 a，大值送到 b，成本为比较器总数。由 L1 最优值为 30。本文按有色端口有向无环图同构分类。允许输入改名、独立门换序、单门翻转后同步交换后缀线名和出口标记。保留时间方向与小大极性。

**全体有唯一构造，精确总类数仍未知。** 任意最优网按确定规则至多删三条极值路径，另至多擦一道固定置换，即落入十到十二线的已编号核库。逆向由类型、核和槽元组唯一恢复，十型均非空。每个合法码给一个完整同构类，每类恰有一个合法码。还可将全部网络统一归到十线选四、五、六，最坏需保留 21 门，且有紧例。本篇独立给出的基础下界为 **799,766,359**，上界小于 $2^{93}$。

## 获取与快速核验

在仓库的 `structure-13-6` 目录或 [L3 压缩包](https://github.com/alenlili/selection-network-13-6/raw/main/structure-13-6/selection-network-L3.zip) 解出的 `selection-network-L3` 目录内运行。Python 3.10 以上，无需下载第三方包。

~~~shell
python -B replay.py manifest
python -B replay.py local
~~~

第一条逐项比对 SHA-256。第二条检查十型见证、地址上界、六线库、三删紧例和构造往返。只做这两项无需编译。

## 数学结果

|阅读入口|可以查到的结论|
|---|---|
|[分类定理与十型表](CLASSIFICATION.md)|对象、等价、必要与充分条件、无重复生成、21 门紧例、95 位稀疏地址与 93 位计数上界|
|[有限证明](PROOFS.md)|两侧最长纯路径各为三或四、首层下界、短路二择一、L1 剖面依赖、核图覆盖与编号|
|[六线起点库](SIX.md)|另一组确定删法，31,356 个小起点，适合不用大核图时核对|
|[首两层与三交叉刚性](STRUCTURE.md)|2,199 个候选中恰 875 形可行。至少两交叉共 7,645,209 个整图类。三交叉恰三种 23 门结构，各接相同的 195 种尾部|
|[最大固定极性前缀](FOREST.md)|唯一最大下闭部分是二分森林，至多一个三度点，直径至多六，且源门数至少比第二层交叉数多三|
|[四线局部前缀](structure/handoff/THEOREMS.md)|18 种局部像的精确剩余代价，26 种可延至最优的开口图，低端链的位置与层号限制|
|[子族计数](COUNTING.md)|低四门族恰 90,103,659 类，取大树与平衡替换的交集和去重，另列依赖三线排序器覆盖的附加数值|
|[十四线应用](APPLICATIONS.md)|十四选六至少两个可删输入，两个闭合分量。最小值允许落点为一、二、至少三处时分别需 35、34、33 门。平分的两门重叠代价为 34，并推出十三线逐切口的覆盖性质|

最早层表给出了前缀形状的精确计数。十型给出了完整图的分解和合法码，类型内含大量整图。小核数、余图节点数、有序路径数、地址容量、某个子族或几个分量的类数均不能替代全体精确类数。

## 查一张网络、取一个代表

在本目录运行。Python 3.10 以上，保留断言，只用标准库。给定网络按零起线号，每行 30 个 `a:b`，空格分隔。程序从重量六单行读出固定组。若要求原门表直接连到给定物理输出，需再对照该组。规范代表默认最后六条线入选，可以整体改名到任意指定组。

~~~powershell
python -B classifier/catalog.py types
Get-Content classifier/witnesses.txt -TotalCount 1 | python -B classifier/catalog.py compact
Get-Content classifier/witnesses.txt | python -B classifier/catalog.py compact | python -B classifier/catalog.py expand
~~~

`compact` 返回类型、规范核门表和逆向槽，`expand` 检查并反解。比较两张合法门表的规范结构码即可判等。错误输入得到含 `invalid` 的记录。可直接读取[十份门表](classifier/witnesses.txt)和[带核号的详细记录](classifier/witnesses.jsonl)。

使用整数地址或按号生成须先编译索引。为适配仓库单文件限制，十线 21 门核图以 [quick10.bin.xz](kernels/quick10.bin.xz) 存放。构建 `index`、`kernels` 或 `all` 时自动用 Python 标准库 `lzma` 解压到 `kernels/quick10.bin` 并校验，需另留约 106 MB。解压后 SHA-256 为 `020bdb492f9ec4673bd924bd380c4cbe4e5a8920d36142916a859f20546d253d`。已解压的副本会先校验再复用。

以下为 PowerShell 示例，g++ 支持 C++14，可用环境变量 CXX 指定。`--native` 只优化本机处理器，移至其他机器时应重编。建议一次只运行一条命令。

~~~powershell
python -B build.py index --native
'00001b362ae7c4b86c527df4' | python -B classifier/atlas.py get
Get-Content classifier/witnesses.txt -TotalCount 1 | python -B classifier/atlas.py number
python -B classifier/catalog.py family L4 67943 --limit 1
python -B classifier/catalog.py children L3H3L3 1017234098740 --limit 1
~~~

`family` 生成整类代表，`children` 仅生成逆接的第一层。默认取单个核、最多一条，`--end` 是右开核号上界，`--limit 0` 表示穷尽所选区间。地址固定为 24 个十六进制字符，含空号。分批遍历是精确生成方法，本文未实施全地址扫描。

## 复验

以下四项无需编译，读取包内原始数据。`manifest` 校验内容，`local` 检查分类与代表，`layers` 重建候选、检查所有见证与否定记录、等像归约、交叉图和尾部分解，`adjacent` 核对十四线应用中的构造与闭合分量。

~~~powershell
python -B replay.py manifest
python -B replay.py local
python -B extras.py layers
python -B extras.py adjacent
~~~

|进一步核验|构建分组|运行命令|
|---|---|---|
|主定理的有限排除及四线平分树|proof|`python -B replay.py proof`|
|十型数字地址往返和生成|index|`python -B replay.py numbers`|
|小核覆盖、计数与底网目录|index、kernels|`python -B replay.py counts`|
|互斥下界的表格及链索引|index|`python -B summarycheck.py --primary`|
|按指定形重放否定|layers|`python -B verify/check_negative.py 3-031524`|
|重算交叉图的有序总数及逐形计数|layers|`python -B extras.py cross`|
|十四线排除|adjacent|`python -B extras.py exclusion`|
|四门路径交格和树形的独立重建|families、proof|见[计数重放](COUNTING.md)|

构建一组用 `python -B build.py 组名 --native`，或用 `python -B build.py all --native` 串行编译全部。大项可能需要数十分钟或更多，超限、中断、非零退出或缺少终止标志均不能作为排除。`SHA256SUMS.txt` 包含源文件、证明、数据和指定记录，排除可执行文件、临时构建目录、解压缓存、ZIP 和清单自身。请保留各目录中的 `run` 文件及二进制核表。

## 证据范围

* 分类双射、十型见证、最坏余门紧性、六线库、核图计数、极值与首层下界、三交叉刚性、至少两交叉的逐形计数、四线局部表和十四线定理均经独立复核。森林部分有独立纸面核验。基础最优值和必要剖面使用已有证明。
* [首两层表](structure/short/handoff/layers.tsv)的 875 个正例全量核验。1,324 个否定中，零交叉 98 个与至少两交叉 907 个均有独立覆盖。单交叉 319 个由 61 个等像归约和 258 个直接搜索组成，独立搜索另核准其中 57 个四源门否定。整表无未决项，未对每一单交叉否定另做第二遍独立穷尽。
* 主下界不依赖三线排序器的余图。本篇附加论证所用的全覆盖未获独立确认，219,431 个顶点中仅 23,082 个已确认完整闭合，详见[计数第四节](COUNTING.md)。未取得十四线整图的全体类数。

## 与既有工作的关系

本工作沿用本项目 [L1 的最优值与证书](https://github.com/alenlili/selection-network-13-6/tree/5b0d387) 和 [L2 的十四选六构造及下界](https://github.com/alenlili/selection-network-13-6/tree/5cb923e)。所研究的改进在于给出这些最优网的具体结构、唯一分解、精确的局部分类和有条件成本。

* 端口图同构与操作等价可参照 [Haslop 2020，命题 26](https://www.szi.uni-bremen.de/wp-content/uploads/2020/03/thesis_compressed.pdf#page=75) 和 [Oliveira 的 SNpy 枚举规范](https://github.com/mvsoliveira/SNpy/blob/766ee09b7db39078ef8397dd09eb18767256358c/selection-paper/insertion/second-programs/enumeration_specification.md#L14-L19)。本包给出带输出组版本的直接证明。
* 无同构重复的构造路径有 [McKay 1998](https://users.cecs.anu.edu.au/~bdm/papers/orderly.pdf#page=6) 的一般理论。[Tomar 命题 8.2](https://www.mefyi.com/papers/selection-networks-three-four-largest/selection-networks-three-four-largest.pdf#page=13) 已按首次遇零划分两槽测试，[SNpy 插线程序](https://github.com/mvsoliveira/SNpy/blob/766ee09b7db39078ef8397dd09eb18767256358c/selection-paper/programs/selins4.cpp) 已使用多槽及先后约束。[Oliveira](https://arxiv.org/pdf/2612.27521v1) 与 [SNpy 的双重量分类](https://github.com/mvsoliveira/SNpy/blob/766ee09b7db39078ef8397dd09eb18767256358c/selection-paper/insertion/class-counts/counts.txt) 是相关先例。本项目的具体结论是十三选六最优预算下的两极路径限制、十种规范删序及其紧界、首两层与统一尾部等。未对通用技巧主张首创。
* 十四路平分见证及部分小规模对照取自 [Oliveira 的 SNpy 见证库](https://github.com/mvsoliveira/SNpy/tree/766ee09b7db39078ef8397dd09eb18767256358c/selection-paper/networks/one-sided)，随附[原许可](halver/handoff/SNpy-LICENSE.txt)。两个十四选六分量的种子取自 L2。其余证据均在本地供复核。
