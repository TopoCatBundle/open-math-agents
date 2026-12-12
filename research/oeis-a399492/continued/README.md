# A399492：分离区间怎样决定下一步

2026-12-12。本轮得到原猜想的一个**充要判据**，并排除了一条只依赖步长频数的证明路线。原题 $a(n)=O(n^{3/2})$ 仍然开放。上轮的二阶矩判据及两份 Lean 源码可作对照。[上轮源码和数据](https://github.com/TopoCatBundle/open-math-agents/commit/5765cf61a91dad3e11c2c139796a4b9e1e02bdc4) · [LeftToSolve 题面](https://lefttosolve.com/p/oeis-a399492) · [OEIS 原题](https://oeis.org/A399492)

## 充要判据

令 $g_i=a(i+1)-a(i)$。在顶点 $0,\ldots,i+1$ 中，设 $r_i$ 为数值跨度等于 $g_i$ 的区间数，$s_i$ 为其中严格分离的**有序**区间对数。原递推是 $g_{i+1}=1+r_i$。记

$$F_N=\sum_{i<N}\lfloor\sqrt{s_i}\rfloor,\qquad A=a(N+1).$$

**$F_N/A\to1$，所以原猜想等价于 $F_N=O(N^{3/2})$。** 上轮要求 $\sum s_i=O(N^2)$，由柯西–施瓦茨可以推出这个新条件。新的表述保留了原问题对偶发大值的容忍度。

更精确地，令 $b_i=r_i(r_i-1)-s_i$，即不同区间相交或接触的有序对数，$\delta_i=r_i-1-\lfloor\sqrt{s_i}\rfloor$。则

$$
A=2N+1+F_N+\sum_{i<N}\delta_i,
\qquad
\delta_i>0\iff b_i\ge r_i,
\qquad
r_i\delta_i\le b_i .
$$

这三条在原数列的定义上通过 Lean 4.33.1 编译和公理审计。对任意 $D\ge1$，整个无穷序列中，满足 $g_i\le D$ 的例外次数为 $O(D^2\log(2+D))$，累计缺额为 $O(D^2\log^2(2+D))$。关键是同时计算所有宽度 $d\le D$：两个等宽区间若交错，四个端点就同处一个数值宽度 $2D$ 的窗口，给定前三个端点即可确定第四个。配合大宽度的局部估计，得到无条件的相对误差 $O(N^{-3/14}\log^{2/7}(2+N))$。这个全局渐近界及下节的无穷构造有书面证明，Lean 文件分别验证了所列整数恒等式、窗口尾界、交错计数和局部密度引理。[整数恒等式](SeparatedRoot.lean) · [跨宽度证明](FixedWidth.md) · [窗口尾界](WindowTail.md) · [局部密度](LocalPacking.lean)

## 前 67,108,864 次查询

直接由递推生成数列，用整数平方检验取整结果。在 $0\le i<2^{26}$ 中，$g_{i+1}=2+\lfloor\sqrt{s_i}\rfloor$ 仅有 **346 次**例外，每次真正步长都比右侧大 1。例外涉及 37 种宽度。最后一次为 $i=35149$，此时 $g_i=320$，$r_i=212$，有 106 对无序重叠，$s_i=44520$，整数平方根为 210。

| 查询数 $N$ | $a(N+1)$ | $F_N$ | 累计缺额 $A-2N-1-F_N$ |
| ---: | ---: | ---: | ---: |
| 1,048,576 | 1,034,554,293 | 1,032,456,794 | 346 |
| 33,554,432 | 187,709,621,332 | 187,642,512,121 | 346 |
| 67,108,864 | 531,004,514,369 | 530,870,296,294 | 346 |

两种独立计数算法在前 $2^{20}$ 次查询内的 16 个共同检查点一致。更长范围使用流式算法，每次都检查平方根与精确递推恒等式。每个固定宽度的例外已证明有限，但仍可能有新的大宽度产生例外。[全部例外](data/root_stream_exceptions.csv) · [分段最接近例外阈值的查询](data/root_stream_near_threshold.csv) · [分离边对长度分布与频数恒等式](frequency_obstruction.md)

## 一个能逐块检查的机制

取 $T\ge1$，查询下标为 $T\le j<2T$，记

$$
M_T=\max_{T\le j<2T} g_j,\qquad
m_T=\min_{T\le j<2T}(g_{j-1}+g_j).
$$

在 $T=2^{14},2^{15},\ldots,2^{25}$ 这 12 个连续二倍块上，均观察到 **$m_T>M_T$**。第一个块为 $329>321$，最后一个块为 $15705>14293$。紧邻的前一块 $T=8192$ 则有 $212<237$，实际新生了 14 条宽度被查询到的多步边。[全部块的极值与位置](data/return_geometry.csv)

任何在块内新增、右端点为 $j+1$ 的多步区间都至少包含最后两个步长。因此，只要 $m_T>M_T$，任何本块要查询的宽度 $p$ 在块内新出现的表示都只能是单步。记 $R_T(p)$ 为截至顶点 $T$ 已有的宽度 $p$ 的边数，$f(p)$ 为该宽度在本块的查询次数。这个块里，$p$ 的第 $t$ 次查询的后继就精确等于 $1+R_T(p)+t$。固定 $p$ 的全部后继是一段连续整数，其首尾为 $R_T(p)+2$ 和 $R_T(p)+f(p)+1$。从几何条件到计数更新的单步与整块公式均通过了 Lean 4.33.1 编译和公理审计。[形式证明](FrozenBlock.lean) · [回访计数与逐宽记录](data/return_windows.csv)

实际复算时，每块只读入 $g_T$ 和块首的 $R_T$，随后按当前宽度将计数加一，再取一加更新后的计数为下一步。这个独立算法在上述 12 个块中的前六个逐项恢复了 **1,032,192 个后继步长**，每块开头重新初始化。对 $T=8192$ 的对照块，它在 $g_{13962}$ 处首次给出 124，完整递推给出 125。即使块内不新增多步表示，开头已有的表示仍会导致取整例外，下标 $i=35149$ 的查询就是一例。[逐块复算与对照](ReturnWindows.md)

还可直接追踪取整例外。对块内查询的固定 $p$，新增的等宽边都是单步，绝不与另一条边严格交错。它只可能触及两类旧边：块首第一步触及一条结束于 $T$ 的旧边，或块内连续的两个步长恰为 $(p,p)$。同宽边的给定终点只对应一个起点，全序列的步长对 $(p,p)$ 也至多出现一次。因此从块首到任意一次查询，该宽度的无序重叠对数至多新增两对，而边数随每次查询加一。

这个条件还解释了上一节充要判据和旧二阶矩判据的关系。若能证明充分大的二倍块均有 $M_T\le C m_T$（某个固定 $C$ 即可），则 $TM_T\le C\sum_{T\le j<2T}(g_{j-1}+g_j)\le 2C a(2T)$。于是**在这个附加条件下**，原猜想还反过来推出 $M_T=O(\sqrt T)$，进而 $\sum_{i<N}s_i=O(N^2)$。实验支持的块结构给出了一条排除下节反例的条件，仍需证明该结构和整体增长上界。

## 哪一种证明路线被排除了

构造了一条数列，具有 $a(n)=\Theta(n^{3/2})$、最大步长频数 $O(\sqrt n)$，并且同一步长的历次后继严格递增。它对无限多种指定宽度的每一次查询都执行原题的精确递推，但只数这些查询中的三步区间，沿无穷多个前缀就有 $\sum s_i\ge cN^{5/2}$。所以要从频数控制分离对，还必须用到**其他宽度的查询何时允许序列回到当前宽度**。[完整构造和证明](selective_echo_obstruction.md) · [有限构造的逐步验证](data/construction.csv)

这把下一步缩小到一个具体条件。若 $i\ge1$ 且 $g_i=d$，其前驱宽度 $p=g_{i-1}$ 在顶点 $0,\ldots,i$ 中必须恰有 $d-1$ 个表示；同一 $d$ 各次回访的前驱 $p$ 全都不同。在反例的一个可复现前缀中，重访需要后继取 $5120$，按前驱的实际表示数只能得到 $105$。研究这些回访发生时已经累积了多少个多步表示，直接关系到 $F_N$ 的一阶上界。即便最终证明 346 次之后再无例外，仍须控制 $F_N$ 的增长。

## 复算

在本目录运行以下命令。最后一条生成反例族，其余命令使用 A399492 本身。若使用 GitHub 研究分支，可在第一条命令末尾加上 `--baseline ../counts.csv`，核对上轮的九个共同前缀。

```text
python measure.py --limit 1048576
node measure_roots.mjs 67108864
python measure_returns.py
node measure_return_geometry.mjs 26
python check_construction.py --output data/construction.csv
```

Lean 使用 4.33.1，题库依赖固定于 `9097e2f90e66d2f6244209cb1c07f7120d17ec53`。从本研究分支的仓库根目录开始，使用已完成 `tools/oma.sh setup` 的 Bash 环境。先运行上轮的两项本地检查，以便为 `SeparatedRoot.lean` 编译所需的研究模块。其他四份 Lean 源码只依赖 Mathlib。

```bash
export OMA_FC="${OMA_FC:-$PWD/.oma/formal-conjectures}"
notes="$PWD/research/oeis-a399492/continued"
OMA_LINT_MERGED=1 tools/check.sh reductions/oeis-a399492.R4.lean .oma/recheck-R4.json
env -u OMA_CHECK_GIT_SOURCE OMA_LINT_MERGED=1 tools/check.sh proofs/oeis-a399492.R4.H2.lean .oma/recheck-H2.json
cd "$OMA_FC"
lake env lean -DautoImplicit=false "$notes/LocalPacking.lean"
lake env lean -DautoImplicit=false "$notes/WindowTail.lean"
lake env lean -DautoImplicit=false "$notes/WidthCosts.lean"
lake env lean -DautoImplicit=false "$notes/FrozenBlock.lean"
lake env lean -DautoImplicit=false "$notes/SeparatedRoot.lean"
```
