# A399492 中交错边对的窗口尾界

对第 $i$ 次查询，记 $d_i=g_i=a(i+1)-a(i)$，$E_i$ 为前 $i+2$ 个顶点中数值跨度等于 $d_i$ 的所有边，$r_i=|E_i|=g_{i+1}-1$。分别用 $s_i,c_i,t_i$ 记严格分离、严格交错和共享端点的有序边对数。于是 $r_i^2=s_i+c_i+t_i$，且 $t_i\le3r_i$。每个查询都含当前相邻边，故 $r_i\ge1$。

下面的两个前缀结论都无条件成立。令 $S=\sum_{i<N}r_i^2$，$D=\sum_{i<N}s_i$，$F=\sum_{i<N}\sqrt{s_i}$，$A=a(N+1)$。对 $N\ge1$，

$$
0\le S-D\le135N^{1/4}S^{3/4},
\qquad
0\le A-F\le1+8N+128A^{7/8}.
$$

因此 $D/S=1-O(N^{-1/4})$，而 $F/A=1-O(N^{-3/16})$。第二个估计允许用一阶量 $F$ 研究原猜想。要完成原题，仍需证明 $F=O(N^{3/2})$。

## 1. 窗口尾界和单次查询

对任意前缀顶点数 $P$、宽度 $d$ 和整数 $h\ge1$，定义

$$
W_{P,d,h}=\{u:u+2h+1<P,\ a(u+2h+1)\le a(u)+d\}.
$$

Yu Masumoto 的 R1 源码中，`counting` 证明内部的 `window_moment` 给出 $h^2|W_{P,d,h}|\le32d^2$，窗口从 $u$ 到 $u+2h+1$（含两个端点）。这是仅用严格递增和相邻有序步长对互异即可推出的无条件界。对所有整数 $b\ge1,m\ge0$，同一证明的 `window_tail` 给出

$$
\sum_{h=b}^{b+m-1}|W_{P,d,h}|\le64d^2\big(1/b-1/(b+m)\big).
$$

这两条局部引理在原文件中没有公开声明名。[R1 源码](https://github.com/lefttosolve2/open-math-agents/blob/71fb7fd5b673bc6473f830626d26c6fdad75d0f5/reductions/oeis-a399492.R1.lean#L240) · [原贡献](https://github.com/lefttosolve2/open-math-agents/pull/124713)

取 $P$ 个顶点的前缀，任取其中 $r\ge1$ 条同宽 $d>0$ 的边。将任意严格交错对先按起点排列，设较早的起点为 $u$、较晚的起点为 $w$。记 $w-u-1=2h+p$，其中 $p\in\{0,1\}$。四元组 $(h,u,p,\text{原顺序})$ 可复原两条边，因为已知每条边的起点和跨度就唯一确定终点。

固定整数 $b\ge1$。对 $h<b$，$u$ 只可能取所选边的 $r$ 个起点。对 $h\ge b$，因 $u+2h+1\le w$，而 $w$ 严格位于较早边的内部，有 $u\in W_{P,d,h}$。同时 $h<b+P$。两个额外比特各有两种取值。于是严格交错的有序边对数 $c$ 满足

$$
c\le4br+4\sum_{h=b}^{b+P-1}|W_{P,d,h}|
\le4br+256d^2/b.
$$

取 $b=\lceil8d/\sqrt r\rceil$，可得 **$c\le4r+64d\sqrt r$**。交错时，两条边的开区间内各含另一条边的一个端点，因此两条边都跨越至少两个步长。把上述定理只用于这些多步边，可将右侧的 $r$ 换成多步边数；该数为零时 $c=0$。从互不重复的相邻步长对到这条单次查询界的完整 Lean 证明见 [WindowTail.lean](WindowTail.lean)。下面用实数不等式推出前缀估计。

## 2. 平方和中的误差

把上界用于 $E_i$，并加上共享端点的至多 $3r_i$ 个有序边对，得

$$
r_i^2-s_i\le7r_i+64d_i\sqrt{r_i}.
$$

有 $\sum r_i\le\sqrt{NS}$。另外 $d_0=1$，$d_i=r_{i-1}+1$ 对 $i\ge1$ 成立，结合 $r_i\ge1$ 可得 $\sum_{i<N}d_i^2\le4S$。故由柯西–施瓦茨，

$$
\sum_{i<N}d_i\sqrt{r_i}
\le(\sum d_i^2)^{1/2}(\sum r_i)^{1/2}
\le2N^{1/4}S^{3/4}.
$$

又因为 $S\ge N$，这就推出 $S-D\le135N^{1/4}S^{3/4}$。

用 $(d_i,r_i)=(g_i,g_{i+1}-1)$ 两两互异还能消去相对界中的 $S$。置 $L=\sqrt{N/2}$。满足 $d_i<L$ 且 $r_i<L$ 的正整数格点至多 $L^2=N/2$ 个。剩下至少 $N/2$ 个指标，每个有 $d_i^2+r_i^2\ge L^2$。所以 $N^2/4\le\sum(d_i^2+r_i^2)\le5S$，即 $S\ge N^2/20$。

## 3. 一阶和中的误差

有 $0\le r_i-\sqrt{s_i}\le r_i$。另一方面，把 $r_i^2-s_i$ 除以 $r_i+\sqrt{s_i}\ge r_i$，得

$$
r_i-\sqrt{s_i}\le7+64\min(r_i,d_i/\sqrt{r_i}).
$$

取任意实数 $X>0$，令 $L(d,r)=\min(r,d/\sqrt r)$。若 $r\ge X^2$ 或 $d\ge Xr$，则 $L(d,r)\le d/X$。其余 $(d,r)$ 落入 $0<d<X^3$、$0<r<X^2$ 的矩形。矩形内的正整数格点至多有 $X^5$ 个，每点只出现一次，每次的费用小于 $X^2$。因此

$$
\sum_{i<N}L(d_i,r_i)\le a(N)/X+X^7.
$$

取 $X=A^{1/8}$，利用 $\sum_{i<N}r_i=A-N-1$ 及 $a(N)\le A$，得到 $A-F\le1+8N+128A^{7/8}$。上节同样的格点计数还给出 $\sum(d_i+r_i)\ge(N/2)\sqrt{N/2}$，而 $\sum(d_i+r_i)\le2A$，故 $A\ge N^{3/2}/(4\sqrt2)$。从而 $(A-F)/A=O(N^{-3/16})$。

若按实验程序取 $F_{\rm int}=\sum_{i<N}\lfloor\sqrt{s_i}\rfloor$，则 $0\le F-F_{\rm int}<N$，相对误差阶保持为 $O(N^{-3/16})$。

**核验范围。** Lean 4.33.1 已独立编译 `StepEchoWindow.crossing_sqrt`（单次查询界）和 `StepEchoWindow.grid_loss`（正整数格点矩形分拆）。两条声明的公理依赖均为 `propext`、`Classical.choice`、`Quot.sound`。两个前缀渐近率以及取整误差的推导见上文。

## 4. 格点估计能改善到什么程度

只保留相邻步长对互异以及相邻查询来自同一条轨道，$\sum L(d_i,r_i)$ 的 $A^{7/8}$ 指数可以达到。取充分大的整数 $m$，以区间 $[m^3,2m^3)$ 的 $m^3$ 个整数和区间 $[m^2,2m^2)$ 的 $m^2$ 个整数作为二分图的两侧，跨组的每一对顶点都连两个方向的有向边。每个顶点出入度相同，整张图连通，故存在经过每条边恰一次的欧拉回路。把依次到访的顶点标签作为步长 $g_i$，并记 $d_i=g_i,\ r_i=g_{i+1}-1$。

从大标签走到小标签的 $m^5$ 步均满足 $r_i\asymp m^2,\ d_i\asymp m^3$，每步的 $L(d_i,r_i)\asymp m^2$。全回路的步长总和 $A_*=\sum_i d_i\asymp m^8$，而 $\sum L(d_i,r_i)\gtrsim m^7\asymp A_*^{7/8}$。还可加入以 $[h,2h)$ 为标签的双向完全图，其中 $h=\lfloor m^{8/3}\rfloor$，用一对反向桥边保持连通及度平衡。该补充贡献 $\asymp h^2$ 步和 $\asymp h^3$ 的总宽度。合起来 $N\asymp m^{16/3}$、$A_*\asymp m^8$，原先的 $m^5$ 步仍给出 $\sum L/A_*\gtrsim N^{-3/16}$。

这个轨道只检验辅助费用 $L$ 的上界。实际序列还要求 $r_i=|E_i|$，若要进一步改善真实的 $A-F$，可以利用这条递推关系，或直接改进费用 $L$ 对每次损失的估计。
