# Which separated pairs does the gap-frequency moment control?

Write $g_i=a(i+1)-a(i)$ and let $f_d=f_d(N)$ count occurrences of gap $d$ at $0\le i<N$. At query $i$, let $E_i$ contain the intervals $[u,v]$ with $u<v\le i+1$ and $a(v)-a(u)=g_i$. The cumulative count $D_N$ includes both orders of every two edges whose index intervals are strictly separated. Write $D_{11}$ for the contribution from two intervals that each consist of one gap.

## An exact identity

For every $d$ such that two adjacent $d$'s occur, write $j_d$ for the index of the second one. Consecutive ordered gap pairs in A399492 are distinct, so $j_d$ is unique. Define $m_d(N)$ to be the number of $i$ with $j_d\le i<N$ and $g_i=d$. Set $m_d(N)=0$ if $j_d$ does not exist.

$$
3D_{11}(N)=\sum_d f_d(N)^3-N-6\sum_d m_d(N),\qquad 0\le\sum_d m_d(N)\le N .
$$

To prove the identity, fix $d$. At its $t$-th appearance there are exactly $t$ one-gap edges of that width, hence $t(t-1)$ ordered pairs of distinct one-gap edges. Two such edges fail strict separation exactly when they are adjacent. This subtracts both orders of one pair at each query counted by $m_d$. Sum over $t=1,\ldots,f_d$, then over widths. In particular $D_{11}(N)=O(N^2)$ if and only if $\sum_d f_d(N)^3=O(N^2)$. A quadratic bound on the full $D_N$ therefore implies the pre-existing frequency condition $\sum_d f_d(N)^2=O(N^{3/2})$ by Cauchy–Schwarz applied to $f_d^{1/2}$ and $f_d^{3/2}$.

## An obstruction from two-gap intervals

The cubic frequency bound can hold at every prefix of a positive gap word even when two-gap representations produce much more than quadratically many separated pairs. The example also satisfies strict increase of successors at repeated values, $g_0=1$, and $2\le g_i\le i+1$ for $i\ge1$.

For $m\ge4$, take $p=2m$, $t=\lfloor\sqrt m\rfloor$, $d=3p+m+2$. Concatenate the following gap blocks, in the displayed order.

| Block | Entries | Number of entries |
| --- | --- | ---: |
| Initial | $1,2,\ldots,p$ | $p$ |
| Return | $(s,p+s)$ for $s=2,\ldots,p$ | $2(p-1)$ |
| Tiles | $(p+1+k,2p+m+1-k)$ for $k=1,\ldots,m$ | $2m$ |
| Queries | $(d,d+j)$ for $j=1,\ldots,t$ | $2t$ |

The total length is $N=3p-2+2m+2t=\Theta(m)$. Each queried tile has total width $d$. Except for the $t$ appearances of $d$, each value occurs at most twice. Repeated values in $[2,p]$ have their first successor at most $p$, and their second successor is $p+s>p$. Repeated upper values $p+1+k$ have their first successor at most $p$ and their second successor greater than $2p$. Successors at $d$ are strictly increasing as well. Thus ordered adjacent pairs do not repeat. The bound $g_i\le i+1$ follows in the return block from $p+s\le p+2(s-1)$ and in the tile block from $2p+m\le 3p-1$. At the start of the query block, $d=3p+m+2\le3p+2m-1$, and its subsequent entries grow more slowly than their positions.

Before the query block every prefix of length $n$ has $\sum f^3\le4n$. Later $\sum f^3\le4n+t^3=O(n^{3/2})$ with an absolute constant, since $n\ge m$. Yet at each query $g_i=d$, all $m$ two-gap tiles are available. Of the $m(m-1)$ ordered pairs of distinct tiles, precisely $2(m-1)$ share one endpoint. Consequently

$$D_N\ge t(m-1)(m-2)=\Omega(N^{5/2}).$$

This is a family of finite gap words, not a counterexample to A399492. It isolates a requirement on a proof: controlling even a strong cubic frequency bound together with strict successor monotonicity leaves the two-gap contribution uncontrolled. More information from the step-echo recurrence or from the sizes of gaps is needed.

## The actual sequence

Running `python measure.py --limit 1048576` produces both tables in `data/`. Supply the earlier `counts.csv` using `--baseline` to repeat the nine shared checkpoints. The script compares all six ordered-pair classes against an independent enumeration at each of the first 80 queries. It verifies the displayed single-gap identity at every prefix. The width cap only discards edges whose width is above every query seen in a successful run. Encountering a larger query stops the calculation.

At $N=1{,}048{,}576$ the exact count is $D_N=1{,}166{,}531{,}951{,}708$. The six fractions for length classes $(1,1),(1,2),(1,\ge3),(2,2),(2,\ge3),(\ge3,\ge3)$ are respectively $19.29\%,16.83\%,26.26\%,5.72\%,17.93\%,13.97\%$. The frequency cube sum divided by $N^2$ is $0.614129$ to six decimal places. If $c_i$ counts the intervals in $E_i$ with at least two gaps, $\sum_{i<N}c_i^2/\sum_{i<N}g_i^2=0.375855$. The maximum $c_i/g_i$ over these queries is $38/48$ at $i=664$. Over this sample with $g_i\ge1024$ it is $746/1114$. An upper bound uniform over all future queries remains open.

## Integer square roots by query

Let $s_i$ be the ordered separated count at a single query (thus $D_N=\sum_{i<N}s_i$), $r_i=|E_i|$, and $U_i$ the number of unordered pairs of distinct intersecting closed index intervals in $E_i$. Then

$$s_i=r_i(r_i-1)-2U_i,\qquad e_i=r_i-1-\lfloor\sqrt{s_i}\rfloor\ge0.$$

The excess $e_i$ is positive exactly when $2U_i>r_i-1$. In particular,

$$a(N+1)-\sum_{i<N}\lfloor\sqrt{s_i}\rfloor=1+2N+\sum_{i<N}e_i.$$

The streaming experiment `node measure_roots.mjs 67108864` tested this integer identity at all $2^{26}$ queries. It uses the numerical endpoints of intervals and tracks overlaps by width; it agreed at all 16 common checkpoints with the independent Python implementation, which tracks separated edges by index and length. Among the $67{,}108{,}864$ queries, exactly 346 have positive excess, each of size 1. Their indices and raw counts appear in `data/root_stream_exceptions.csv`. The last observed exception was $i=35{,}149$, with $g_i=320$, $r_i=212$, $U_i=106$, $s_i=44{,}520$. At $N=2^{26}$ the exact root sum is $530{,}870{,}296{,}294$ and $a(N+1)=531{,}004{,}514{,}369$. Over $2^{25}\le i<2^{26}$ the maximum $2U_i/(r_i-1)$ restricted to $r_i\ge2$ was $2088/6417$ at $i=35{,}939{,}222$; imposing $r_i\ge4096$ gives the same maximizer. Dyadic maxima for six minimum values of $r_i$ are saved in `data/root_stream_near_threshold.csv`.

**For each fixed queried width $d$, the set of exceptions is finite.** Each nonsingleton edge of width $d$ starts with an ordered pair $(p,q)$ of positive gaps satisfying $p+q\le d$. Two different such edges have different starts, hence distinct gap pairs, so there are at most $d(d-1)/2$ of them over the entire sequence. An individual edge of width $d$ intersects at most $2d$ other edges of the same width, because their left endpoint values lie within $d$ of its left endpoint value and determine the edge uniquely. Two singleton edges of width $d$ can intersect only at the unique consecutive pair $(d,d)$. Thus $U_i\le1+d^2(d-1)$ whenever $g_i=d$. At the $t$-th query of $d$, $r_i\ge t$. It follows that any exception at width $d$ must occur by visit number $2+2d^2(d-1)$. This gives no uniform cutoff in the query index as $d$ varies.
