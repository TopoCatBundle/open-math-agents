# Which gap widths can return to a given value?

For twelve consecutive dyadic windows of the actual A399492 sequence, every newly created interval of two or more gaps was wider than **every** gap queried in the same window. The query indices run over $[T,2T)$ and the new right endpoints over $(T,2T]$, for $T=2^{14},\ldots,2^{25}$. This separation makes the return count an exact interval-covering count on those windows. Its persistence beyond the computed data is open.

## Quantities and window endpoints

Let $R_v(p)$ count intervals $[x,y]$ with $x<y\le v$ and $a(y)-a(x)=p$. Let $M_v(p)$ count the members consisting of at least two gaps. The recurrence reads $g_{j+1}=1+R_{j+1}(g_j)$. For $N=2T$ let $P=\{g_j:T\le j<N\}$, let $F(p)$ count $j\in[T,N)$ with $g_j=p$, and let $f(d)$ count $i\in(T,N]$ with $g_i=d$. The shifted endpoints matter: $g_T$ is the first predecessor and $g_N$ is the last target.

If a predecessor $p$ returns to $d$ in this block, $R_T(p)\le d-1\le R_N(p)$. Successors at repeated occurrences of $p$ are strictly increasing, so $p$ can return to a given $d$ at most once. Therefore

$$
f(d)\le L(d)=\#\{p\in P:R_T(p)+1\le d\le R_N(p)+1\}.
$$

Summing the lengths of these integer intervals gives the identity

$$
\sum_d L(d)=T+|P|+\sum_{p\in P}(M_N(p)-M_T(p)).
$$

Indeed $R_N(p)-R_T(p)=F(p)+M_N(p)-M_T(p)$.

## A sufficient geometric condition for exact row intervals

The least new multistep width is

$$m_T=\min_{T<v\le N}(g_{v-2}+g_{v-1}).$$

For fixed right endpoint $v$, every longer interval contains those final two positive gaps. Thus $m_T>\max P$ guarantees $M_N(p)=M_T(p)$ for all $p\in P$. The same conclusion needs only the vanishing of the sum of increments above, even if the numerical ranges overlap.

Under this conclusion the $k$-th occurrence of $p$ in the block has successor $R_T(p)+k+1$. Its successor row is precisely the full integer interval from $R_T(p)+2$ through $R_N(p)+1$. It follows that

$$f(d)=\sum_{p\in P}\mathbf1_{R_T(p)+2\le d\le R_N(p)+1},\qquad
L(d)-f(d)=\#\{p\in P:R_T(p)+1=d\}.$$

Equivalently, $F(d)=f(d)+\mathbf1_{d=g_T}-\mathbf1_{d=g_N}$. Substituting the interval formula and $R_N(p)=R_T(p)+F(p)$ gives a necessary balance equation for the predecessor histogram using only the initial inventory, the histogram itself and the two boundary gaps.

| $T$ | Least new multistep width $m_T$ | Largest queried width $\max P$ |
| ---: | ---: | ---: |
| 16,384 | 329 | 321 |
| 32,768 | 459 | 450 |
| 65,536 | 674 | 648 |
| 131,072 | 977 | 911 |
| 262,144 | 1,384 | 1,277 |
| 524,288 | 1,962 | 1,845 |
| 1,048,576 | 2,734 | 2,535 |
| 2,097,152 | 3,857 | 3,625 |
| 4,194,304 | 5,473 | 5,047 |
| 8,388,608 | 7,864 | 7,210 |
| 16,777,216 | 11,201 | 10,091 |
| 33,554,432 | 15,705 | 14,293 |

The preceding block at $T=8192$ shows why the condition needs checking. Its two ranges overlap on $[212,237]$. All 26 widths in that interval were queried, in 230 queries, but only 11 acquired new multistep edges; the total increment was 14. All 14 were added before the first query of the corresponding predecessor in the block. No target was skipped between successive visits to a predecessor over any of the 20 dyadic blocks on which the full row-by-row measurement was made.

As an ordered-path check, start with a copy $C=R_T$ and $p=g_T$. Increase $C(p)$ by one, replace $p$ by $1+C(p)$ (using the just-increased counter), and repeat $T$ times. This predictor uses neither later sequence terms nor composite intervals to update its state. On all six blocks from $T=16{,}384$ through $T=524{,}288$ it predicted every successor correctly, a total of 1,032,192 consecutive returns with counters reinitialized at each block. At $T=8192$ it first disagreed at $i=13{,}962$, predicting 124 against the actual 125 after 5,769 successive matches.

## The weighted inventory test

Write $A=\sum_d M_T(d)f(d)$ and $B=\sum_d M_T(d)L(d)$, summing across all candidate targets, including values never attained. Under the exact row formula the difference is $B-A=\sum_{p\in P}M_T(R_T(p)+1)$, one extra lower endpoint per distinct predecessor.

| $T$ | $A$ | $B$ | $A/B$ |
| ---: | ---: | ---: | ---: |
| 8,192 | 778,963 | 791,861 | 0.983712 |
| 16,384 | 2,239,712 | 2,260,883 | 0.990636 |
| 65,536 | 17,992,119 | 18,077,316 | 0.995287 |
| 131,072 | 51,131,692 | 51,296,868 | 0.996780 |
| 262,144 | 144,650,312 | 144,974,895 | 0.997761 |
| 524,288 | 410,224,913 | 410,906,247 | 0.998342 |

At $T=524288$, there are 1,097 predecessor widths and $\sum L=525385$. The weighted excess is 681,334, entirely from the added lower endpoints. Only 419 of that excess comes from targets with $f(d)=0$. Numerically $B/T^{3/2}=1.082400$ here. A uniform asymptotic estimate for $B$ requires additional control of $R_T$ and $M_T$.

## Reproduction

Run `python measure_returns.py` for the full return data through $2^{20}$. For every $d$ with $L(d)>0$, [return_widths.csv](data/return_widths.csv) gives $M_T(d),f(d),L(d)$. [return_windows.csv](data/return_windows.csv) includes counts of spurious candidates before the first visit, between visits, and after the last visit. A separate exhaustive enumeration of all intervals and possible predecessors through vertex 64 checks every individual row in the first six windows.

Run `node measure_return_geometry.mjs 26` for the larger endpoint test. [return_geometry.csv](data/return_geometry.csv) records both extremizers, counts actual widths in the overlap of the numerical ranges, and counts the widths with new multistep edges. The independent streaming implementation matched all common geometric fields in 20 Python checkpoints. Both implementations stop on exceeding the stated width cap.
