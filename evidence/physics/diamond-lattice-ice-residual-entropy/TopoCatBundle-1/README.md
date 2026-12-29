# A lower bound for cubic ice by conditioning two paths

For the [diamond-lattice ice problem](https://lefttosolve.com/physics/p/diamond-lattice-ice-residual-entropy), the configuration constant per oxygen satisfies

$$
\boxed{1.507158224825 \le w \le 1.50984}.
$$

The new result is the **lower** endpoint. It improves the proposed lower bound 1.507149660061 in [#400918](https://github.com/lefttosolve2/open-math-agents/pull/400918) by 0.000008564764. The upper endpoint is quoted from [detochenko's accepted certificate #388870](https://github.com/lefttosolve2/open-math-agents/pull/388870), as recorded on the problem page. The program recomputes only the lower endpoint. The exact value remains open.

## What changed

I adapted the finite graph and parts of the contraction code from [remuonageru's #400918, revision 8c82ea07](https://github.com/lefttosolve2/open-math-agents/pull/400918/commits/8c82ea071c755cfe4cfce637414569108e052594) under Apache-2.0. I use that submission's angle-doubling inequality, proved again below. Its 757-site graph has been changed to a 763-site graph with 1,293 bonds.

Two extra paths across the central cut would both have to be tracked through the most expensive part of the calculation. Instead I sum over their four joint states, reusing the two outer contractions. This also changes the parity rule that determines the omitted bit at each cut. Binary64 arithmetic with binary32 storage at just the widest cuts and three checkpoints reduces the rounding allowance.

For comparison with the old list, number its rows from zero. I added the bonds 156–232, 270–306 and 414–477 and removed the boundary path 453–462–463–464. I joined 301 to 302 via a new site. Five more sites form a chain with attachments to 365, 367 and 369. The two paths summed separately connect 362 to 416 and 373 to 429, each via a new degree-two site. The full list in this submission is sufficient to reproduce the result. The geometric search and previous numerical bounds play no role in the lower certificate.

## 1. Finite-volume identity

Index cells by $(a,b,k)$ modulo $n$, with sites $A_x,B_x$ and bonds from $A_x$ to $B_{x+u}$ for $u=0,e_1,e_2,e_3$. This is the diamond graph (see [Chen and Ran, Appendix A.2](https://arxiv.org/pdf/2608.07613#page=11)). There are $N=2n^3$ sites. Write $E$ for all bonds, $F\subseteq E$ for the available bonds, and set

$$
Z(F)=\sum_{\substack{S\subseteq F\\\deg_S(v)\text{ even for all }v}}3^{-n_2(S)},
\qquad n_2(S)=|\{v:\deg_S(v)=2\}|.
$$

Give each edge a sign $s_i$ for its orientation relative to $A$ to $B$. The local two-in, two-out indicator is

$$
\frac38\left(1-\frac13\sum_{i<j}s_i s_j+s_1s_2s_3s_4\right).
$$

On multiplying and summing over signs, the two ends must select the same edge set. Every surviving $S$ has even cardinality by summing degrees on the $A$ side. Since $|S|=n_2(S)+2n_4(S)$, the minus signs cancel. The orientation count is $2^{2N}(3/8)^N Z(E)=(3/2)^N Z(E)$. This is the Nagle expansion (see [Appendix C.1](https://arxiv.org/pdf/2608.07613#page=14)).

## 2. Insertion inequality

Let the site angles $\theta_x$ be independent and uniform modulo $2\pi$. For a bond $g=xy$, write $C_g=\cos\theta_x\cos\theta_y$ and $S_g=\sin\theta_x\sin\theta_y$. Put $W_g=C_g+S_g$ on $F$ and $W_g=C_g$ elsewhere. Then

$$
 Z(F)=(8/3)^N\,\mathbb E\prod_{g\in E}W_g(\theta).
$$

At a site with zero or four sine factors the moment is $3/8$. With two it is $1/8$, and with one or three it vanishes.

For two distinct unavailable bonds $e,f$, let $\phi$ be an independent copy of $\theta$ and define $D_g=S_g(\theta)C_g(\phi)-C_g(\theta)S_g(\phi)$. Expanding gives

$$
2[Z(F+e+f)Z(F)-Z(F+e)Z(F+f)]
=(8/3)^{2N}\mathbb E\left[D_e D_f\prod_{g\ne e,f}W_g(\theta)W_g(\phi)\right].
$$

At each site let $\alpha=\theta+\phi$ and $\beta=\theta-\phi$ modulo $2\pi$. They are independent uniform angles since joint Fourier frequencies $(m,n)$ average to zero unless $m+n=m-n=0$. Use superscripts $+,-$ for the sine and cosine of $\alpha,\beta$, respectively. The three types of doubled factors are

$$
D_{xy}=\tfrac12(s_x^+s_y^-+s_x^-s_y^+),
\qquad
W_{xy}(\theta)W_{xy}(\phi)=
\begin{cases}
\tfrac12\sum_{\sigma=\pm}(c_x^\sigma c_y^\sigma+s_x^\sigma s_y^\sigma) & xy\in F,\\
\tfrac14(c_x^++c_x^-)(c_y^++c_y^-) & xy\notin F .
\end{cases}
$$

Each expanded monomial has a nonnegative coefficient. Its expectation vanishes if either exponent at any angle is odd, and is nonnegative otherwise. This proves log-supermodularity, including when $e,f$ share a site. Consequently a bond's insertion ratio is increasing in the background set. Multiplying successive ratios proves for $F\subseteq H$ and $R\cap H=\varnothing$ that

$$
 Z(H\cup R)/Z(H)\ \ge\ Z(F\cup R)/Z(F).
$$

Adding more bonds to the numerator can only increase it.

## 3. From one insertion to the infinite lattice

Insert all four bonds at each $A$ in lexicographic order of $(2b+k,-k,a)$, using representatives in $[0,n-1]^3$. In the covering lattice this is a translation-invariant ordering. In the finite graph in the program, all $A$ sites other than the origin precede it. Let $R$ be the three listed bonds at the origin and $F$ be the rest of that graph, including the two additional paths. At all but $O(n^2)$ cells the translated graph fits inside the representatives without crossing a periodic boundary. At each such insertion all of $F$ is already present and $R$ is being added. Other insertions have ratio at least one. Telescoping from $Z(\varnothing)=1$ and taking the $1/(2n^3)$ power therefore gives

$$
 w \ge \frac32\sqrt{\frac{Z(F\cup R)}{Z(F)}}.
$$

For completeness, every insertion of one bond has ratio at most two. Indeed its ratio in the largest background is exactly two by complementing even subgraphs of the full four-regular graph. Tile the periodic box by disjoint free boxes of side $m$ and delete the bonds between them and those incident on the leftover cells. This changes $\log Z$ by at most $O(n^3/m+mn^2)\log 2$. For fixed $m$, the free-box sum factorizes, so the limsup and liminf per site differ by $O(1/m)$. Let $m$ tend to infinity.

## 4. Computing the two sums

In §3 write $A=Z(F)$ and $Z(F\cup R)=A+B/3$. With the origin factor omitted, $A$ is the sum with none of its three edges selected and $B$ the sum with two selected. Every other site contributes $1,0,1/3,0,1$ at degrees $0,1,2,3,4$.

In the list WITNESS, the first three integers are $(k,a,b)$. A zero mask denotes a $B$ site. An $A$ mask selects offsets $e_1,e_2,e_3,0$ with bits $1,2,4,8$. The program checks uniqueness, valid endpoints, the insertion order, and the extra paths in BRIDGES. Each extra middle site has degree two in the available graph. Its incident bits must agree. For flags $(i,j)$ their middle sites contribute $3^{-i-j}$, and the flags are added to the degrees at the respective endpoints. The four cases are disjoint and exhaustive.

Sweep the base list from each end to the origin. A cut table holds the sum over internal bits for each assignment on the crossing bonds. The update groups incoming assignments by weight, adds the fixed path bit and outgoing weight, then applies the indicated site factor. Outer cuts before either path endpoint have identical values in all four cases and are saved once on each side.

The XOR of crossing bits equals the XOR $p$ of all fixed path bits encountered, by summing the processed degrees modulo two. Initially $p=0$. One wire can therefore be left implicit. To exchange it with an explicit bit $x$, the new explicit bit must equal $x\mathbin{\mathrm{xor}}p\mathbin{\mathrm{xor}}q$, where $q$ is the parity of the other explicit bits. The code swaps the two slices exactly when $p\ne q$. It makes the exchange before consuming an implicit wire. At the first omission the two slices have disjoint support, so adding them incurs no error.

At the join both sides omit the same crossing bond, and both have $p=i\mathbin{\mathrm{xor}}j$. After matching all other crossing bits, their implicit bits agree exactly when the combined degree at the origin is even. This leaves one case at degree zero and three at degree two. Summing the corresponding products gives the two branch sums. The factors $3^{-i-j}$ are applied with exact fractions.

## 5. Rounding certificate

Run with assertions enabled, Python 3.12 and NumPy 2.2.6. Assume IEEE round-to-nearest binary32 and binary64. The only arithmetic on nonexact real values consists of nonnegative sums and products. The program verifies that the stored double for $1/3$ has relative error $-2^{-54}$. Use unit roundoffs $u=2^{-24}$ and $v=2^{-53}$.

* Before conversion to binary32, every nonzero input is checked to lie in $[2^{-120},2^{110})$. This applies to each new wide block and all three saved tables. Other copies at the same precision are exact. Converted values are at most $2^{110}$ and positive ones are at least $2^{-120}$.
* A side has fewer than 420 sites. Each update has total coefficient at most four per output (two units and six thirds). Each positive contribution has coefficient at least $1/3$. Starting from one or a checked conversion, even 420 consecutive double updates remain normal. In detail, $2^{110}4^{420}=2^{950}$ and $2^{-120}3^{-420}>2^{-787}$. The accumulated factors from at most 4,200 double errors lie between $1/2$ and $2$. Intermediate sums before division have at most six terms and ample exponent headroom. The right table is also range-checked before the join.
* A local update uses at most five additions of third-weight terms, one coefficient approximation, one multiplication and two additions of unit terms. Ten double roundoffs per processed vertex suffice. Each cut with 28 bonds stores 27 explicit bits in binary32. Smaller cuts use binary64. The two sweeps together encounter at most $C=148$ such cuts per branch, counted from the graph. Two outer checkpoints and the saved left join table cost at most three more binary32 roundings.
* Join products are computed in binary64. Positive products lie between $2^{-240}$ and $2^{220}$. Each block contains at most $2^{20}$ products. With at most 27 explicit shared bits there are at most $3\cdot 2^7$ blocks per sum. Even sequential summation and the product rounding fit within $2^{21}$ double errors along any contribution. No sum approaches overflow.

Let $L=761$ be the base list length and take

$$
 \epsilon=(C+3)u+(10L+2^{21})v.
$$

Distribute the rounding factors through each positive sum. On every resulting term the sum of absolute local relative bounds is at most $\epsilon$, so the multiplicative factor lies in $[1-\epsilon,1/(1-\epsilon)]$ by the product inequality $\prod(1-x_i)\ge1-\sum x_i$. The four branch sums are combined exactly with nonnegative coefficients, preserving both bounds. Thus for computed dyadic sums combined into $\widehat A,\widehat B$,

$$
 w^2 \ge \frac94\left(1+(1-\epsilon)^2\frac{\widehat B}{3\widehat A}\right).
$$

The program floors the square root at twelve decimal places using integer arithmetic. The submitted lower endpoint leaves one unit in the twelfth decimal place for platform differences in summation order. The verifier compares the output with the claim as exact rationals.

I used OpenAI Codex for the argument, implementation and tests. In a separate check I compared the local updates with integer weights and tested the two-sided sweep on a ring with chords and two additional conditioned paths. Across 24 vertex orders, all four branches and both sums agreed with exact enumeration to relative error below $10^{-6}$. The proof of the bound uses the rounding estimate above, independently of those tests.
