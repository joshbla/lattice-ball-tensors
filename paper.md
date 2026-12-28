# Rank and Border Rank of Centred Lattice Ball Tensors

**Author:** Joshua Blake Smith, Independent Researcher, Utah, USA ([ORCID](https://orcid.org/0009-0002-2220-1287))
**Published:** 2026-12-27, version 1
**DOI:** [10.5281/zenodo.25700937](https://doi.org/10.5281/zenodo.25700937)
**License:** [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
**Formats:** [Web (HTML)](https://joshbla.github.io/lattice-ball-tensors/) | [Published PDF](https://joshbla.github.io/lattice-ball-tensors/paper.pdf) | [Markdown](https://joshbla.github.io/lattice-ball-tensors/paper.md) | [LaTeX source](https://joshbla.github.io/lattice-ball-tensors/paper.tex)
**Code and Lean 4 proofs:** [GitHub](https://github.com/joshbla/lattice-ball-tensors) | [Zenodo record](https://doi.org/10.5281/zenodo.25700937)

## In brief

How many simple products does it take to build a ball? Centre a ball of positive integer radius $R$ at the origin of a $d$-dimensional grid. Within its bounding box, write 1 at every lattice point inside or on the ball and 0 elsewhere. This array is the lattice ball indicator tensor $T_{d,R}$.

Take one list of numbers per axis. At each grid point, multiply the corresponding numbers together. **CP rank** counts how many such products you need to add up to get the array exactly. **Weighted Waring rank** asks the same question with one list repeated across all axes in each product and a weight for each product. **Border rank** asks how few products suffice if the sum only has to come arbitrarily close.

Radius 3 summary diagrams over the complex numbers (outlined caps show the range still open between proven bounds; grouping seven axes into three for rows and four for columns gives a matrix of rank 9, while a Koszul flattening proves border rank 10; in six dimensions, eight products suffice in the limit, but an exact sum needs sixteen):

- **Border rank reaches 10 at d = 7:** Radius 3. Border rank and Best matrix split, respectively: dimension 2: 3 and 3; dimension 3: 4 and 4; dimension 4: 6 to 8 and 6; dimension 5: 8 and 7; dimension 6: 8 and 8; dimension 7: 10 and 9; dimension 8: 10 and 10.
- **Exact rank doubles border rank at d = 6:** Radius 3. Border rank and Exact CP and Waring, respectively: dimension 1: 1 and 1; dimension 2: 3 and 3; dimension 3: 4 and 5; dimension 4: 6 to 8 and 8 to 10; dimension 5: 8 and 11 to 14; dimension 6: 8 and 16; dimension 7: 10 and 20 to 21; dimension 8: 10 and 23 to 26.

| Dimensions | What changes with the radius? |
| --- | --- |
| $d \ge 8$ | Border rank is $R^2 + 1$. Any matrix split with at least four axes on each side reaches it. |
| $d = 7$ | Border rank is still $R^2 + 1$, even though every matrix split falls short for $R \ge 3$. |
| $d = 6$ | Border rank drops to at most $(3R^2 + 5)/4$ for $R \ge 3$. For powers of two $R \ge 2$, it is exactly $(2R^2 + 7)/3$. |
| $d = 5$ | A larger ball can be simpler: border rank falls from at least 30 at radius 7 to 24 at radius 8. |
| $d = 3, 4$ | Border rank is below $R^2 + 1$ for $R \ge 3$. For powers of two $R \ge 4$, it is at most $R^2/4 + 3$. |
| Exact ranks | For $d \ge 7$ and $R \ge 3$, CP and weighted Waring ranks grow on the scale of $R^2 d$ over any field of characteristic zero. |

The border rank results above hold over both the real and complex numbers, including for symmetric approximations. The Lean 4 formalisation contains 3,491 theorems using Mathlib v4.33.1, with Landau’s two-square asymptotic and the Alexander–Hirschowitz theorem cited as external results.

## Abstract

For integers $d, R \ge 1$ with $N = R^2$, the centred *lattice ball indicator tensor* $T_{d,R}$ on $\{-R,\dots ,R\}^d$ has entry $1$ if $\sum _{i=1}^d x_i^2 \le N$ and $0$ otherwise. We determine the flattening, tensor-train, tensor and symmetric border, canonical polyadic (CP), and weighted Waring ranks of $T_{d,R}$, alongside arbitrary-field CP lower bounds for arbitrary boundary-nonzero fillings, across $d \ge 3$. For $d \ge 8$, Lagrange’s four-square theorem forces flattening and border rank $N+1$ and proves tightness of the Ryzhakov–Oseledets tensor-train bound at every bond. Our main border-rank theorem establishes a sharp threshold at $d = 7$: although the largest ($3:4$) flattening of $T_{7,R}$ falls short of $N+1$ by Legendre’s gap count $g(N) = N/6 + O(\log N)$ (positive for $R \ge 3$) and $1_A$-genericity fails for $R = 71\cdot 2^k$, a $\Lambda ^1$ Koszul flattening with an explicit powers-of-four unimodular left inverse proves ${\underline{\mathrm{R}}} _{\mathbb{C}} (T_{7,R}) = {\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{R}} }(T_{7,R}) = R^2+1$ for all $R \ge 1$. Conversely, mod-$4$/mod-$8$ identities yield ${\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{R}} }(T_{d,R}) \le \frac {3}{4}R^2 + \frac {5}{4} < R^2+1$ for $d \in \{3,4,5,6\}$ ($R \ge 3$), exact border rank $\frac {2}{3}\cdot 4^k + \frac {7}{3}$ for $T_{6,2^k}$ ($k \ge 1$), strict non-monotonicity ${\underline{\mathrm{R}}} _{\mathbb{C}} (T_{5,7}) \ge 30 > 24 = {\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{R}} }(T_{5,8})$, and an unconditional $3$-way Koszul ceiling. For exact rank, we settle $T_{d,2}$ at $2d-3$ ($d \ge 4$, ${\mathbb{Q}} /{\mathbb{R}} /{\mathbb{C}}$), prove $\operatorname{rank} _{\mathrm {CP},{\mathbb{F}} }(T_{7,R}) \ge R^2+6 > R^2+1$ ($R \ge 2$, any ${\mathbb{F}}$) and the exact complex $2\times$ gap $16$ vs. $8$ at $T_{6,3}$, and show that for $R \ge 3, d \ge 7$, $T_{d,R}$ has CP and weighted Waring rank $\Theta (R^2 d)$ in characteristic zero while every boundary-nonzero filling satisfies $\operatorname{rank} _{\mathrm {CP},{\mathbb{F}} } = \Omega (R^2 d)$ over every field.

**Keywords:** lattice ball tensor, tensor border rank, Koszul flattening, CP rank, Waring rank, substitution method, tensor train, sums of squares, Legendre’s three-square theorem.

**MSC 2020:** 15A69, 15A03, 14N07, 11E25, 11P21, 68Q17.

## 1 Introduction

Place a closed Euclidean ball of integer radius $R \ge 1$ centred at the origin of the integer lattice ${\mathbb{Z}} ^d$, put $1$ at every lattice point inside or on its boundary, and put $0$ elsewhere. In two dimensions ($d = 2$), the resulting binary array is a *lattice disk indicator matrix*, whose rank over every field equals $2R + 1 - \lfloor \sqrt {2}R\rfloor$ and whose dependence on sub-pixel translations, arbitrary nonzero fillings, and radial polynomial weights was analysed in [36] (motivated by a numerical linear algebra experiment on circularly masked linear systems [35]). In dimensions $d \ge 3$, the array becomes a symmetric order-$d$ tensor $T_{d,R}$ whose algebraic complexity splits into several distinct invariants: the ranks of its matrix flattenings (and hence its tensor-train ranks), its tensor and symmetric border ranks, and its exact canonical polyadic (CP) and Waring ranks.

A striking feature of $T_{d,R}$ is how directly classical additive number theory—sums of two, three, and four squares—controls its multilinear geometry. Grouping the $d$ axes into two blocks $k:(d-k)$ produces a binary matrix whose rows are nested according to squared Euclidean norm, so its rank counts distinct representable thresholds. When both sides of a split contain at least four axes ($d \ge 8$), Lagrange’s four-square theorem fills every integer level from $0$ to $N = R^2$, forcing flattening rank and border rank $N+1$. Below dimension eight, however, for every $R \ge 3$ every matrix flattening misses arithmetic levels (small radii $R \in \{1,2\}$ can still attain every level): in dimension seven, the largest ($3:4$) matrix flattening misses Legendre’s three-square gaps $G = \{n \le N : n = 4^a(8q+7)\}$, leaving a deficit $g(N) = |G| \sim N/6$ that is positive for every $R \ge 3$, while smaller splits have larger deficits. In dimensions $d \le 6$, the missing levels multiply, and even parity obstructions modulo $4$ and $8$ enter the picture. Meanwhile, in characteristic zero, the exact CP and weighted Waring ranks of the indicator $T_{d,R}$ diverge sharply from border rank, growing linearly in $d$ at fixed $R$ and jointly as $\Theta (R^2 d)$ once $R \ge 3$ and $d \ge 7$; the $\Omega (R^2 d)$ CP lower bound holds for every boundary-nonzero filling over every field (whereas arbitrary boundary-nonzero fillings can have superlinear CP rank, as noted in Section 5).

This paper gives a self-contained algebraic and number-theoretic analysis of the centred lattice ball indicator tensor $T_{d,R}$ and its boundary-nonzero fillings across all dimensions $d \ge 1$ and integer radii $R \ge 1$.

### 1.1 Model, notation, and sampling convention

Following the terminology of [36], a *lattice ball tensor* has arbitrary nonzero entries from a field ${\mathbb{F}}$ at the lattice points of a closed Euclidean ball and zeros elsewhere; adding *indicator* specifies the binary ($0/1$) specialisation. Likewise, a *lattice sphere tensor* is supported on a thin hollow boundary surface (here the exact lattice sphere $\sum _{i=1}^d x_i^2 = M$), and a *lattice shell tensor* is supported on a thickened hollow layer.

**Definition 1.1 (Centred lattice ball indicator tensor and fillings).** Fix integers $d \ge 1$ and $R \ge 1$, and write $N := R^2$. The centred closed Euclidean *lattice ball indicator tensor* $T_{d,R}$ on ${\mathbb{Z}} ^d$, cropped to the bounding box $\{-R,\dots ,R\}^d$, is the symmetric order-$d$ tensor of format $(2R+1)\times \dots \times (2R+1)$ with entries

$$
(T_{d,R})_{x_1,\dots ,x_d} = {\mathbf{1}}\!\left \{\sum _{i=1}^d x_i^2 \le N\right \} \in \{0,1\}.
$$

Over a field ${\mathbb{F}}$, a *boundary-nonzero filling* of the centred closed ball of radius $R$ is any tensor $A \in ({\mathbb{F}} ^{2R+1})^{\otimes d}$ indexed by $\{-R,\dots ,R\}^d$ such that $A_{x_1,\dots ,x_d} \ne 0$ whenever $\sum _{i=1}^d x_i^2 = N$ and $A_{x_1,\dots ,x_d} = 0$ whenever $\sum _{i=1}^d x_i^2 > N$; interior entries ($\sum x_i^2 < N$) are arbitrary, including zero. A *full-support filling* (a lattice ball tensor) further requires $A_{x_1,\dots ,x_d} \ne 0$ for all $\sum _{i=1}^d x_i^2 \le N$.

Because every lattice point $x \in {\mathbb{Z}} ^d$ with $\|x\|_2^2 \le R^2$ satisfies $|x_i| \le R$ for every $i$, cropping to $\{-R,\dots ,R\}^d$ removes only identically zero slices and leaves every notion of tensor and flattening rank unchanged relative to any larger finite bounding box in ${\mathbb{Z}} ^d$.

**Default sampling convention.** Unless a statement explicitly specifies otherwise, $T_{d,R}$ denotes the *closed*, *centred* Euclidean lattice ball indicator tensor of *positive integer* radius $R \ge 1$ on ${\mathbb{Z}} ^d$ (equivalently cropped to $[-R,R]^d$), with $N = R^2$ and binary $0/1$ entries. Every theorem and proposition specifies the field ${\mathbb{F}}$, the notion of rank, and (for matrix or multilinear flattenings) the grouping of axes.

**Notions of rank.** Let $A \in ({\mathbb{F}} ^{n})^{\otimes d}$ be an order-$d$ tensor over a field ${\mathbb{F}}$. A tensor $T \in ({\mathbb{F}} ^n)^{\otimes d}$ is *symmetric* if it is permutation-invariant, i.e. $T_{i_{\sigma (1)},\dots ,i_{\sigma (d)}} = T_{i_1,\dots ,i_d}$ for every permutation $\sigma \in S_d$.

- *Matrix flattening rank.* For $1 \le k \le d-1$, the $k:(d-k)$ flattening $A_{k:(d-k)} \in {\mathbb{F}} ^{n^k \times n^{d-k}}$ groups the first $k$ axes as rows and the remaining $d-k$ axes as columns; we denote its matrix rank over ${\mathbb{F}}$ by $\operatorname{rank} _{k:(d-k),{\mathbb{F}} }(A)$ (omitting ${\mathbb{F}}$ when field-independent). For symmetric tensors, any partition into $k$ and $d-k$ axes yields the same rank.
- *CP rank.* $\operatorname{rank} _{\mathrm {CP},{\mathbb{F}} }(A)$ is the minimum integer $r \ge 0$ such that $A = \sum _{s=1}^r v_s^{(1)} \otimes \dots \otimes v_s^{(d)}$ with $v_s^{(i)} \in {\mathbb{F}} ^n$.
- *Weighted Waring (symmetric) rank.* For a symmetric tensor $T$, $\operatorname{rank} _{\mathrm {W},{\mathbb{F}} }(T)$ is the minimum integer $r \ge 0$ such that $T = \sum _{s=1}^r \lambda _s v_s^{\otimes d}$ with $\lambda _s \in {\mathbb{F}}$ and $v_s \in {\mathbb{F}} ^n$ (allowing signed weights $\lambda _s$ even when $d$ is even; unsigned real powers cannot represent indefinite even-order tensors such as $T_{2,2}$), or $\infty$ if $T$ does not lie in the linear span of symmetric powers over ${\mathbb{F}}$ (which can occur, for example, over some finite fields of characteristic $\le d$). Always $\operatorname{rank} _{\mathrm {CP},{\mathbb{F}} }(T) \le \operatorname{rank} _{\mathrm {W},{\mathbb{F}} }(T)$.
- *Border rank and symmetric border rank.* Over ${\mathbb{F}} \in \{{\mathbb{R}} ,{\mathbb{C}} \}$, ${\underline{\mathrm{R}}} _{\mathbb{F}} (A)$ is the smallest $r$ such that $A$ is a limit (in the Euclidean topology on $({\mathbb{F}} ^n)^{\otimes d}$) of tensors with $\operatorname{rank} _{\mathrm {CP},{\mathbb{F}} } \le r$. For symmetric $T$, ${\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{F}} }(T)$ is the smallest $r$ such that $T$ is a limit of symmetric tensors with $\operatorname{rank} _{\mathrm {W},{\mathbb{F}} } \le r$. For a symmetric real tensor $T \in ({\mathbb{R}} ^n)^{\otimes d}$, these satisfy

  $$
  {\underline{\mathrm{R}}} _{\mathbb{C}} (T) \le {\underline{\mathrm{R}}} _{\mathbb{R}} (T) \le {\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{R}} }(T), \qquad {\underline{\mathrm{R}}} _{\mathbb{C}} (T) \le {\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{C}} }(T) \le {\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{R}} }(T). \tag{1}
  $$

  We assert equality of all four border ranks only where a lower bound on ${\underline{\mathrm{R}}} _{\mathbb{C}} (T)$ matches an upper bound on ${\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{R}} }(T)$ (writing ${\underline{\mathrm{R}}} (T)$ without subscript whenever all four border ranks coincide).

**Reduced tensor model and polynomial representation.** Let $\delta _{-R},\dots ,\delta _R$ denote the standard basis of ${\mathbb{F}} ^{2R+1}$, let $x_0,\dots ,x_R$ denote the standard basis of the reduced space ${\mathbb{F}} ^{R+1}$, and set $e_0 := \delta _0$ and $b_j := \delta _j + \delta _{-j}$ for $1 \le j \le R$. On the indicator tensor $T_{d,R}$, slice $-j$ equals slice $+j$ on every axis. The linear embedding ${\mathbb{F}} ^{R+1} \hookrightarrow {\mathbb{F}} ^{2R+1}$ sending $x_0 \mapsto e_0$ and $x_j \mapsto b_j$ ($1 \le j \le R$), together with the coordinate projection $\delta _0 \mapsto x_0$, $\delta _j \mapsto x_j$, $\delta _{-j} \mapsto 0$ ($1 \le j \le R$), restricts $T_{d,R}$ to $\{0,\dots ,R\}^d$ and reconstructs it over *every* field ${\mathbb{F}}$. Hence $\operatorname{rank} _{\mathrm {CP},{\mathbb{F}} }(T_{d,R})$ and $\operatorname{rank} _{\mathrm {W},{\mathbb{F}} }(T_{d,R})$ (and, for ${\mathbb{F}} \in \{{\mathbb{R}} ,{\mathbb{C}} \}$, all four border ranks) coincide with those of the restriction to $\{0,\dots ,R\}^d$. All arbitrary-field CP lower bounds in this paper are proved directly in this tensor model on $\{-R,\dots ,R\}^d$ or $\{0,\dots ,R\}^d$, without passing to polynomials.

When $\operatorname {char}{\mathbb{F}} = 0$ or $\operatorname {char}{\mathbb{F}} > d$ (in particular over ${\mathbb{Q}} ,{\mathbb{R}} ,{\mathbb{C}}$, where all Waring and border-rank upper bounds live), polarization $v^{\otimes d} \leftrightarrow (\sum _{j=0}^R v_j x_j)^d$ (identifying the reduced basis vectors $x_0,\dots ,x_R$ with indeterminates) identifies symmetric tensors on $\{0,\dots ,R\}^d$ linearly and rank-preservingly with homogeneous polynomials of degree $d$ in ${\mathbb{F}} [x_0,\dots ,x_R]$. Under this isomorphism, $T_{d,R}$ corresponds to

$$
F_{d,R}(x_0,\dots ,x_R) := \sum _{\substack {a_0+\dots +a_R = d \\ \sum _{j=1}^R j^2 a_j \le N}} \frac {d!}{a_0! \cdots a_R!}\, x_0^{a_0} \cdots x_R^{a_R} = [t^{\le N}]\Biggl (x_0 + \sum _{j=1}^R t^{j^2} x_j\Biggr )^{\!d}, \tag{2}
$$

where for any polynomial $P(t) \in V[t]$ we write $[t^M]P(t)$ for the coefficient of $t^M$ and $[t^{\le M}]P(t) := \sum _{n=0}^M [t^n]P(t)$ for the sum of coefficients through degree $M$ (with the convention $[t^n]P(t) = [t^{\le n}]P(t) := 0$ for $n < 0$). Similarly, for any integer $M \ge 0$, the *lattice sphere indicator* of squared radius $M$ corresponds to

$$
S_{d,M}(x_0,\dots ,x_{\lfloor \sqrt {M}\rfloor }) := [s^M]\Biggl (\sum _{k=0}^{\lfloor \sqrt {M}\rfloor } s^{k^2} x_k\Biggr )^{\!d}. \tag{3}
$$

Since $R^2 + 1^2 > R^2$, the variable $x_R$ appears in (2) solely in the tip monomial $d x_0^{d-1} x_R$, giving the splitting

$$
F_{d,R}(x_0,\dots ,x_R) = F_{d,R}^\circ (x_0,\dots ,x_{R-1}) + d x_0^{d-1} x_R, \tag{4}
$$

where $F_{d,R}^\circ$ corresponds to the restriction of $T_{d,R}$ to $\{-R+1,\dots ,R-1\}^d$.

Finally, for each integer $k \ge 1$, let $A_k := \{x_1^2+\dots +x_k^2 : x_i \in {\mathbb{Z}} \}$ be the set of sums of $k$ integer squares, and set $L_k := A_k \cap [0,N]$ (where intervals of levels always denote sets of integers). Define the Legendre three-square gap counting function and gap set up to $N$ by

$$
\begin {aligned} g(n) &:= \bigl |\{m \in [0,n] : m = 4^a(8q+7),\; a,q \in {\mathbb{Z}} _{\ge 0}\}\bigr |\quad (n \ge 0), \\ G &:= \bigl \{n \in [0,N] : n = 4^a(8q+7),\; a,q \in {\mathbb{Z}} _{\ge 0}\bigr \}, \end {aligned} \tag{5}
$$

so $g := |G| = g(N)$ and $L_3 = [0,N] \setminus G$ by Legendre’s three-square theorem.

### 1.2 Summary of main results

Table 1 summarises the border-rank and exact-rank regimes established in Sections 2–5.

**Table 1:** Overview of border rank and exact CP/Waring rank for centred lattice ball indicator tensors $T_{d,R}$ ($N = R^2$, $g = g(N) = N/6 + O(\log N)$). Single border-rank values assert equality of all four border ranks via (1); intervals and upper bounds bracket ${\underline{\mathrm{R}}} _{\mathbb{C}}$ through ${\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{R}} }$. Exact CP lower bounds marked with $\dagger$ hold for every boundary-nonzero filling over every field ${\mathbb{F}}$.

| Regime | Border rank | Exact rank ($\operatorname{rank} _{\mathrm {CP}},\,\operatorname{rank} _{\mathrm {W}}$) | Results |
| --- | --- | --- | --- |
| $d \ge 8$, $R \ge 1$ | $= R^2+1$ | $\Theta (R^2 d)$ ($\operatorname {char} 0$, $R \ge 3$); | Cor. 2.5, 5.7–5.8 |
|  |  | $\Omega (R^2 d)$ ($R \ge 3$)†; $\ge R^2+9$ ($R \ge 2$)† |  |
| $d = 7$, $R \ge 1$ | $= R^2+1$ | $\ge R^2+6$ ($R \ge 2$, any ${\mathbb{F}}$); $\Theta (R^2)$ ($\operatorname {char} 0$) | Thms. 3.4, 5.12 |
| $d = 6$, $R = 2^k$ ($k \ge 1$) | $= \frac {2}{3}\cdot 4^k + \frac {7}{3} = N+1-2g$ | $\ge E_6(2^k) \ge {\underline{\mathrm{R}}} + 4$† | Thms. 4.6, 5.14 |
| $d = 6$, $R \ge 3$ | $\in [N+1-2g,\,\frac {3}{4}R^2+\frac {5}{4}]$ | $16$ vs. ${\underline{\mathrm{R}}} =8$ at $R=3$ (${\mathbb{C}}$) | Thms. 4.5, 5.11 |
| $d = 5$, $R \ge 3$ | $\le \frac {3}{4}R^2+\frac {5}{4}$; non-monotone: | $\ge 11$ ($R=3$)†; $\le 14$ (${\mathbb{C}}$, $R=3$) | Thms. 4.8, 4.9, |
|  | ${\underline{\mathrm{R}}} _{\mathbb{C}} (T_{5,7}) \ge 30 > 24 = {\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{R}} }(T_{5,8})$ |  | 5.11 |
| $d \in \{3,4\}$, $R \ge 3$ | $\le \frac {1}{4}R^2+3$ ($2^k$); UB $\sim \frac {1}{6}R^2$ ($d=3,{\mathbb{C}}$) | $5$ vs. $4$ at $(3,3)$ (${\mathbb{Q}} /{\mathbb{R}} /{\mathbb{C}}$) | Thms. 4.8, 5.11 |
| $d \ge 1$, $R = 2$ | $1,3,3,3,4$ ($d \le 5$), $5$ ($d \ge 6$) | $1,3,4$ ($d \le 3$), $2d-3$ ($d \ge 4$, ${\mathbb{Q}} /{\mathbb{R}} /{\mathbb{C}}$; LB†) | Thms. 4.2, 5.4 |

Section 2 develops the nested-threshold flattening theory from sums of two, three, and four squares, proving tensor-train tightness at every bond for $d \ge 8$ and the universal real symmetric border-rank bound $R^2+1$. Section 3 proves ${\underline{\mathrm{R}}} (T_{7,R}) = R^2+1$ for all $R \ge 1$ via a $1:3:3$ $\Lambda ^1$ Koszul flattening with an explicit powers-of-four unimodular left inverse, and proves that $1_A$-genericity fails on $L_3 \times L_3$ for $R = 71\cdot 2^k$. Section 4 uses mod-$4$ ball identities and mod-$8$ sphere recursions to prove sharpness of $d = 7$ for all $R \ge 3$, exact dyadic border ranks in $d = 6$, the complete $R = 2$ table, strict non-monotonicity at $T_{5,7} \to T_{5,8}$, and an unconditional ceiling for all $3$-way Koszul flattenings. Section 5 combines $3$-axis block substitution with square-weight curve quadrature to settle $R = 2$ exactly, establish $\Theta (R^2 d)$ scaling for $T_{d,R}$ in characteristic $0$ alongside arbitrary-field $\Omega (R^2 d)$ boundary-nonzero lower bounds, and prove universal strict exact-vs-border separation in $d \ge 7$ and low-dimensional regimes; Section 6 collects five open problems.

### 1.3 Relation to previous work

We record the closest precedents identified in the literature and isolate what is new here; general background on tensor geometry and secant varieties appears in Landsberg [22].

*Border-rank upper bound and weight states.* For $n \ge 2$ axes indexed by $0,\dots ,D$, let $\mathcal {H}_{n,D}$ and $\mathcal {T}_{n,D}$ have entries ${\mathbf{1}}\{j_1+\dots +j_n = D\}$ and ${\mathbf{1}}\{j_1+\dots +j_n \le D\}$. Christandl, Gesmundo, Stilck França, and Werner [12, Suppl., Prop. 2] show that the weight state $\mathcal {H}_{n,D}$ has real border rank $D+1$ via an explicit limit of $D+1$ real product states; Gharahi and Lysikov [16, Thm. 7] likewise prove ${\underline{\mathrm{R}}} _{\mathbb{C}} (\mathcal {H}_{n,D}) = D+1$ (and exact CP rank $(n-1)D+1$ for $n \ge 3$ in [16, Thm. 3]). Differencing consecutive slices along one axis transforms $\mathcal {T}_{n,D}$ invertibly into $\mathcal {H}_{n,D}$, and restricting each axis to square indices $x^2$ (repeating slices for $\pm x$) recovers $T_{d,R}$. Because this single-axis differencing breaks symmetry, it implies the ordinary (non-symmetric) CP border-rank upper bounds ${\underline{\mathrm{R}}} _{\mathbb{C}} (T_{d,R}) \le N+1$ [16] and ${\underline{\mathrm{R}}} _{\mathbb{R}} (T_{d,R}) \le N+1$ [12] (the latter also following from Li [27] for real Hankel tensors, since $T_{d,R}$ is a restriction of a Hankel tensor; cf. Alexeev, Forbes, and Tsimerman [2, Prop. 6.7] for exact rank of index-sum tensors via Ben-Or interpolation). Proposition 2.4 gives a direct four-line real Vandermonde construction establishing the stronger *symmetric* real bound ${\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{R}} }(T_{d,R}) \le N+1$; combining this with Lagrange’s four-square theorem yields ${\underline{\mathrm{R}}} (T_{d,R}) = N+1$ for $d \ge 8$ as a short corollary (Section 2).

*Koszul flattenings and* $1_A$*-genericity.* The $\Lambda ^p$ Koszul flattening bound ${\underline{\mathrm{R}}} (T) \ge \operatorname{rank} (T_{A'}^{\wedge p})/\binom {a-1}{p}$ is due to Landsberg and Ottaviani [24, Thm. 2.1] within the broader Young-flattening framework of [23], extending Strassen’s commutator equations [37] without requiring an invertible slice. Following Jelisiejew, Landsberg, and Pal [20], a $3$-way tensor in $A \otimes B \otimes C$ is called $1_A$*-generic* if the slice space spanned by $A^*$ in $B \otimes C$ contains an invertible matrix, and $1$*-degenerate* if this fails on every side. Proposition 3.5 shows that the $L_3 \times L_3$ restriction of $T_{7,R}$ fails to be $1_A$-generic for $R = 71\cdot 2^k$. Avoiding an invertible slice is standard for Koszul flattenings; our contribution in Theorem 3.4 is the explicit powers-of-four unimodular left inverse recovering all arithmetic gaps of Legendre’s three-square theorem. For contiguous levels without gaps, Zuiddam [38] studies border rank and exact-rank gaps for truncated polynomial rings ${\mathbb{C}} [x_1,\dots ,x_n]/(x_1^d,\dots ,x_n^d)$. In the barrier direction, Lovitz [28] proves that no linear flattening of an $n \times n \times n$ tensor can certify border rank above $2n-1$, contextualising our $d=3$ ceiling in Theorem 4.10; border apolarity [8, 14, 29] is a natural candidate for the open cases $d \in \{3,4,5,6\}$.

*Exact rank at* $R=2$*, Dicke/*$W$ *states, and substitution.* At radius two, the binary levels $0,\dots ,4$ are unnormalised Dicke states [11] and the tips form a $W$ state in a third direction (related to the state $M(3,n)$ of Gharahi and Lysikov [16, Thm. 4], which has rank $2n-1$ and border rank $3$). For complex symmetric (Waring) rank, there is substantial overlap with the algebraic-geometry literature on low border rank: at $d=5$, Ballico and Bernardi [4, Prop. 5, Case II1.2.3] give complex symmetric rank $d+2 = 7$ for the scheme of two simple points and a transverse tangent vector; for border rank $s = 5$ and $d \ge 2s+2 = 12$, Ballico [3, Thm. 1] classifies possible complex symmetric ranks including $2d-3$, and as detailed in Remark 5.5, applying [3, Lemmas 1, 2, and 5] to the local jet scheme $(1,t,t^4) \bmod t^5$ yields $\operatorname{rank} _{\mathrm {W},{\mathbb{C}} }(T_{d,2}) \ge 2d-3$ for all $d \ge 4$. (Binary-form and border-rank-three classifications appear in [13, 25, 5], and binary binomial forms in [7].) What is new in Theorem 5.4 is the unrestricted *CP* rank lower bound (which does not follow from symmetric rank, and can differ from symmetric rank even for real Hankel tensors [27]), its validity over *every* field for arbitrary boundary-nonzero fillings ($d \ge 4$; full-support fillings at $d=2,3$), and the explicit rational Waring decompositions. Our exact-rank lower bounds use the substitution method of Alexeev, Forbes, and Tsimerman [2] in the style of persistent tensors [16, Thm. 1], although $T_{d,2}$ is not itself persistent for $d \ge 4$. For single-monomial comparisons, complex and real Waring ranks of monomials are given by Carlini, Catalisano, and Geramita [9] and Carlini, Kummer, Oneto, and Ventura [10].

*Tensor trains, parity recursions, and non-monotonicity.* For the tensor-train (TT) format introduced by Oseledets [32], Ryzhakov and Oseledets [34, Thm. 1 and App. B.1] construct explicit TT representations for index-interaction functions including additive forms $P(\sum _j a_j[i_j])$, giving upper bounds on TT ranks (which they note are not always optimal); Proposition 2.9 proves tightness for $T_{d,R}$ across all bonds when $d \ge 8$. Related discrete and Boolean TT/MPS bond-dimension studies include Raveh and Nepomechie [33], Onaka et al. [31], and Haubenwallner and Heller [19]. On border-rank non-monotonicity under support inclusion, Bläser, Christandl, and Zuiddam [6] study minimal border rank over fillings of a fixed support; while arbitrary support inclusion easily permits a drop (padding $I_2$ to the all-ones matrix), the radius $7 \to 8$ drop in Theorem 4.9 occurs for the centred binary Euclidean ball indicators themselves.

## 2 Matrix Flattenings, Sums of Squares, and Tensor-Train Tightness

Every $k:(d-k)$ matrix flattening of $T_{d,R}$ has entries

$$
\bigl ((T_{d,R})_{k:(d-k)}\bigr )_{(x_1,\dots ,x_k),\,(y_1,\dots ,y_{d-k})} = {\mathbf{1}}\!\left \{\sum _{i=1}^k x_i^2 + \sum _{j=1}^{d-k} y_j^2 \le N\right \}.
$$

The value depends only on the row squared norm $\alpha = \sum _{i=1}^k x_i^2$ and the column squared norm $\beta = \sum _{j=1}^{d-k} y_j^2$. Because $\alpha \le N$ forces $|x_i| \le R$ for every $i$, the set of row squared norms attained on $\{-R,\dots ,R\}^k$ up to $N$ is precisely $L_k = A_k \cap [0,N]$ (and rows with $\alpha > N$ are identically zero); we write $m_2 := |L_2|$ throughout. Deleting zero rows and columns and retaining one representative per level reduces the $k:(d-k)$ flattening, without changing its rank over any field, to the binary threshold matrix $M^{(k,d-k)} \in \{0,1\}^{|L_k| \times |L_{d-k}|}$ with entries

$$
M^{(k,d-k)}_{\alpha ,\beta } = {\mathbf{1}}\{\alpha + \beta \le N\} \qquad (\alpha \in L_k,\; \beta \in L_{d-k}).
$$

Ordering $L_k$ and $L_{d-k}$ increasingly makes every row of $M^{(k,d-k)}$ a nonempty prefix of ones (since $0 \in L_{d-k}$ and $\alpha \le N$), so its rows are nested. Just as in the two-dimensional corner-count lemma [36], selecting one row for each distinct prefix length (ordered by increasing prefix length) and the last column of each prefix extracts a lower-triangular submatrix with unit diagonal, yielding a field-independent rank formula:

**Lemma 2.1 (Nested threshold rank).** For all integers $d \ge 2$, $1 \le k \le d-1$, $R \ge 1$, and every field ${\mathbb{F}}$,

$$
\operatorname{rank} _{k:(d-k),{\mathbb{F}} }(T_{d,R}) = \bigl |\bigl \{\max (L_{d-k} \cap [0, N-\alpha ]) : \alpha \in L_k\bigr \}\bigr |.
$$

In particular, $\operatorname{rank} _{k:(d-k),{\mathbb{F}} }(T_{d,R})$ is field-independent and bounded above by $\min (|L_k|, |L_{d-k}|)$.

### 2.1 Four-square flattenings, single-axis rank, and $d \ge 8$ border rank

Classical sums-of-squares theorems immediately determine all flattenings in which at least one side has four or more axes, as well as the single-axis flattening for $d \ge 4$.

**Proposition 2.2 (Flattening ranks with a four-axis side).** Let $d \ge 5$, $R \ge 1$, $N = R^2$, and $1 \le k \le d-1$. If $d-k \ge 4$, then over every field ${\mathbb{F}}$,

$$
\operatorname{rank} _{k:(d-k),{\mathbb{F}} }(T_{d,R}) = |L_k|.
$$

Symmetrically, if $k \ge 4$, then $\operatorname{rank} _{k:(d-k),{\mathbb{F}} }(T_{d,R}) = |L_{d-k}|$. In particular:

- **(a)** For $d \ge 5$, $\operatorname{rank} _{1:(d-1)}(T_{d,R}) = |L_1| = R + 1$.
- **(b)** For $d \ge 6$, $\operatorname{rank} _{2:(d-2)}(T_{d,R}) = |L_2| \sim K N / \sqrt {\log N}$ as $R \to \infty$, where $K \approx 0.7642$ is the Landau–Ramanujan constant.
- **(c)** For $d \ge 7$, $\operatorname{rank} _{3:(d-3)}(T_{d,R}) = |L_3| = N + 1 - g(N) = \frac {5}{6} N + O(\log N)$.
- **(d)** For $d \ge 8$ and $4 \le k \le d-4$, $\operatorname{rank} _{k:(d-k)}(T_{d,R}) = N + 1$.

**Proof.** By Lagrange’s four-square theorem [18], $A_{d-k} = {\mathbb{Z}} _{\ge 0}$ whenever $d-k \ge 4$, so $L_{d-k} = [0,N]$. Hence $\max (L_{d-k} \cap [0,N-\alpha ]) = N-\alpha$ takes $|L_k|$ distinct values as $\alpha$ varies over $L_k$, and Lemma 2.1 gives $\operatorname{rank} _{k:(d-k),{\mathbb{F}} }(T_{d,R}) = |L_k|$.

Parts (a) and (d) follow from $|L_1| = R+1$ and $|L_k| = N+1$ ($k \ge 4$). Part (b) is Landau’s theorem on sums of two squares [21, 30] (counting $0$ adds $1$ and does not affect the asymptotic). For (c), Legendre’s three-square theorem [26, 15, 17] gives $L_3 = [0,N] \setminus G$, so $|L_3| = N+1-g(N)$. Summing the count of $q \ge 0$ with $4^a(8q+7) \le N$ over $0 \le a \le \lfloor \log _4 N \rfloor$ gives

$$
g(N) = \sum _{a=0}^{\lfloor \log _4 N \rfloor } \left \lfloor \frac {\lfloor N/4^a \rfloor + 1}{8} \right \rfloor = \sum _{a=0}^{\lfloor \log _4 N \rfloor } \left (\frac {N}{8\cdot 4^a} + O(1)\right ) = \frac {N}{6} + O(\log N),
$$

whence $|L_3| = \frac {5}{6}N + O(\log N)$. □

**Proposition 2.3 (Single-axis flattening rank for $d \ge 4$).** For every integer $d \ge 4$, every $R \ge 1$, and every field ${\mathbb{F}}$,

$$
\operatorname{rank} _{1:(d-1),{\mathbb{F}} }(T_{d,R}) = R + 1.
$$

**Proof.** By Proposition 2.2(a) it suffices to check $d = 4$, where $L_1 = \{0,1,4,\dots ,R^2\}$ and $L_3 = [0,N] \setminus G$. By Lemma 2.1, consecutive levels $i^2$ and $(i+1)^2$ ($0 \le i < R$) produce distinct rows of $M^{(1,3)}$ iff the half-open interval $(R^2-(i+1)^2,\, R^2-i^2]$ meets $L_3$. For $i = 0$, the interval contains $R^2 = R^2 + 0^2 + 0^2 \in L_3$. For $i \ge 1$, the interval contains $2i+1 \ge 3$ consecutive integers, so at least one of them is congruent to $1$ or $2 \pmod 4$, hence does not lie in $G$ (whose elements are all $0$ or $3 \pmod 4$) and therefore lies in $L_3$. Thus all $R+1$ rows are distinct. □

We next record the universal real symmetric border-rank upper bound $N+1$ and its immediate consequence for $d \ge 8$. As noted in Subsection 1.3, the ordinary CP border-rank bounds ${\underline{\mathrm{R}}} _{\mathbb{C}} (T_{d,R}) \le N+1$ and ${\underline{\mathrm{R}}} _{\mathbb{R}} (T_{d,R}) \le N+1$ follow from the weight-state results of Gharahi and Lysikov [16, Thm. 7] and Christandl et al. [12, Suppl., Prop. 2] (and from Li [27]) via single-axis slice differencing and restriction to squares; the direct real Vandermonde construction below establishes the stronger *real symmetric* bound ${\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{R}} }(T_{d,R}) \le N+1$.

**Proposition 2.4 (Universal real symmetric border-rank upper bound).** For all integers $d \ge 1$ and $R \ge 1$ with $N = R^2$,

$$
{\underline{\mathrm{R}}} _{\mathbb{C}} (T_{d,R}) \le {\underline{\mathrm{R}}} _{\mathbb{R}} (T_{d,R}) \le {\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{R}} }(T_{d,R}) \le N + 1.
$$

**Proof.** Set $v(t) := \sum _{x=-R}^R t^{x^2} \delta _x \in {\mathbb{R}} ^{2R+1}[t]$, so $v(t)^{\otimes d} = \sum _{n=0}^{dN} t^n S_n$ where $S_n$ is the lattice sphere indicator tensor of squared radius $n$ and $T_{d,R} = \sum _{n=0}^N S_n$. Fix $N+1$ distinct real numbers $c_0,\dots ,c_N$, and let $\mu _j^{(n)} \in {\mathbb{R}}$ ($0 \le j,n \le N$) be the unique solution of the invertible Vandermonde systems $\sum _{j=0}^N \mu _j^{(n)} c_j^r = \delta _{n,r}$ ($0 \le r \le N$). For $\varepsilon > 0$, setting $\lambda _j(\varepsilon ) := \sum _{n=0}^N \mu _j^{(n)} \varepsilon ^{-n}$ gives

$$
\sum _{j=0}^N \lambda _j(\varepsilon )\, v(\varepsilon c_j)^{\otimes d} = \sum _{n=0}^N S_n + \sum _{n=N+1}^{dN} \Biggl (\sum _{r=0}^N \sum _{j=0}^N \mu _j^{(r)} c_j^n \varepsilon ^{n-r}\Biggr ) S_n = T_{d,R} + O(\varepsilon ) \longrightarrow T_{d,R}
$$

as $\varepsilon \to 0$. Each approximant is a real weighted sum of $N+1$ symmetric rank-one tensors. □

**Corollary 2.5 (Border rank in dimensions $d \ge 8$).** For every integer $d \ge 8$ and every integer $R \ge 1$,

$$
{\underline{\mathrm{R}}} _{\mathbb{C}} (T_{d,R}) = {\underline{\mathrm{R}}} _{\mathbb{R}} (T_{d,R}) = {\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{C}} }(T_{d,R}) = {\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{R}} }(T_{d,R}) = R^2 + 1.
$$

**Proof.** Matrix flattening rank is lower semicontinuous (defined by vanishing of minors), so ${\underline{\mathrm{R}}} _{\mathbb{C}} (T_{d,R}) \ge \operatorname{rank} _{4:(d-4),{\mathbb{C}} }(T_{d,R}) = N+1$ by Proposition 2.2(d). Proposition 2.4 and (1) give equality for all four border ranks. □

### 2.2 Exact $3:3$, $2:2$, and $2:3$ flattening ranks

When both sides of a matrix flattening have at most three axes, missing levels on the column side can merge distinct row levels. We begin with an elementary congruence property of Legendre’s gap set $G$ that will be used both for the $3:3$ flattening rank and for the dimension-seven border-rank theorem in Section 3.

**Lemma 2.6 (Disjointness of $G$ and $N - G$).** For every integer $R \ge 1$ with $N = R^2$, we have $G \cap (N - G) = \emptyset$.

**Proof.** Suppose $b_1, b_2 \in G$ satisfy $b_1 + b_2 = R^2$. Write $b_i = 4^{a_i}(8q_i + 7)$ ($a_i, q_i \ge 0$) and put $a := \min (a_1, a_2)$. Then $4^a \mid R^2$, so $2^a \mid R$ and $(R/2^a)^2 = (b_1 + b_2)/4^a$ is an integer square, hence congruent to $0$, $1$, or $4 \pmod 8$. Yet if $a_1 \ne a_2$, say $a_1 = a < a_2$, then $(b_1 + b_2)/4^a = (8q_1 + 7) + 4^{a_2-a}(8q_2 + 7) \equiv 3 \pmod 4$; and if $a_1 = a_2 = a$, then $(b_1 + b_2)/4^a = (8q_1 + 7) + (8q_2 + 7) \equiv 6 \pmod 8$. Neither residue is a square modulo $8$. □

**Proposition 2.7 (Exact $3:3$ flattening rank).** For every integer $R \ge 1$ with $N = R^2$ and every field ${\mathbb{F}}$,

$$
\operatorname{rank} _{3:3,{\mathbb{F}} }(T_{6,R}) = N + 1 - 2g(N) = \frac {2}{3} N + O(\log N).
$$

**Proof.** By Lemma 2.1, $\operatorname{rank} _{3:3,{\mathbb{F}} }(T_{6,R})$ is the number of distinct rows of $M^{(3,3)}$ on $L_3 \times L_3$. Let $N' := N - G$ and $M := L_3 \setminus N'$. By Lemma 2.6, $N' \subseteq L_3$, so $|N'| = g(N)$ and $|M| = |L_3| - g(N) = N + 1 - 2g(N)$. Moreover, $l \in M \iff l \in L_3 \text { and } N - l \in L_3$. Thus every row $l \in M$ attains its exact threshold $\max (L_3 \cap [0, N-l]) = N-l$, yielding $|M|$ distinct rows.

Now take any remaining row $l = N - \gamma \in N'$ with $\gamma \in G$. Since $N = R^2 \in L_3$, we have $\gamma \le N-1$, so $1 \le l+1 = N+1-\gamma \le N$. Because $N = R^2 \equiv 0, 1, 4 \pmod 8$, we have $N+1 \equiv 1, 2, 5 \pmod 8$. On the other hand, every element of $G$ lies in $\{0, 4, 7\} \pmod 8$, and the sumset $\{0,4,7\} + \{0,4,7\} \pmod 8$ equals $\{0,3,4,6,7\}$, which misses $\{1,2,5\}$. Hence $N+1-\gamma \notin G$, so $l+1 \in L_3$. The thresholds $N-l = \gamma$ and $N-(l+1) = \gamma -1$ differ only at the absent column $\gamma \notin L_3$, so row $l$ equals row $l+1$. Repeating this step increases the row index strictly and terminates in $M$ (as $N \in M$), showing that every row in $N'$ duplicates a row in $M$. Therefore $\operatorname{rank} _{3:3,{\mathbb{F}} }(T_{6,R}) = |M| = N + 1 - 2g(N)$. □

For every $\gamma \in G$, denote by $a(\gamma ) \in {\mathbb{Z}} _{\ge 0}$ the unique exponent in the representation $\gamma = 4^{a(\gamma )}(8q+7)$ ($q \in {\mathbb{Z}} _{\ge 0}$).

**Proposition 2.8 (Exact $2:2$ and $2:3$ flattening ranks).** Fix $R \ge 1$, $N = R^2$, and enumerate $L_2 = A_2 \cap [0,N]$ in increasing order as $0 = l_0 < l_1 < \dots < l_{m_2 - 1} = N$. Over every field ${\mathbb{F}}$:

- **(a)** For $d = 4$,

  $$
  \operatorname{rank} _{2:2,{\mathbb{F}} }(T_{4,R}) = m_2 - \#\bigl \{0 \le t \le m_2 - 2 : (N - l_{t+1},\, N - l_t] \cap L_2 = \emptyset \bigr \}.
  $$
- **(b)** For $d = 5$,

  $$
  \operatorname{rank} _{2:3,{\mathbb{F}} }(T_{5,R}) = m_2 - \#\bigl \{0 \le t \le m_2 - 2 : (N - l_{t+1},\, N - l_t] \cap {\mathbb{Z}} \subseteq G\bigr \}.
  $$

  Moreover, $G$ contains no three consecutive integers, so every $2:3$ collision satisfies $l_{t+1} - l_t \in \{1,2\}$. For odd $R$, every collision has step $l_{t+1} - l_t = 1$ and gap exponent $a(N - l_t) \ge 2$. Consequently $\operatorname{rank} _{2:3,{\mathbb{F}} }(T_{5,R}) = m_2$ for all odd $R \le 9$, and the first odd-$R$ collision occurs at $R = 11$ ($N = 121$, gap $\gamma = 112$, colliding rows $9$ and $10$).

**Proof.** By Lemma 2.1, the rank of $M^{(2,k)}$ ($k \in \{2,3\}$) equals $m_2$ minus the number of adjacent indices $t \in \{0,\dots ,m_2-2\}$ whose rows $l_t$ and $l_{t+1}$ coincide. Those rows agree iff no column $j \in L_k$ satisfies $N - l_{t+1} < j \le N - l_t$, proving (a) and the formula in (b) (since $[0,N] \setminus L_3 = G$).

Every $\gamma \in G$ satisfies $\gamma \equiv 7 \pmod 8$ or $\gamma \equiv 0 \pmod 4$. Thus consecutive elements of $G$ can only form a pair $(8k+7, 8k+8)$ with $16 \mid (8k+8)$; the neighbouring integers $8k+6 \equiv 6 \pmod 8$ and $8k+9 \equiv 1 \pmod 8$ never lie in $G$. Hence runs in $G$ have length at most $2$, forcing $l_{t+1} - l_t \in \{1,2\}$ for every $2:3$ collision.

Now suppose $R$ is odd, so $N \equiv 1 \pmod 8$, and $(N - l_{t+1}, N - l_t] \cap {\mathbb{Z}} \subseteq G$. Every element of $A_2$ lies in $\{0,1,2,4,5\} \pmod 8$.

- If $l_{t+1} - l_t = 1$, put $\gamma := N - l_t \in G$, so $l_{t+1} = N - \gamma + 1 \in L_2$. If $a(\gamma ) = 0$ ($\gamma \equiv 7 \pmod 8$), then $l_{t+1} \equiv 3 \pmod 8 \notin A_2$; if $a(\gamma ) = 1$ ($\gamma \equiv 4 \pmod 8$), then $l_{t+1} \equiv 6 \pmod 8 \notin A_2$. Hence $a(\gamma ) \ge 2$.
- If $l_{t+1} - l_t = 2$, the consecutive pair $\{N-l_t-1, N-l_t\} \subseteq G$ forces $N - l_t \equiv 0 \pmod 8$, whence $l_{t+1} = l_t + 2 \equiv 3 \pmod 8 \notin A_2$, impossible.

Since the smallest gap with $a \ge 2$ is $4^2 \cdot 7 = 112 > 9^2 = 81$, no $2:3$ collision occurs for odd $R \le 9$. At $R = 11$ ($N = 121$), $\gamma = 112$ gives $l_t = 9 = 3^2 \in L_2$ and $l_{t+1} = 10 = 3^2 + 1^2 \in L_2$, which collide. □

### 2.3 Tensor-train rank tightness

Recall from Oseledets [32] that the minimal *tensor-train (TT) ranks* $(r_1^{\mathrm {TT}},\dots ,r_{d-1}^{\mathrm {TT}})$ of an order-$d$ tensor $T$ over ${\mathbb{F}}$ equal the ranks of its sequential matrix unfoldings: $r_k^{\mathrm {TT}}(T) = \operatorname{rank} _{k:(d-k),{\mathbb{F}} }(T)$ for $1 \le k \le d-1$.

**Proposition 2.9 (Tensor-train rank profile and tightness for $d \ge 8$).** For all integers $d \ge 2$, $R \ge 1$, and every $1 \le k \le d-1$, the constructive TT representation of Ryzhakov and Oseledets [34, Thm. 1 and App. B.1] applied to $P(\sum _{j=1}^d x_j^2)$ with $P(s) = {\mathbf{1}}\{s \le R^2\}$ (discarding partial sums above $R^2$) yields the TT-rank upper bound $r_k^{\mathrm {TT}}(T_{d,R}) \le \min (|L_k|, |L_{d-k}|)$. Whenever $d \ge 8$, this bound is exact at every bond $k \in \{1,\dots ,d-1\}$ over every field ${\mathbb{F}}$:

$$
r_k^{\mathrm {TT}}(T_{d,R}) = \min \bigl (|L_k|,\,|L_{d-k}|\bigr ).
$$

**Proof.** Running the additive index-interaction construction of [34, Thm. 1 and App. B.1] with $a_j[x] = x^2$ and undefined state whenever the partial sum exceeds $N = R^2$ produces state sets $D_k = L_k$ from the left and $D_{d-k} = L_{d-k}$ from the right, giving $r_k^{\mathrm {TT}}(T_{d,R}) \le \min (|L_k|, |L_{d-k}|)$. Explicitly, setting $m := \lfloor d/2 \rfloor$, the first $m$ cores propagate the prefix squared norm $s_k \in L_k$ via $0/1$ transitions $(G_k)_{s_{k-1},x_k,s_k} = {\mathbf{1}}\{s_{k-1} + x_k^2 = s_k\}$ (with $s_0 := 0$), the last $d - m - 1$ cores propagate the suffix squared norm $t_k \in L_{d-k}$ symmetrically from the right (with $t_d := 0$), and core $m+1$ joins them via $(G_{m+1})_{s_m, x_{m+1}, t_{m+1}} = {\mathbf{1}}\{s_m + x_{m+1}^2 + t_{m+1} \le N\}$; since every entry lies in $\{0,1\}$, this yields bond dimensions $\min (|L_k|, |L_{d-k}|)$ over every field ${\mathbb{F}}$. When $d \ge 8$, every cut $k \in \{1,\dots ,d-1\}$ satisfies either $d-k \ge 4$ or $k \ge 4$. By Proposition 2.2, $r_k^{\mathrm {TT}}(T_{d,R}) = \operatorname{rank} _{k:(d-k),{\mathbb{F}} }(T_{d,R})$ equals $|L_k|$ when $d-k \ge 4$ and $|L_{d-k}|$ when $k \ge 4$; since $L_1 \subseteq L_2 \subseteq L_3 \subseteq L_4 = [0,N]$, this matches $\min (|L_k|, |L_{d-k}|)$ identically. □

**Example 2.10.** At $d = 8$ and $R = 10$ ($N = 100$), $|L_1| = 11$, $|L_2| = 44$, $|L_3| = 101 - 15 = 86$, and $|L_4| = 101$, so the exact TT-rank profile over every field is $(11, 44, 86, 101, 86, 44, 11)$.

## 3 Dimension-Seven Border Rank via Unimodular Koszul Flattenings

In dimension seven, every matrix flattening $k:(7-k)$ has $\min (k, 7-k) \le 3$, so by Proposition 2.2 the largest matrix flattening rank is $\operatorname{rank} _{3:4}(T_{7,R}) = N + 1 - g(N)$, which falls short of the universal upper bound $N+1$ by $g(N) = N/6 + O(\log N)$ (strictly positive for every $R \ge 3$, starting with $9 < 10$ at $R = 3$). We now prove that all four border ranks of $T_{7,R}$ nevertheless equal $R^2 + 1$ for every $R \ge 1$.

### 3.1 The $\Lambda ^1$ Koszul flattening and the unimodular gap certificate

We state the $a = 3, p = 1$ case of the Koszul flattening bound of Landsberg and Ottaviani [24, Thm. 2.1, p. 289] (stated there over ${\mathbb{C}}$; the same short proof below yields both the arbitrary-field CP bound and the real and complex border-rank bounds directly).

**Lemma 3.1 ($\Lambda ^1$ Koszul flattening bound [24]).** Let ${\mathbb{F}}$ be any field, and let $T = (Y_a, Y_b, Y_c) \in {\mathbb{F}} ^3 \otimes {\mathbb{F}} ^{m_1} \otimes {\mathbb{F}} ^{m_2}$ be a $3$-way tensor with slices $Y_a, Y_b, Y_c \in {\mathbb{F}} ^{m_1 \times m_2}$. Define the $3m_1 \times 3m_2$ block matrix

$$
\Phi (T) := \begin {pmatrix} 0 & Y_c & -Y_b \\ -Y_c & 0 & Y_a \\ Y_b & -Y_a & 0 \end {pmatrix}. \tag{6}
$$

Then $\operatorname{rank} _{\mathbb{F}} (\Phi (T)) \le 2\,\operatorname{rank} _{\mathrm {CP},{\mathbb{F}} }(T)$. Moreover, when ${\mathbb{F}} \in \{{\mathbb{R}} ,{\mathbb{C}} \}$,

$$
\operatorname{rank} _{\mathbb{F}} (\Phi (T)) \le 2\,{\underline{\mathrm{R}}} _{\mathbb{F}} (T).
$$

No invertibility hypothesis on any slice is required.

**Proof.** The map $T \mapsto \Phi (T)$ is ${\mathbb{F}}$-linear. On a rank-one tensor $T_1 = (\alpha _a,\alpha _b,\alpha _c) \otimes u \otimes v$,

$$
\Phi (T_1) = \begin {pmatrix} 0 & \alpha _c & -\alpha _b \\ -\alpha _c & 0 & \alpha _a \\ \alpha _b & -\alpha _a & 0 \end {pmatrix} \otimes (u v^{\mathsf{T}} ).
$$

The $3 \times 3$ factor annihilates $(\alpha _a,\alpha _b,\alpha _c)^{\mathsf{T}}$ (over every field, including characteristic $2$), so its rank is at most $2$, hence $\operatorname{rank} _{\mathbb{F}} (\Phi (T_1)) \le 2$. Subadditivity of matrix rank gives $\operatorname{rank} _{\mathbb{F}} (\Phi (T')) \le 2r$ whenever $\operatorname{rank} _{\mathrm {CP},{\mathbb{F}} }(T') \le r$. For ${\mathbb{F}} \in \{{\mathbb{R}} ,{\mathbb{C}} \}$, continuity of $\Phi$ and closedness of $\{M : \operatorname{rank} _{\mathbb{F}} (M) \le 2r\}$ pass the inequality to limits. □

To apply Lemma 3.1 to $T_{7,R}$, group the seven axes as $1:3:3$. In each of the two $3$-axis groups ($B$ and $C$), retain one representative $(x,y,z) \in \{-R,\dots ,R\}^3$ of each squared norm $l \in L_3 = [0,N] \setminus G$, of size $m := |L_3| = N + 1 - g$. In the single-axis group ($A$), restricting to indices $r \in \{0,1,\dots ,R\}$ gives symmetric binary slices $X_{r^2} \in \{0,1\}^{m \times m}$ indexed by $L_3 \times L_3$:

$$
(X_s)_{l,l'} = {\mathbf{1}}\{l + l' + s \le N\} \qquad (s = r^2,\; l,l' \in L_3).
$$

Form the three explicit linear combinations of slices (valid since $0^2 = 0$, $1^2 = 1$, and $4^k = (2^k)^2 \le N$ implies $2^k \le R$):

$$
X_a := X_0 - X_1, \qquad X_b := \sum _{\substack {k \ge 0 \\ 4^k \le N}} X_{4^k}, \qquad X_c := \sum _{\substack {k \ge 0 \\ 4^k \le N}} k\, X_{4^k}, \tag{7}
$$

and set $T^{(3)} := (X_a, X_b, X_c) \in {\mathbb{F}} ^3 \otimes {\mathbb{F}} ^m \otimes {\mathbb{F}} ^m$. Because grouping the seven axes as $1:3:3$ maps rank-one $7$-way tensors to rank-one $3$-way tensors and applying linear maps to the three grouped factors cannot increase CP rank or border rank, ${\underline{\mathrm{R}}} _{\mathbb{C}} (T_{7,R}) \ge {\underline{\mathrm{R}}} _{\mathbb{C}} (T^{(3)})$.

**Lemma 3.2 (Block elimination of $X_a$).** Let $N' := N - G$ and $M := L_3 \setminus N'$, and define the $m \times 2g$ integer matrix

$$
P := \begin {pmatrix} (X_c)_{L_3, N'} & -(X_b)_{L_3, N'} \end {pmatrix} \in {\mathbb{Z}} ^{m \times 2g}.
$$

Over every field ${\mathbb{F}}$,

$$
\operatorname{rank} _{\mathbb{F}} \bigl (\Phi (T^{(3)})\bigr ) \ge 2(N + 1 - 2g) + 2\,\operatorname{rank} _{\mathbb{F}} (P).
$$

**Proof.** By Lemma 2.6, $N' \subseteq L_3$, $|N'| = g$, and $|M| = m - g = N + 1 - 2g$. Moreover, $l \in M \iff l \notin G \text { and } N - l \notin G \iff N - l \in M$. Entrywise,

$$
(X_a)_{l,l'} = {\mathbf{1}}\{l + l' \le N\} - {\mathbf{1}}\{l + l' + 1 \le N\} = {\mathbf{1}}\{l + l' = N\}.
$$

In the partition $L_3 = M \sqcup N'$, the matrix $X_a$ therefore has block form $\begin {pmatrix} J_M & 0 \\ 0 & 0 \end {pmatrix}$, where $(J_M)_{l,l'} = {\mathbf{1}}\{l+l' = N\}$ is a symmetric involution ($J_M^2 = I_M$, size $|M|$).

Split the second and third block rows and columns of $\Phi (T^{(3)})$ according to $L_3 = M \sqcup N'$, and permute the five blocks $(L_3, M, N', M, N')$ to $(L_3, N', N', M, M)$. Since $X_b$ and $X_c$ are symmetric, the permuted matrix is

$$
\widetilde {\Phi } = \begin {pmatrix} 0 & (X_c)_{L_3, N'} & -(X_b)_{L_3, N'} & (X_c)_{L_3, M} & -(X_b)_{L_3, M} \\ -(X_c)_{N', L_3} & 0 & 0 & 0 & 0 \\ (X_b)_{N', L_3} & 0 & 0 & 0 & 0 \\ -(X_c)_{M, L_3} & 0 & 0 & 0 & J_M \\ (X_b)_{M, L_3} & 0 & 0 & -J_M & 0 \end {pmatrix} = \begin {pmatrix} A_{11} & A_{12} \\ A_{21} & D \end {pmatrix},
$$

where $D := \begin {pmatrix} 0 & J_M \\ -J_M & 0 \end {pmatrix}$ is invertible over every field ${\mathbb{F}}$ (with $D^{-1} = -D$ and size $2|M|$). Because the bottom two block rows of $A_{12}$ and the right two block columns of $A_{21}$ vanish identically, $A_{12} D^{-1} A_{21}$ is supported solely in the top-left $L_3 \times L_3$ block. The Schur complement of $D$ therefore has the form

$$
A_{11} - A_{12} D^{-1} A_{21} = \begin {pmatrix} K_M & P \\ -P^{\mathsf{T}} & 0 \end {pmatrix},
$$

giving $\operatorname{rank} _{\mathbb{F}} (\Phi (T^{(3)})) = 2|M| + \operatorname{rank} _{\mathbb{F}} \begin {pmatrix} K_M & P \\ -P^{\mathsf{T}} & 0 \end {pmatrix}$. Let $r := \operatorname{rank} _{\mathbb{F}} (P)$ and choose an invertible $r \times r$ submatrix $P_0$ of $P$. The corresponding $2r \times 2r$ principal submatrix $\begin {pmatrix} K_0 & P_0 \\ -P_0^{\mathsf{T}} & 0 \end {pmatrix}$ has determinant $(\det P_0)^2 \ne 0$ in ${\mathbb{F}}$, so $\operatorname{rank} _{\mathbb{F}} \begin {pmatrix} K_M & P \\ -P^{\mathsf{T}} & 0 \end {pmatrix} \ge 2r$. □

**Lemma 3.3 (Unimodular left inverse for $P$).** For every integer $R \ge 3$ ($g \ge 1$), there exist an explicit integer matrix $W_{\mathrm {rows}} \in {\mathbb{Z}} ^{2g \times m}$ and a column permutation matrix $\Pi \in \{0,1\}^{2g \times 2g}$ interleaving and ordering the columns of $P$ into paired columns such that $Q := W_{\mathrm {rows}} P \Pi \in {\mathbb{Z}} ^{2g \times 2g}$ is block upper triangular with $2 \times 2$ diagonal blocks of determinant $1$. In particular, $\det (Q) = 1$, the integer matrix $L := \Pi Q^{-1} W_{\mathrm {rows}} \in {\mathbb{Z}} ^{2g \times m}$ is an explicit left inverse satisfying $L P = I_{2g}$ over ${\mathbb{Z}}$, and $\operatorname{rank} _{\mathbb{F}} (P) = 2g$ over every field ${\mathbb{F}}$.

**Proof.** Index the $2g$ columns of $P$ by pairs $(c,\gamma ')$ and $(b,\gamma ')$ with $\gamma ' \in G$ (corresponding to $N - \gamma ' \in N'$). Directly from the slice definition,

$$
(X_{4^k})_{l,\,N-\gamma '} = {\mathbf{1}}\{l + (N - \gamma ') + 4^k \le N\} = {\mathbf{1}}\{l + 4^k \le \gamma '\}.
$$

Hence for any two elements $l < l'$ of $L_3$ and any $\gamma ' \in G$,

$$
(X_b)_{l,\,N-\gamma '} - (X_b)_{l',\,N-\gamma '} = \sum _{\substack {k \ge 0 \\ 4^k \le N}} {\mathbf{1}}\bigl \{\gamma ' - 4^k \in [l, l')\bigr \}, \tag{8}
$$

$$
(X_c)_{l,\,N-\gamma '} - (X_c)_{l',\,N-\gamma '} = \sum _{\substack {k \ge 0 \\ 4^k \le N}} k\,{\mathbf{1}}\bigl \{\gamma ' - 4^k \in [l, l')\bigr \}. \tag{9}
$$

Write each $\gamma \in G$ uniquely as $\gamma = 4^{a(\gamma )}(8q + 7)$ with $a(\gamma ), q \ge 0$. Since $N = R^2 = R^2 + 0^2 + 0^2 \in L_3$, every $\gamma \in G$ satisfies $\gamma < N$. Moreover, $4^{a(\gamma )+1} < 7\cdot 4^{a(\gamma )} \le \gamma < N$, so both $k = a(\gamma )$ and $k = a(\gamma ) + 1$ occur in the sums (7). For each $\gamma = 4^a(8q+7) \in G$, set

$$
l_1(\gamma ) := \gamma - 4^a = 4^a(8q + 6), \qquad l_2(\gamma ) := \gamma - 4^{a+1} = 4^a(8q + 3).
$$

Then $0 < l_2(\gamma ) < l_1(\gamma ) < \gamma < N$. Both lie in $L_3$: $l_1(\gamma ) = 2^{2a+1}(4q+3)$ has odd $2$-adic valuation $2a+1$, while $l_2(\gamma )$ has $2$-adic valuation $2a$ and odd part $8q+3 \equiv 3 \pmod 8$; every element of $G$ has even $2$-adic valuation and odd part $\equiv 7 \pmod 8$.

Because $N \in L_3$ exceeds $l_1(\gamma )$ and $l_2(\gamma )$, their successors in $L_3$,

$$
l_1'(\gamma ) := \min \{l \in L_3 : l > l_1(\gamma )\}, \qquad l_2'(\gamma ) := \min \{l \in L_3 : l > l_2(\gamma )\},
$$

exist. Put $I_j(\gamma ) := [l_j(\gamma ), l_j'(\gamma ))$ ($j = 1,2$). Every integer in $I_j(\gamma )$ other than its left endpoint lies in $G$.

Order $G$ totally by the lexicographic order $\prec$ on $(a(\gamma ), \gamma )$:

$$
\gamma \prec \gamma ' \iff a(\gamma ) < a(\gamma '), \quad \text {or}\quad \bigl (a(\gamma ) = a(\gamma ') \text { and } \gamma < \gamma '\bigr ).
$$

We determine all pairs $(x, k)$ with $k \ge 0$, $x \in I_1(\gamma ) \cup I_2(\gamma )$, and $x + 4^k = \gamma ' \in G$ satisfying $\gamma ' \preceq \gamma$:

- **1.** $x = l_1(\gamma ) = 4^a(8q+6)$ ($a \ge 0$):

  - $k < a$: $x + 4^k = 4^k(4^{a-k}(8q+6) + 1)$ has odd part $\equiv 1 \pmod 8$, so $\notin G$.
  - $k = a$: $x + 4^a = \gamma$.
  - $k > a$: $x + 4^k = 2^{2a+1}(4q + 3 + 2^{2(k-a)-1})$ has odd $2$-adic valuation $2a+1$, so $\notin G$.
- **2.** $x = l_2(\gamma ) = 4^a(8q+3)$ ($a \ge 0$):

  - $k < a$: $x + 4^k = 4^k(4^{a-k}(8q+3) + 1)$ has odd part $\equiv 1 \pmod 4$, so $\notin G$.
  - $k = a$: $x + 4^a = 4^{a+1}(2q+1)$; if in $G$, then $a(\gamma ') = a + 1 > a$, so $\gamma \prec \gamma '$.
  - $k = a + 1$: $x + 4^{a+1} = \gamma$.
  - $k \ge a + 2$: $x + 4^k = 4^a(8q + 3 + 4^{k-a})$ has $2$-adic valuation $2a$ and odd part $\equiv 3 \pmod 8$, so $\notin G$.
- **3.** *Any other* $x \in (I_1(\gamma ) \cup I_2(\gamma )) \setminus \{l_1(\gamma ), l_2(\gamma )\}$: such an $x$ belongs to $G$. If $a \ge 1$, then both $l_1(\gamma )$ and $l_2(\gamma )$ are multiples of $4$, so their immediate successors $l_j(\gamma ) + 1 \equiv 1 \pmod 4$ already lie in $L_3$, leaving no interior integers in $I_j(\gamma )$. Thus $a = 0$, and $x > l_2(\gamma ) = \gamma - 4$. Any $\gamma ' \preceq \gamma$ must also have $a(\gamma ') = 0$ and hence $\gamma ' \equiv \gamma \equiv 7 \pmod 8$; combined with $\gamma ' = x + 4^k > \gamma - 4$, this forces $\gamma ' = \gamma$. Then $4^k = \gamma - x < 4$ gives $k = 0$ and $x = \gamma - 1 = l_1(\gamma ) \in L_3$, contradicting $x \in G$.

In every case, no solution has $\gamma ' \prec \gamma$, and the unique solutions with $\gamma ' = \gamma$ are $(l_1(\gamma ), a(\gamma ))$ in $I_1(\gamma )$ and $(l_2(\gamma ), a(\gamma )+1)$ in $I_2(\gamma )$.

Form the $2g \times m$ integer matrix $W_{\mathrm {rows}}$ with row pairs $u_\gamma := e_{l_1(\gamma )}^{\mathsf{T}} - e_{l_1'(\gamma )}^{\mathsf{T}}$ and $v_\gamma := e_{l_2(\gamma )}^{\mathsf{T}} - e_{l_2'(\gamma )}^{\mathsf{T}}$ ordered by $\prec$ on $G$, and let $\Pi \in \{0,1\}^{2g \times 2g}$ be the column permutation matrix that interleaves and orders the columns of $P = [(X_c)_{L_3, N'} \mid -(X_b)_{L_3, N'}]$ into pairs $((c,\gamma ), (b,\gamma ))$ in the same order $\prec$ (note that if $N'$ is already ordered by $\prec$, interleaving alone carries sign $\det (\Pi ) = (-1)^{g(g-1)/2}$, e.g. $-1$ at $R = 4, g = 2$). Because $P$ carries $+X_c$ in its $(c,\gamma )$ columns and $-X_b$ in its $(b,\gamma )$ columns, equations (8)–(9) show that $Q := W_{\mathrm {rows}} P \Pi \in {\mathbb{Z}} ^{2g \times 2g}$ is block upper triangular with $2 \times 2$ diagonal blocks

$$
\begin {pmatrix} a(\gamma ) & -1 \\ a(\gamma ) + 1 & -1 \end {pmatrix}, \qquad \det \begin {pmatrix} a(\gamma ) & -1 \\ a(\gamma ) + 1 & -1 \end {pmatrix} = 1.
$$

Hence $\det (Q) = 1$, so $Q^{-1} \in {\mathbb{Z}} ^{2g \times 2g}$ and $L := \Pi Q^{-1} W_{\mathrm {rows}} \in {\mathbb{Z}} ^{2g \times m}$ satisfies $L P = I_{2g}$ over ${\mathbb{Z}}$ (since $L P = \Pi Q^{-1}(W_{\mathrm {rows}} P \Pi )\Pi ^{-1}$); reducing modulo any characteristic yields $\operatorname{rank} _{\mathbb{F}} (P) = 2g$ over every field ${\mathbb{F}}$. □

**Theorem 3.4 (Border rank in dimension seven).** For every integer $R \ge 1$, the seven-dimensional centred closed lattice ball indicator tensor $T_{7,R}$ satisfies

$$
{\underline{\mathrm{R}}} _{\mathbb{C}} (T_{7,R}) = {\underline{\mathrm{R}}} _{\mathbb{R}} (T_{7,R}) = {\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{C}} }(T_{7,R}) = {\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{R}} }(T_{7,R}) = R^2 + 1.
$$

**Proof.** For $R \in \{1,2\}$, $g(N) = 0$ and Lemma 3.2 already gives $\operatorname{rank} _{\mathbb{C}} (\Phi (T^{(3)})) \ge 2(N+1)$. For $R \ge 3$, Lemmas 3.2 and 3.3 give

$$
\operatorname{rank} _{\mathbb{C}} \bigl (\Phi (T^{(3)})\bigr ) \ge 2(N + 1 - 2g) + 4g = 2(N + 1).
$$

By Lemma 3.1, $2\,{\underline{\mathrm{R}}} _{\mathbb{C}} (T_{7,R}) \ge 2\,{\underline{\mathrm{R}}} _{\mathbb{C}} (T^{(3)}) \ge 2(N+1)$, so ${\underline{\mathrm{R}}} _{\mathbb{C}} (T_{7,R}) \ge N+1$. Proposition 2.4 and (1) yield equality for all four border ranks. □

### 3.2 Failure of $1_A$-genericity on $L_3 \times L_3$

When a $3 \times m \times m$ tensor $(X(\alpha ), X(\beta ), X(\gamma ))$ has an invertible slice $X(\alpha )$, taking the Schur complement of $\begin {pmatrix} 0 & X(\alpha ) \\ -X(\alpha ) & 0 \end {pmatrix}$ in (6) yields $\operatorname{rank} (\Phi ) = 2m + \operatorname{rank} (X(\gamma ) X(\alpha )^{-1} X(\beta ) - X(\beta ) X(\alpha )^{-1} X(\gamma ))$, recovering Strassen’s commutator inequality [37]. Following Jelisiejew, Landsberg, and Pal [20], the grouped $1:3:3$ tensor restricted to $L_3 \times L_3$ is $1_A$*-generic* iff some linear combination $X(\alpha ) = \sum _{r=0}^R \alpha _r X_{r^2}$ is invertible. Although $1_A$-genericity holds for small radii—for example, the explicit witness $\alpha _r = r + 1$ ($0 \le r \le R$) achieves full rank $m$ on $L_3 \times L_3$ modulo both $1{,}000{,}003$ and $1{,}000{,}033$ (and hence over every field of characteristic $0$) for every $1 \le R \le 14$—it fails for infinitely many $R$, so Strassen’s invertible-slice route cannot prove Theorem 3.4 uniformly.

**Proposition 3.5 (Failure of $1_A$-genericity for $R = 71\cdot 2^k$).** For any $R \ge 1$ ($N = R^2$, $m = |L_3|$) and any integer $0 \le x < N$, every linear combination $X(\alpha ) = \sum _{r=0}^R \alpha _r X_{r^2}$ on $L_3 \times L_3$ over any field satisfies

$$
\operatorname{rank} X(\alpha ) \le m - \max \bigl (0,\, g(x) + g(N - x - 1) - g(N)\bigr ).
$$

In particular, the $L_3 \times L_3$ restriction of $T_{7,R}$ fails to be $1_A$-generic for every $R = 71\cdot 2^k$ ($k \ge 0$).

**Proof.** Because $(X_{r^2})_{l,l'} = 0$ whenever $l + l' > N$, every row $l \in L_{>x} := L_3 \cap (x, N]$ is supported solely on columns $l' \in L_{< N-x} := L_3 \cap [0, N-x)$. Counting elements gives

$$
|L_{>x}| = (N - x) - \bigl (g(N) - g(x)\bigr ), \qquad |L_{< N-x}| = (N - x) - g(N - x - 1),
$$

so $|L_{>x}| - |L_{< N-x}| = g(x) + g(N - x - 1) - g(N)$, forcing at least that many linear dependencies among the rows in $L_{>x}$.

At $R = 71$ ($N = 5041$) and $x = 448 = 64 \cdot 7$, direct enumeration gives $g(448) = 74$, $g(4592) = 764$, and $g(5041) = 837$, so $g(448) + g(4592) - g(5041) = 1$. Every element of $G$ is either $\equiv 7 \pmod 8$ or $4$ times an element of $G$; counting integers $\equiv 7 \pmod 8$ in $[0, 4n-1]$ gives $\lfloor n/2 \rfloor$ for all $n \ge 1$, yielding the exact recurrences

$$
g(4n) = \left \lfloor \frac {n}{2} \right \rfloor + g(n), \qquad g(4n - 1) = \left \lfloor \frac {n}{2} \right \rfloor + g(n - 1) \qquad (n \ge 1). \tag{10}
$$

When $x$ is even, $\lfloor x/2 \rfloor + \lfloor (N-x)/2 \rfloor = \lfloor N/2 \rfloor$, so replacing $(N,x)$ by $(4N, 4x)$ preserves $g(x) + g(N-x-1) - g(N)$ identically. Since $x = 448$ is even, induction on $k \ge 0$ gives $g(4^k \cdot 448) + g(4^k \cdot 5041 - 4^k \cdot 448 - 1) - g(4^k \cdot 5041) = 1$ for every $R = 71\cdot 2^k$. □

Direct search over $R \le 200$ shows that the five smallest radii satisfying $\max _{0 \le x < N}(g(x) + g(N-x-1) - g(N)) > 0$ are $R = 71, 123, 142, 153, 185$; choosing the slice $X_a = X_0 - X_1$ (which is singular if and only if $g(N) > 0$, i.e. for all $R \ge 3$) in Theorem 3.4 bypasses this obstruction completely.

## 4 Low-Dimensional Border Rank, Sharpness of $d = 7$, and Non-Monotonicity

We now turn to dimensions $d \in \{3,4,5,6\}$, proving that $d = 7$ is the exact threshold for attaining border rank $R^2+1$ uniformly in $R$ (indeed, at every $R \ge 3$), computing exact border ranks in $d = 6$ for all dyadic radii, certifying strict non-monotonicity in $d = 5$, and proving an unconditional ceiling for all $3$-way Koszul flattenings. For the upper bounds in Subsections 4.1–4.4 we work in the real and complex polynomial models (2)–(3), and write $s_d(M) := {\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{R}} }(S_{d,M})$.

### 4.1 Extraction primitives and the complete radius-two border-rank table

**Lemma 4.1 (Extraction and differential primitives).** Let $U(t), V(t), W(t) \in {\mathbb{R}} ^{R+1}[t]$ be vector-valued polynomials, and fix integers $d \ge 1$ and $M \ge 0$.

- **(a)** $[t^{\le M}] U(t)^d$ and $[t^M] U(t)^d$ each have real symmetric border rank at most $M + 1$.
- **(b)** $[t^M]\bigl (U(t)^d + d U(t)^{d-1} V(t)\bigr )$ and $[t^M]\bigl (d U(t)^{d-1} V(t)\bigr )$ each have real symmetric border rank at most $2(M + 1)$.
- **(c)** For $d \ge 2$, $[t^M]\bigl (d(d-1) U(t)^{d-2} V(t) W(t)\bigr )$ has real symmetric border rank at most $4(M + 1)$.
- **(d)** For $d \ge 2$, $[t^M]\bigl (\binom {d}{2} U(t)^{d-2} V(t)^2\bigr )$ has real symmetric border rank at most $3(M + 1)$.

**Proof.** Fix $M+1$ distinct real nodes $c_0,\dots ,c_M$ and solve the invertible Vandermonde systems $\sum _{i=0}^M \mu _i^{(n)} c_i^r = \delta _{n,r}$ ($0 \le n, r \le M$).

- **(a)** As in Proposition 2.4,

  $$
  \begin{align*}
  \sum _{i=0}^M \Biggl (\sum _{n=0}^M \mu _i^{(n)} \varepsilon ^{-n}\Biggr ) U(\varepsilon c_i)^d &= [t^{\le M}] U(t)^d + O(\varepsilon ), \\ \varepsilon ^{-M} \sum _{i=0}^M \mu _i^{(M)} U(\varepsilon c_i)^d &= [t^M] U(t)^d + O(\varepsilon ),
  \end{align*}
  $$

  each using $M+1$ terms.
- **(b)** Because $U, V, W$ are polynomials, the Taylor remainders in parts (b)–(d) are uniform on compact neighbourhoods of $t = 0$. For $t$ in a compact neighbourhood of $0$, $\delta ^{-1}\bigl ((U(t)+\delta V(t))^d - (1-\delta ) U(t)^d\bigr ) = U(t)^d + d U(t)^{d-1} V(t) + O(\delta )$ (and replacing $(1-\delta )$ by $1$ gives $d U(t)^{d-1} V(t) + O(\delta )$). Applying $\varepsilon ^{-M}\sum _{i=0}^M \mu _i^{(M)} (\cdot )(\varepsilon c_i)$ with $\delta = \varepsilon ^{M+1}$ produces error $O(\varepsilon ) + O(\delta /\varepsilon ^M) = O(\varepsilon )$ using $2(M+1)$ terms.
- **(c)** Similarly, $\delta ^{-2}\bigl ((U+\delta V+\delta W)^d - (U+\delta V)^d - (U+\delta W)^d + U^d\bigr ) = d(d-1) U^{d-2} V W + O(\delta )$ uses $4$ terms; setting $\delta = \varepsilon ^{M+1}$ and extracting $[t^M]$ uses $4(M+1)$ terms.
- **(d)** Finally, $(2\delta ^2)^{-1}\bigl ((U+\delta V)^d + (U-\delta V)^d - 2U^d\bigr ) = \binom {d}{2} U^{d-2} V^2 + O(\delta ^2)$ uses $3$ terms, giving $3(M+1)$ terms with $\delta = \varepsilon ^{M+1}$. □

**Theorem 4.2 (Complete border-rank table at $R = 2$).** For every dimension $d \ge 1$, all four border ranks of the radius-two indicator tensor $T_{d,2}$ ($N = 4$) coincide and take the values in Table 2.

**Table 2:** Exact border ranks of $T_{d,2}$ ($R = 2$, $N = 4$) across all dimensions $d \ge 1$.

| Dimension $d$ | $1$ | $2$ | $3$ | $4$ | $5$ | $\ge 6$ |
| --- | --- | --- | --- | --- | --- | --- |
| ${\underline{\mathrm{R}}} _{\mathbb{C}} = {\underline{\mathrm{R}}} _{\mathbb{R}} = {\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{C}} } = {\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{R}} }$ | $1$ | $3$ | $3$ | $3$ | $4$ | $5$ |

**Proof.** Write $x = x_0$, $y = x_1$, $w = x_2$. A lattice point in $\{-2,\dots ,2\}^d$ has squared norm $\le 4$ iff either it has no $\pm 2$ and at most four $\pm 1$’s, or it has one $\pm 2$ and all other coordinates $0$. Thus

$$
F_{d,2}(x,y,w) = \sum _{k=0}^{\min (4,d)} \binom {d}{k} x^{d-k} y^k + d x^{d-1} w. \tag{11}
$$

- $d = 1$: $F_{1,2} = x + y + w$ is a nonzero vector, so all border ranks equal $1$.
- $d = 2$: $F_{2,2} = (x+y)^2 + 2xw$ corresponds to the $3 \times 3$ matrix $\begin {pmatrix} 1 & 1 & 1 \\ 1 & 1 & 0 \\ 1 & 0 & 0 \end {pmatrix}$ of determinant $-1$, so matrix rank and all border ranks equal $3$.
- $d \in \{3,4\}$: here $\min (4,d) = d$, so $F_{d,2} = (x+y)^d + d x^{d-1} w = (x+y)^d + \lim _{\varepsilon \to 0} \varepsilon ^{-1}((x+\varepsilon w)^d - x^d)$, giving ${\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{R}} }(T_{d,2}) \le 3$. Conversely, at $d = 3$, $L_1 = \{0,1,4\}$ and $L_2 = \{0,1,2,4\}$ give row thresholds $4, 2, 0$ (all distinct), so $\operatorname{rank} _{1:2}(T_{3,2}) = 3$; at $d = 4$, $L_2 = \{0,1,2,4\}$ gives $2:2$ row thresholds $4, 2, 2, 0$ (three distinct), so $\operatorname{rank} _{2:2}(T_{4,2}) = 3$ (and Proposition 2.3 also gives $\operatorname{rank} _{1:3}(T_{4,2}) = 3$).
- $d = 5$: $F_{5,2} = (x+y)^5 - y^5 + 5 x^4 w = (x+y)^5 - y^5 + \lim _{\varepsilon \to 0} \varepsilon ^{-1}((x+\varepsilon w)^5 - x^5)$ gives ${\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{R}} }(T_{5,2}) \le 4$. Conversely, $L_2 = \{0,1,2,4\}$ and $L_3 = \{0,1,2,3,4\}$ give four distinct $2:3$ row thresholds $4, 3, 2, 0$, so $\operatorname{rank} _{2:3}(T_{5,2}) = 4$.
- $d \ge 6$: Proposition 2.4 gives ${\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{R}} }(T_{d,2}) \le 5$. Conversely, since $g(4) = 0$, both sides of the $3:(d-3)$ flattening attain all five levels $\{0,1,2,3,4\}$, giving $\operatorname{rank} _{3:(d-3)}(T_{d,2}) = 5$ (by Proposition 2.7 for $d=6$ and Proposition 2.2(c) for $d \ge 7$). □

### 4.2 Mod-$4$ ball identities, mod-$8$ sphere recursions, and sharpness of $d = 7$

Separate even and odd coordinate magnitudes $k \in \{0,\dots ,R\}$ by defining

$$
E(t) := \sum _{\substack {0 \le k \le R \\ k \text { even}}} t^{k^2/4} x_k, \qquad O(t) := \sum _{\substack {1 \le k \le R \\ k \text { odd}}} t^{(k^2-1)/4} x_k.
$$

The key arithmetic lever is that for every odd $k = 2m+1$, $(k^2-1)/4 = m(m+1)$ is *even*. Thus $O(t) = \widetilde {O}(t^2)$ contains only even powers of $t$, where $\widetilde {O}(v) := \sum _{k \text { odd}} v^{(k^2-1)/8} x_k$. Splitting $E(t)$ by $k \bmod 4$ writes $E(t) = E_+(t^2) + t E_-(t^2)$ with

$$
E_+(v) := \sum _{k \equiv 0 \pmod 4} v^{k^2/8} x_k, \qquad E_-(v) := \sum _{k \equiv 2 \pmod 4} v^{(k^2-4)/8} x_k.
$$

**Lemma 4.3 (Mod-$4$ ball identities).** Let $d \in \{3,4,5,6\}$, $R \ge 1$, $N = R^2$, and $q := \lfloor N/4 \rfloor$.

- **(a)** If $R$ is even ($N = 4q$), then

  $$
  \begin{align*}
  F_{3,R} &= [t^{\le q-1}](E(t)+O(t))^3 + S_{3,q}(x_0,x_2,\dots ,x_R), \\ F_{4,R} &= [t^{\le q-1}](E(t)+O(t))^4 + S_{4,q}(x_0,x_2,\dots ,x_R), \\ F_{5,R} &= [t^{\le q-1}](E(t)+O(t))^5 + S_{5,q}(x_0,x_2,\dots ,x_R) - [t^{q-1}] O(t)^5, \\ F_{6,R} &= [t^{\le q-1}](E(t)+O(t))^6 + S_{6,q}(x_0,x_2,\dots ,x_R) - [t^{q-1}]\bigl (O(t)^6 + 6 E(t) O(t)^5\bigr ).
  \end{align*}
  $$

  Furthermore, when $R \equiv 0 \pmod 4$ ($q$ even, $q-1$ odd), we have $[t^{q-1}]O(t)^5 = 0$, $[t^{q-1}]O(t)^6 = 0$, and $[t^{q-1}](6E(t)O(t)^5) = 6[v^{(q-2)/2}](E_-(v)\widetilde {O}(v)^5)$. When $R \equiv 2 \pmod 4$ ($q$ odd, $q-1$ even), we have $[t^{q-1}]O(t)^5 = [v^{(q-1)/2}]\widetilde {O}(v)^5$ and $[t^{q-1}](O(t)^6 + 6E(t)O(t)^5) = [v^{(q-1)/2}](\widetilde {O}(v)^6 + 6E_+(v)\widetilde {O}(v)^5)$.
- **(b)** If $R$ is odd ($N = 4q+1$, where $q = (R^2-1)/4$ is always even since $R^2 \equiv 1 \pmod 8$), then for every $d \in \{3,4,5,6\}$,

  $$
  F_{d,R} = [t^{\le q-1}](E(t)+O(t))^d + [t^q]\bigl (E(t)^d + d E(t)^{d-1} O(t)\bigr ).
  $$

**Proof.** A monomial $x_{k_1}\cdots x_{k_d}$ with exactly $j \in \{0,\dots ,d\}$ odd indices has squared norm $\sum _{i=1}^d k_i^2 = 4Q + j$, where $Q$ is its $t$-degree in $E(t)^{d-j} O(t)^j$. Thus $\sum k_i^2 \le N \iff Q \le M_j := \lfloor (N-j)/4 \rfloor$.

When $N = 4q$, we have $M_0 = q$, $M_j = q-1$ for $1 \le j \le 4$, and $M_j = q-2$ for $j \in \{5,6\}$. Hence $[t^{\le q-1}](E+O)^d$ matches $F_{d,R}$ on $1 \le j \le 4$, omits $[t^q]E(t)^d = S_{d,q}(x_0,x_2,\dots ,x_R)$ at $j = 0$, and overshoots by $[t^{q-1}]$ for $j \in \{5,6\}$. Since $O(t) = \widetilde {O}(t^2)$ is even in $t$, $[t^{q-1}]O(t)^j$ vanishes whenever $q-1$ is odd, and parity selects $E_-$ (for odd $q-1$) or $E_+$ (for even $q-1$) in $[t^{q-1}](6E(t)O(t)^5)$.

When $N = 4q+1$, we have $M_0 = M_1 = q$, $M_j = q-1$ for $2 \le j \le 5$, and $M_6 = q-2$. For $d = 6$, the overshoot at $j = 6$ is $[t^{q-1}]O(t)^6$, which vanishes identically because $q$ is even ($q-1$ odd) while $O(t)^6$ is even in $t$. □

**Lemma 4.4 (Mod-$8$ sphere recursions).** For integers $m \ge 1$ and odd $q' \ge 1$, the sphere border rank $s_d(M) = {\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{R}} }(S_{d,M})$ satisfies:

- **(a)** $d = 3$: $s_3(4n) = s_3(n)$ for all $n \ge 1$, $s_3(1) = 2$, and $s_3(8m+1) \le 4m+2$ ($m \ge 0$).
- **(b)** $d = 4$: $s_4(8m) = s_4(2m)$, $s_4(4) \le 3$, $s_4(4q') \le s_4(q') + \frac {q'+1}{2}$, and $s_4(8m+1) \le 4m+2$ ($m \ge 0$).
- **(c)** $d = 5$: $s_5(8m) \le s_5(2m) + 2m$, $s_5(4) \le 4$, $s_5(4q') \le s_5(q') + q' + 1$, and $s_5(8m+1) \le 4m+2$ ($m \ge 0$).
- **(d)** $d = 6$: $s_6(8m) \le s_6(2m) + 4m$, $s_6(4) \le 5$, $s_6(4q') \le s_6(q') + 3q'$, and $s_6(8m+1) \le 6m+2$ ($m \ge 0$).

**Proof.** For any given $M \ge 1$, truncate to $0 \le k \le \lfloor \sqrt {M}\rfloor$ and write $\sum _{k=0}^{\lfloor \sqrt {M}\rfloor } s^{k^2} x_k = A(s^4) + s B(s^4)$, where

$$
A(u) = \sum _{\substack {0 \le k \le \lfloor \sqrt {M}\rfloor \\ k \text { even}}} u^{k^2/4} x_k = A_+(u^2) + u A_-(u^2), \qquad B(u) = \sum _{\substack {1 \le k \le \lfloor \sqrt {M}\rfloor \\ k \text { odd}}} u^{(k^2-1)/4} x_k = \widetilde {B}(u^2).
$$

- $M = 8m$: only $j \equiv 0 \pmod 4$ contributes to $[s^{8m}](A(s^4) + s B(s^4))^d$, so $S_{d,8m} = [u^{2m}]A(u)^d + \binom {d}{4}[u^{2m-1}]A(u)^{d-4}B(u)^4$. The first term is $S_{d,2m}(x_0,x_2,\dots )$. In the second term, $2m-1$ is odd while $B(u)^4 = \widetilde {B}(u^2)^4$ is even in $u$:

  - $d=3$: absent (indeed $j=0$ is the only term for every $M = 4n$, giving $S_{3,4n} = S_{3,n}$ up to variable relabelling);
  - $d=4$: $[u^{2m-1}]B(u)^4 = 0$, giving $S_{4,8m} = S_{4,2m}$;
  - $d=5$: $5[u^{2m-1}]A(u)B(u)^4 = 5[v^{m-1}]A_-(v)\widetilde {B}(v)^4$, bounded by $2m$ via Lemma 4.1(b);
  - $d=6$: $15[u^{2m-1}]A(u)^2 B(u)^4 = 30[v^{m-1}]A_+(v) A_-(v)\widetilde {B}(v)^4$, which costs at most $4m$ by Lemma 4.1(c).
- $M = 4q'$ ($q'$ *odd, so* $q'-1$ *even):* $S_{d,4q'} = S_{d,q'} + \binom {d}{4}[u^{q'-1}]A(u)^{d-4}B(u)^4$. By Lemma 4.1:

  - $d=4$: $[v^{(q'-1)/2}]\widetilde {B}(v)^4$ costs at most $(q'+1)/2$ by part (a);
  - $d=5$: $5[v^{(q'-1)/2}]A_+(v)\widetilde {B}(v)^4$ costs at most $2\cdot \frac {q'+1}{2} = q'+1$ by part (b);
  - $d=6$: $15[u^{q'-1}]A(u)^2B(u)^4 = 15[v^{(q'-1)/2}]A_+(v)^2\widetilde {B}(v)^4 + 15[v^{(q'-3)/2}]A_-(v)^2\widetilde {B}(v)^4$ (the second term vanishes when $q'=1$), costing at most $3\cdot \frac {q'+1}{2} + 3\cdot \frac {q'-1}{2} = 3q'$ by part (d).
- $M = 8m+1$ ($m \ge 0$): only $j \in \{1,5\}$ satisfies $j \equiv 1 \pmod 4$, giving

  $$
  S_{d,8m+1} = d[u^{2m}]A(u)^{d-1}B(u) + \binom {d}{5}[u^{2m-1}]A(u)^{d-5}B(u)^5
  $$

  (omitting the second term for $d < 5$). Lemma 4.1(b) at degree $2m$ bounds the first term by $2(2m+1) = 4m+2$. For $d=5$, $[u^{2m-1}]B(u)^5 = 0$ since $2m-1$ is odd. For $d=6$, the second term is $6[v^{m-1}]A_-(v)\widetilde {B}(v)^5$ (absent for $m=0$), costing at most $2m$ by Lemma 4.1(b), for a total of $6m+2$.
- *Base cases:* $S_{3,1} = 3x_0^2 x_1$ has border rank $2$ (upper bound by Lemma 4.1(b) at $M=0$, lower bound by $1:2$ flattening rank $2$); $S_{4,4} = 4x_0^3 x_2 + x_1^4$ gives $s_4(4) \le 2 + 1 = 3$; $S_{5,4} = 5x_0^4 x_2 + 5x_0 x_1^4$ gives $s_5(4) \le 2 + 2 = 4$; and Lemma 4.1(a) gives $s_6(4) \le 5$. □

**Theorem 4.5 (Sharpness of the dimension-seven threshold).** For every $d \in \{3,4,5,6\}$ and every integer $R \ge 3$,

$$
{\underline{\mathrm{R}}} _{\mathbb{C}} (T_{d,R}) \le {\underline{\mathrm{R}}} _{\mathbb{R}} (T_{d,R}) \le {\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{R}} }(T_{d,R}) \le \begin {cases} \frac {3}{4} R^2 + 1 & \text {if } R \equiv 0 \pmod 4, \\ \frac {11}{16} R^2 + \frac {9}{4} & \text {if } R \equiv 2 \pmod 4, \\ \frac {3}{4} R^2 + \frac {5}{4} & \text {if } R \text { is odd}. \end {cases}
$$

In every case this bound is strictly less than $R^2 + 1$ for all $R \ge 3$ (and at most $\frac {3}{4}R^2 + \frac {5}{4}$, since $\frac {11}{16}R^2 + \frac {9}{4} \le \frac {3}{4}R^2 + \frac {5}{4}$ for all $R^2 \ge 16$). Together with Theorem 3.4 (and Theorem 4.2, which gives ${\underline{\mathrm{R}}} (T_{d,2}) \le 3 < 5$ for $d \in \{1,2\}$), $d = 7$ is the smallest dimension in which ${\underline{\mathrm{R}}} _{\mathbb{C}} (T_{d,R}) = R^2 + 1$ (or ${\underline{\mathrm{R}}} _{\mathbb{R}} (T_{d,R}) = R^2 + 1$) holds for all $R \ge 1$.

**Proof.** Apply Lemma 4.1 to the identities of Lemma 4.3; in each case the $d = 6$ bound dominates those for $d = 3,4,5$:

- If $R$ is odd ($N = 4q+1$, $q = (R^2-1)/4$): $[t^{\le q-1}](E+O)^d$ takes at most $q$ terms and $[t^q](E^d + dE^{d-1}O)$ takes at most $2(q+1)$ terms, summing to $3q + 2 = \frac {3}{4}R^2 + \frac {5}{4}$, which is $< R^2 + 1$ for all $R \ge 3$.
- If $R \equiv 0 \pmod 4$ ($N = 4q$, $q$ even): for $d = 6$, the three pieces in Lemma 4.3(a) take at most $q$, $s_6(q) \le q+1$ (Lemma 4.1(a)), and $2\cdot (q/2) = q$ terms, summing to $3q + 1 = \frac {3}{4}R^2 + 1 < R^2 + 1$ for all $R \ge 4$. (For $d \le 5$ the third piece vanishes, giving $\le 2q+1 = \frac {1}{2}R^2 + 1$.)
- If $R \equiv 2 \pmod 4$ ($N = 4q$, $q = (R/2)^2 = 8m+1$): for $d = 6$, Lemma 4.4(d) gives $s_6(q) \le 6m+2 = \frac {3}{4}(q-1)+2$, while Lemma 4.1(a)–(b) bounds the other two pieces by $q$ and $2\cdot \frac {q+1}{2} = q+1$. The sum is $2q + 1 + \frac {3}{4}(q-1) + 2 = \frac {11}{4}q + \frac {9}{4} = \frac {11}{16}R^2 + \frac {9}{4}$, which is $\le \frac {3}{4}R^2 + \frac {5}{4} < R^2 + 1$ for every $R^2 \ge 16$, in particular for every $R \equiv 2 \pmod 4$ with $R \ge 6$ (and equals $5$ at $R = 2$). (For $d \le 5$ the bound is $\le \frac {1}{2}R^2 + 2$.) □

### 4.3 Exact dyadic border rank in dimension six

Unrolling Lemma 4.4(d) along powers of two matches the $3:3$ flattening rank of Proposition 2.7 to the exact integer.

**Theorem 4.6 (Exact dyadic border rank and dyadic-tower bound in $d = 6$).** For every integer $k \ge 1$, the six-dimensional indicator tensor $T_{6,2^k}$ ($N = 4^k$) satisfies

$$
{\underline{\mathrm{R}}} _{\mathbb{C}} (T_{6,2^k}) = {\underline{\mathrm{R}}} _{\mathbb{R}} (T_{6,2^k}) = {\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{C}} }(T_{6,2^k}) = {\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{R}} }(T_{6,2^k}) = N + 1 - 2g(N) = \frac {2}{3}\cdot 4^k + \frac {7}{3}.
$$

More generally, for every odd integer $r \ge 1$ and every integer $a \ge 2$,

$$
{\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{R}} }(T_{6,2^a r}) \le \frac {2}{3}(2^a r)^2 + \frac {13}{12} r^2 + \frac {5}{4}.
$$

**Proof.** For $k = 1$ ($R = 2$), Theorem 4.2 gives $5 = (2\cdot 4 + 7)/3$. Assume $k \ge 2$.

- *Lower bound.* Proposition 2.7 gives ${\underline{\mathrm{R}}} _{\mathbb{C}} (T_{6,R}) \ge \operatorname{rank} _{3:3}(T_{6,R}) = N + 1 - 2g(N)$. Applying the recurrence $g(4n) = \lfloor n/2 \rfloor + g(n)$ from (10) inductively from $g(4) = 0$ yields $g(4^k) = \sum _{j=0}^{k-2} 2\cdot 4^j = \frac {2}{3}(4^{k-1} - 1)$ for all $k \ge 1$, so

  $$
  N + 1 - 2g(N) = 4^k + 1 - \frac {4}{3}(4^{k-1} - 1) = \frac {2}{3}\cdot 4^k + \frac {7}{3}.
  $$
- *Upper bound.* For $a = 1$, $s_6(4) \le 5$. For $a \ge 2$, writing $4^a = 8\cdot (2\cdot 4^{a-2})$ in Lemma 4.4(d) yields $s_6(4^a) \le s_6(4^{a-1}) + 2\cdot 4^{a-1}$. Unrolling gives

  $$
  s_6(4^a) \le 5 + 2\sum _{j=1}^{a-1} 4^j = 5 + \frac {8}{3}(4^{a-1} - 1) = \frac {2}{3}\cdot 4^a + \frac {7}{3} \qquad (a \ge 1).
  $$

  At $R = 2^k$ ($k \ge 2$), $q = 4^{k-1}$ is even, so Lemma 4.3(a) and Lemma 4.1(a)–(b) yield

  $$
  {\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{R}} }(T_{6,2^k}) \le 2q + s_6(q) \le 2\cdot 4^{k-1} + \frac {2}{3}\cdot 4^{k-1} + \frac {7}{3} = \frac {2}{3}\cdot 4^k + \frac {7}{3},
  $$

  matching the lower bound identically.
- *General dyadic towers* $R = 2^a r$ ($r$ *odd,* $a \ge 2$). Since $r^2 \equiv 1 \pmod 8$, Lemma 4.4(d) gives $s_6(r^2) \le \frac {3}{4}(r^2 - 1) + 2 = \frac {3}{4}r^2 + \frac {5}{4}$, then $s_6(4r^2) \le s_6(r^2) + 3r^2 \le \frac {15}{4}r^2 + \frac {5}{4}$. For $a \ge 3$, unrolling $s_6(4^j r^2) \le s_6(4^{j-1}r^2) + 2\cdot 4^{j-1}r^2$ from $j = 2$ to $a-1$ gives

  $$
  s_6(4^{a-1}r^2) \le \frac {15}{4} r^2 + \frac {5}{4} + 2r^2 \sum _{j=2}^{a-1} 4^{j-1} = \frac {2}{3}\cdot 4^{a-1} r^2 + \frac {13}{12} r^2 + \frac {5}{4},
  $$

  which holds at $a = 2$ as well since $\frac {2}{3}\cdot 4 + \frac {13}{12} = \frac {15}{4}$. Adding $2q = 2\cdot 4^{a-1} r^2$ from Lemma 4.3(a) yields $\frac {2}{3}\cdot 4^a r^2 + \frac {13}{12}r^2 + \frac {5}{4}$. □

**Remark 4.7 (Exact small-$R$ equalities in $d = 6$).** Comparing Theorems 4.5–4.6 with Proposition 2.7 ($\operatorname{rank} _{3:3}(T_{6,R}) = N + 1 - 2g(N)$) matches all four border ranks to the $3:3$ flattening rank for $R = 1$ (with Proposition 2.4), $R \in \{3,5\}$, every dyadic $R = 2^k$ ($k \ge 1$), and also $R \in \{6,10\}$ via Lemma 4.4(d): $s_6(9) \le 8$ gives $2(9)+1+8 = 27$ (matching $\operatorname{rank} _{3:3}(T_{6,6})$), and $s_6(25) \le 20$ gives $2(25)+1+20 = 71$ (matching $\operatorname{rank} _{3:3}(T_{6,10})$; Table 3). The first undecided case is $T_{6,7}$, whose four border ranks lie in $[36, 38]$.

### 4.4 Upper bounds in $d = 3, 4, 5$ and strict non-monotonicity in $d = 5$

**Theorem 4.8 (Border-rank upper bounds in dimensions $3, 4, 5$).** For every integer $R \ge 1$:

- **(a)** Dimension five ($d = 5$): ${\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{R}} }(T_{5,R}) < R^2 + 1$ for all $R \ge 2$, with

  $$
  {\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{R}} }(T_{5,R}) \le \begin {cases} \frac {1}{2} R^2 + 1 & \text {if } R \equiv 0 \pmod 4, \\ \frac {1}{2} R^2 + 2 & \text {if } R \equiv 2 \pmod 4, \\ \frac {3}{4} R^2 + \frac {5}{4} & \text {if } R \text { is odd}, \end {cases}
  $$

  sharpened for dyadic radii $R = 2^k$ ($k \ge 2$) to ${\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{R}} }(T_{5,2^k}) \le \frac {1}{3} R^2 + \frac {8}{3}$.
- **(b)** Dimension four ($d = 4$):

  $$
  {\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{R}} }(T_{4,R}) \le \begin {cases} \frac {1}{2} R^2 + 1 & \text {if } R \equiv 0 \pmod 4, \\ \frac {3}{8} R^2 + \frac {3}{2} & \text {if } R \equiv 2 \pmod 4, \\ \frac {3}{4} R^2 + \frac {5}{4} & \text {if } R \text { is odd}, \end {cases}
  $$

  sharpened for dyadic radii $R = 2^k$ ($k \ge 2$) to ${\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{R}} }(T_{4,2^k}) \le \frac {1}{4} R^2 + 3$.
- **(c)** Dimension three ($d = 3$):

  - **(i)** Mod-$4$/mod-$8$ bounds: ${\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{R}} }(T_{3,2^k}) \le \frac {1}{4} R^2 + 2$ ($k \ge 1$), ${\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{R}} }(T_{3,R}) \le \frac {3}{8} R^2 + \frac {3}{2}$ ($R \equiv 2 \pmod 4$), and at $R = 3$ all four border ranks equal $4$.
  - **(ii)** Missing-levels Vandermonde: ${\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{R}} }(T_{3,R}) \le R^2 + 1 - g(R^2) \sim \frac {5}{6} R^2$.
  - **(iii)** Slice-by-slice $2\mathrm {D}$ disks (exact real CP rank):

    $$
    {\underline{\mathrm{R}}} _{\mathbb{R}} (T_{3,R}) \le \operatorname{rank} _{\mathrm {CP},{\mathbb{R}} }(T_{3,R}) \le \sum _{k=0}^R \operatorname{rank} \bigl (D_{\sqrt {R^2 - k^2}}(0,0)\bigr ) \sim \frac {\pi }{4}(2 - \sqrt {2})\, R^2 \approx 0.4601\, R^2,
    $$

    where $D_\rho (0,0)$ is the centred $2\mathrm {D}$ lattice disk indicator matrix of radius $\rho$.
  - **(iv)** Generic cubic complex bound: by the Alexander–Hirschowitz theorem [1], for every $R \ne 4$,

    $$
    {\underline{\mathrm{R}}} _{\mathbb{C}} (T_{3,R}) \le {\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{C}} }(T_{3,R}) \le \left \lceil \frac {(R+2)(R+3)}{6} \right \rceil \sim \frac {1}{6} R^2
    $$

    (with $8$ at $R = 4$, and $8$ rather than $10$ at $R = 5$ because slices $x_1$ and $x_2$ coincide in $T_{3,5}$).

**Proof.** (a) For $R = 2^k$ ($k \ge 2$), Lemma 4.4(c) with $s_5(4) \le 4$ unrolls $s_5(4^a) \le s_5(4^{a-1}) + 4^{a-1}$ to $s_5(4^a) \le 4 + \frac {4}{3}(4^{a-1}-1) = \frac {1}{3}4^a + \frac {8}{3}$; then Lemma 4.3(a) gives $q + s_5(q) \le 4^{k-1} + \frac {1}{3}4^{k-1} + \frac {8}{3} = \frac {1}{3}4^k + \frac {8}{3}$. For $R \equiv 0 \pmod 4$, $q$ is even so $[t^{q-1}]O(t)^5 = 0$, giving $q + s_5(q) \le 2q + 1 = \frac {1}{2}R^2 + 1$. For $R \equiv 2 \pmod 4$, $q = (R/2)^2 = 8m+1$ is odd, so Lemma 4.3(a), Lemma 4.4(c), and Lemma 4.1(a) give $q + (4m+2) + \frac {q+1}{2} = 2q + 2 = \frac {1}{2}R^2 + 2$. For odd $R$, Lemma 4.3(b) gives $3q + 2 = \frac {3}{4}R^2 + \frac {5}{4}$. Strict inequality $< R^2 + 1$ holds at $R = 2$ by Theorem 4.2 and for $R \ge 3$ by Theorem 4.5.

(b) For $R \equiv 0 \pmod 4$, Lemma 4.3(a) and Lemma 4.1(a) give $q + s_4(q) \le 2q + 1 = \frac {1}{2}R^2 + 1$. For dyadic $R = 2^k$ ($k \ge 2$), Lemma 4.4(b) gives $s_4(4^a) = s_4(4) \le 3$ for all $a \ge 1$, sharpening this to $q + s_4(q) \le \frac {1}{4}R^2 + 3$. For $R \equiv 2 \pmod 4$, $s_4(q) \le 4m+2 = \frac {q+3}{2}$ gives $q + \frac {q+3}{2} = \frac {3}{8}R^2 + \frac {3}{2}$. Odd $R$ is Theorem 4.5.

(c)(i) By Lemma 4.4(a), $s_3(4^a) = s_3(1) = 2$ for all $a \ge 0$, so Lemma 4.3(a) gives $q + 2 = \frac {1}{4}R^2 + 2$ for $R = 2^k$ ($k \ge 1$), and $q + \frac {q+3}{2} = \frac {3}{8}R^2 + \frac {3}{2}$ for $R \equiv 2 \pmod 4$. At $R = 3$, $F_{3,3} = (x_0+x_1+x_2)^3 - x_2^3 + 3x_0^2 x_3$ gives ${\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{R}} }(T_{3,3}) \le 2 + 2 = 4$, matching $\operatorname{rank} _{1:2}(T_{3,3}) = 4$ (levels $\{0,1,4,9\}$ pair with complements $\{9,8,5,0\} \subseteq A_2$).

(c)(ii) In $v(t)^{\otimes 3} = \sum _{n=0}^{3N} t^n \widetilde {S}_{3,n}$ (where $\widetilde {S}_{3,n}$ is the lattice sphere indicator cropped to $\{-R,\dots ,R\}^3$, agreeing with $S_{3,n}$ for $n \le N$), every term with $n \in G$ vanishes identically. Choosing $m = |L_3| = N+1-g(N)$ positive real nodes $0 < c_1 < \dots < c_m$, the $m \times m$ generalized Vandermonde matrix $[c_i^l]_{l \in L_3,\, 1 \le i \le m}$ is invertible over ${\mathbb{R}}$ by Descartes’ rule of signs (no nonzero linear combination $\sum _{l \in L_3} \alpha _l t^l$ has $m$ positive real roots). Solving $\sum _{i=1}^m \mu _i^{(l)} c_i^{l'} = \delta _{l,l'}$ ($l,l' \in L_3$) and forming $\sum _{i=1}^m (\sum _{l \in L_3} \mu _i^{(l)} \varepsilon ^{-l}) v(\varepsilon c_i)^{\otimes 3} = T_{3,R} + O(\varepsilon )$ gives ${\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{R}} }(T_{3,R}) \le m$.

(c)(iii) Grouping slices $x_3 = \pm k$ ($0 \le k \le R$) writes $T_{3,R} = \sum _{k=0}^R b_k \otimes D_{\sqrt {R^2-k^2}}(0,0)$ (with $b_0 = e_0$). Decomposing each $2\mathrm {D}$ disk into its minimal exact matrix rank gives the inequality, and by the centred disk rank formula $\operatorname{rank} (D_\rho (0,0)) = 2\lfloor \rho \rfloor + 1 - \lfloor \sqrt {2}\rho \rfloor = (2-\sqrt {2})\rho + O(1)$ [36], monotonicity of $\sqrt {R^2-x^2}$ gives $\sum _{k=0}^R \operatorname{rank} (D_{\sqrt {R^2-k^2}}(0,0)) = (2-\sqrt {2})\int _0^R \sqrt {R^2-x^2}\,dx + O(R) = \frac {\pi }{4}(2-\sqrt {2})R^2 + O(R)$ (equivalently, the normalised sum divided by $R^2$ converges to $\frac {\pi }{4}(2-\sqrt {2}) \approx 0.4601$; e.g. $4{,}688 = 0.4688\,R^2$ at $R = 100$).

(c)(iv) Since $F_{3,R} \in S^3({\mathbb{C}} ^{R+1})$, by the Alexander–Hirschowitz theorem [1] the affine cone over the $r$-th secant variety of the cubic Veronese $\nu _3(\mathbb {P}^R)$ fills $S^3({\mathbb{C}} ^{R+1})$ as soon as $r \ge \lceil \binom {R+3}{3}/(R+1) \rceil = \lceil (R+2)(R+3)/6 \rceil$ for $R \ne 4$, and at $r = 8$ for $R = 4$ (the single defective cubic case $n = 5$); over ${\mathbb{C}}$, this affine cone is the Zariski closure of the constructible set of forms of Waring rank $\le r$, which coincides with its Euclidean closure and hence yields ${\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{C}} }(T_{3,R}) \le r$. At $R = 5$, $\{21,22,23,24\} \cap A_2 = \emptyset$, so slices $x_1$ and $x_2$ are identical in $T_{3,5}$, reducing the concise dimension from $6$ to $5$ and sharpening the Alexander–Hirschowitz bound from $10$ to $8$. □

Because dyadic radii $R = 2^k$ ($k \ge 2$) satisfy the upper bound ${\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{R}} }(T_{5,2^k}) \le \frac {1}{3}R^2 + \frac {8}{3}$ while odd radii lack this parity collapse, border rank in dimension five actually *decreases* when the radius increases from $7$ to $8$.

**Theorem 4.9 (Certified strict non-monotonicity of border rank in $d = 5$).** In dimension five, border rank is not monotone in the radius $R$:

$$
{\underline{\mathrm{R}}} _{\mathbb{C}} (T_{5,7}) \ge 30 \;>\; 24 = {\underline{\mathrm{R}}} _{\mathbb{C}} (T_{5,8}) = {\underline{\mathrm{R}}} _{\mathbb{R}} (T_{5,8}) = {\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{C}} }(T_{5,8}) = {\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{R}} }(T_{5,8}).
$$

**Proof.** At $R = 8 = 2^3$, Theorem 4.8(a) yields ${\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{R}} }(T_{5,8}) \le \frac {1}{3}\cdot 64 + \frac {8}{3} = 24$.

For the lower bounds at $R = 7$ and $R = 8$, group the five axes as $1:2:2$ (mapping rank-one $5$-way tensors to rank-one $3$-way tensors), retain one representative of each squared norm in $L_2 = A_2 \cap [0, R^2]$ on each $2$-axis side, and apply to the single axis the linear projection given by the Vandermonde weight matrix $W_R \in {\mathbb{Z}} ^{3 \times (R+1)}$ whose column for slice $k^2$ ($0 \le k \le R$) is $(1, k, k^2)^{\mathsf{T}}$. Since linear maps on the grouped factors cannot increase border rank, ${\underline{\mathrm{R}}} _{\mathbb{C}} (T_{5,R}) \ge {\underline{\mathrm{R}}} _{\mathbb{C}} (X_0, X_1, X_2)$, where for $t \in \{0,1,2\}$ the symmetric integer slice matrices $X_t \in {\mathbb{Z}} ^{|L_2| \times |L_2|}$ have entries

$$
(X_t)_{i,j} = \sum _{\substack {0 \le k \le R \\ k^2 + i + j \le R^2}} k^t \qquad (i,j \in L_2).
$$

Up to block permutation and sign changes, the $\Lambda ^1$ Koszul flattening $\Phi (X_0, X_1, X_2)$ of Lemma 3.1 (written in exterior basis order $01, 02, 12$) is the $3|L_2| \times 3|L_2|$ integer matrix

$$
\Psi _R := \begin {pmatrix} -X_1 & X_0 & 0 \\ -X_2 & 0 & X_0 \\ 0 & -X_2 & X_1 \end {pmatrix}.
$$

Exact Gaussian elimination modulo each of the two primes $p_1 = 1{,}000{,}003$ and $p_2 = 1{,}000{,}033$ gives $\operatorname{rank} _{{\mathbb{F}} _p}(\Psi _7) = 60$ and $\operatorname{rank} _{{\mathbb{F}} _p}(\Psi _8) = 48$ (note $|L_2| = 24$ at $R = 7$ and $|L_2| = 30$ at $R = 8$). Because an integer minor nonzero modulo a prime is nonzero in ${\mathbb{Z}}$ and hence in ${\mathbb{C}}$, we obtain $\operatorname{rank} _{\mathbb{C}} (\Psi _7) \ge 60$ and $\operatorname{rank} _{\mathbb{C}} (\Psi _8) \ge 48$. Lemma 3.1 therefore yields ${\underline{\mathrm{R}}} _{\mathbb{C}} (T_{5,7}) \ge \lceil 60/2 \rceil = 30$ and ${\underline{\mathrm{R}}} _{\mathbb{C}} (T_{5,8}) \ge \lceil 48/2 \rceil = 24$, completing both the exact evaluation at $R = 8$ and the strict drop $30 > 24$. □

Unlike artificial support-inclusion drops (cf. [6]), the drop in Theorem 4.9 occurs along the natural nested family of centred Euclidean ball indicators $T_{5,R}$.

### 4.5 Unconditional ceiling for $3$-way Koszul flattenings and computational tables

To gauge how far Koszul flattenings can push lower bounds in dimensions $3, 4, 5, 6$, we prove a three-line unconditional ceiling covering *every* projection dimension $a$ and exterior degree $p$.

**Theorem 4.10 (Unconditional $3$-way Koszul flattening ceiling).** Let $T \in A \otimes B \otimes C$ be any $3$-way tensor over a field ${\mathbb{F}}$ with concise dimensions $r_B := \operatorname{rank} (T_{B:AC})$ and $r_C := \operatorname{rank} (T_{C:AB})$. For every linear projection $A \to A'$ of dimension $a \ge 2$ and every exterior degree $0 \le p \le a-1$, the Koszul flattening $T_{A'}^{\wedge p} : B^* \otimes \Lambda ^p A' \to C \otimes \Lambda ^{p+1} A'$ of [24, Thm. 2.1] satisfies

$$
\left \lceil \frac {\operatorname{rank} (T_{A'}^{\wedge p})}{\binom {a-1}{p}} \right \rceil \le \left \lceil \frac {a}{a+1}(r_B + r_C) \right \rceil \le r_B + r_C.
$$

**Proof.** Replacing $B$ and $C$ by their concise subspaces $\widetilde {B}$ ($\dim = r_B$) and $\widetilde {C}$ ($\dim = r_C$) leaves $\operatorname{rank} (T_{A'}^{\wedge p})$ unchanged. Comparing $\operatorname{rank} (T_{A'}^{\wedge p})$ against the dimensions of the domain $\widetilde {B}^* \otimes \Lambda ^p A'$ and codomain $\widetilde {C} \otimes \Lambda ^{p+1} A'$, the ratio $x := \operatorname{rank} (T_{A'}^{\wedge p}) / \binom {a-1}{p}$ satisfies

$$
x \le \frac {r_B \binom {a}{p}}{\binom {a-1}{p}} = \frac {a}{a-p}\, r_B \qquad \text {and}\qquad x \le \frac {r_C \binom {a}{p+1}}{\binom {a-1}{p}} = \frac {a}{p+1}\, r_C.
$$

Multiplying the first inequality by $(a-p)/a$, the second by $(p+1)/a$, and adding yields $\frac {a+1}{a}\, x \le r_B + r_C$, hence $x \le \frac {a}{a+1}(r_B + r_C) \le r_B + r_C$ (including when $T = 0$). Taking ceilings yields $\lceil x \rceil \le \lceil \frac {a}{a+1}(r_B + r_C) \rceil \le r_B + r_C$. □

**Corollary 4.11 (Barriers for $T_{d,R}$ in dimensions $d \in \{3,4,5,6\}$).** Across all $3$-way groupings $A:B:C$ of $T_{d,R}$ and all pairs $(a,p)$ with $a \ge 2$ and $0 \le p \le a-1$, the Koszul flattening lower bound is bounded above by:

- **(a)** $2(R+1) = O(R)$ for $d = 3$ (cf. Lovitz [28], which caps all linear flattenings of an $n \times n \times n$ tensor at $2n-1$);
- **(b)** $m_2 + R + 1 = O(R^2/\sqrt {\log R}) = o(R^2)$ for $d = 4$;
- **(c)** $2m_2 = O(R^2/\sqrt {\log R}) = o(R^2)$ for $d = 5$;
- **(d)** $(N + 1 - 2g(N)) + m_2 = \frac {2}{3}R^2 + o(R^2)$ for $d = 6$ (for sufficiently large $R$).

**Proof.** In $d = 3$, the only grouping is $1:1:1$ with $r_B, r_C \le R+1$. In $d = 4$, up to exchanging $B,C$ the groupings are $1:2:1$ and $2:1:1$, giving $r_B + r_C \le m_2 + (R+1)$. In $d = 5$, every $3$-way grouping has $r_B, r_C \le \max (\operatorname{rank} _{1:4}, \operatorname{rank} _{2:3}) \le m_2$, giving $r_B + r_C \le 2m_2$. In $d = 6$, write $h := \operatorname{rank} _{3:3}(T_{6,R}) = N + 1 - 2g(N) \sim \frac {2}{3}R^2$ (Proposition 2.7) and note $\operatorname{rank} _{2:4}(T_{6,R}) = m_2$ (Proposition 2.2(b)); up to swapping $B,C$, the grouping $1:3:2$ gives $h + m_2$, while $2:3:1$ gives at most $h + R + 1 \le h + m_2$, and all remaining groupings ($1:4:1$, $2:2:2$, $3:2:1$, $4:1:1$) give at most $2m_2 = o(R^2)$. □

Tables 3–5 collect our verified border-rank lower and upper bounds for $R = 1,\dots ,10$ in dimensions $d = 6, 5, 4, 3$. Every tabulated Koszul lower bound ($a \in \{3, 5\}$) uses the explicit Vandermonde slice projection with columns $(1, j, \dots , j^{a-1})^{\mathsf{T}}$ ($0 \le j \le R$) and is certified by exact modular Gaussian elimination modulo both $1{,}000{,}003$ and $1{,}000{,}033$; a dash (—) indicates that the requested projection dimension $a$ exceeds the $R+1$ reduced slice indices available on the projected axis. Figure 1 visualises the dimensional threshold at $d = 7$ alongside the $d = 5$ and $d = 6$ border-rank profiles and the $R = 7 \to 8$ drop.

![Radii 1 to 16: border rank reaches R² + 1 in seven dimensions. From radius 3 the 3:4 matrix rank and the six-dimensional upper bound both fall short.](tensor0x-defd637d.svg)

![Five-dimensional border rank bounds at radii 1 to 10. The lower bound at radius 7 is 30, above the proven value of 24 at radius 8.](tensor1x-9eb976cf.svg)

**Figure 1:** Border rank of the centred closed lattice ball indicator $T_{d,R}$ on $\mathbb Z^d$. Dots mark equality of the complex lower and real symmetric upper bounds. (a) In dimension seven the Koszul flattening recovers the $g(R^2)$ levels missed by the best matrix split. In dimension six the mod-$4$/mod-$8$ bound falls below $R^2+1$ for every $R\ge 3$. (b) The $2{:}3$ matrix and $1{:}2{:}2$ Koszul bounds give the lower endpoints of the shaded intervals. The complex border rank drops from at least $30$ to $24$ as $R$ increases from $7$ to $8$.

**Table 3:** Border-rank bounds for $T_{6,R}$ ($R = 1,\dots ,10$ and $R = 16$). Here $\mathrm {UB}_{\mathrm {S},{\mathbb{R}} }$ denotes the best real symmetric border-rank upper bound from Theorems 4.5–4.6 and Remark 4.7. Bold entries indicate exact equality ${\underline{\mathrm{R}}} _{\mathbb{C}} = {\underline{\mathrm{R}}} _{\mathbb{R}} = {\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{C}} } = {\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{R}} } = \operatorname{rank} _{3:3}$; the two remaining rows bracket all four border ranks in $[36,38]$ ($R = 7$) and $[58,62]$ ($R = 9$).

| $R$ | $N+1$ | $\operatorname{rank} _{3:3} = N+1-2g$ | $\mathrm {UB}_{\mathrm {S},{\mathbb{R}} }$ |
| --- | --- | --- | --- |
| $1$ | $2$ | $\mathbf {2}$ | $\mathbf {2}$ |
| $2$ | $5$ | $\mathbf {5}$ | $\mathbf {5}$ |
| $3$ | $10$ | $\mathbf {8}$ | $\mathbf {8}$ |
| $4$ | $17$ | $\mathbf {13}$ | $\mathbf {13}$ |
| $5$ | $26$ | $\mathbf {20}$ | $\mathbf {20}$ |
| $6$ | $37$ | $\mathbf {27}$ | $\mathbf {27}$ |
| $7$ | $50$ | $36$ | $38$ |
| $8$ | $65$ | $\mathbf {45}$ | $\mathbf {45}$ |
| $9$ | $82$ | $58$ | $62$ |
| $10$ | $101$ | $\mathbf {71}$ | $\mathbf {71}$ |
| $16$ | $257$ | $\mathbf {173}$ | $\mathbf {173}$ |

**Table 4:** Border-rank bounds for $T_{5,R}$ and $T_{4,R}$ ($R = 1,\dots ,10$). Koszul bounds in $d = 5$ use the $1:2:2$ grouping ($a = 3, p = 1$); $\mathrm {UB}_{\mathrm {S},{\mathbb{R}} }$ is from Theorems 4.2 and 4.8.

| $R$ | $N+1$ | $d = 5$: $2:3$ | $d = 5$: Koszul | $d = 5$: $\mathrm {UB}_{\mathrm {S},{\mathbb{R}} }$ | $d = 5$: Status | $d = 4$: $2:2$ | $d = 4$: $\mathrm {UB}_{\mathrm {S},{\mathbb{R}} }$ | $d = 4$: Status |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| $1$ | $2$ | $2$ | — | $2$ | Exact $2$ | $2$ | $2$ | Exact $2$ |
| $2$ | $5$ | $4$ | $4$ | $4$ | Exact $4$ | $3$ | $3$ | Exact$3$ |
| $3$ | $10$ | $7$ | $8$ | $8$ | Exact $8$ | $6$ | $8$ | $[6,8]$ |
| $4$ | $17$ | $8$ | $8$ | $8$ | Exact $8$ | $7$ | $7$ | Exact $7$ |
| $5$ | $26$ | $14$ | $17$ | $20$ | $[17,20]$ | $10$ | $20$ | $[10,20]$ |
| $6$ | $37$ | $18$ | $20$ | $20$ | Exact $20$ | $13$ | $15$ | $[13,15]$ |
| $7$ | $50$ | $24$ | $30$ | $38$ | $[30,38]$ | $16$ | $38$ | $[16,38]$ |
| $8$ | $65$ | $23$ | $24$ | $24$ | Exact $24$ ($< 30$) | $19$ | $19$ | Exact $19$ |
| $9$ | $82$ | $37$ | $49$ | $62$ | $[49,62]$ | $28$ | $62$ | $[28,62]$ |
| $10$ | $101$ | $41$ | $49$ | $52$ | $[49,52]$ | $27$ | $39$ | $[27,39]$ |

**Table 5:** Border-rank and exact-CP bounds for $T_{3,R}$ ($R = 1,\dots ,10$): $1:2$ flattening, $1:1:1$ Koszul flattenings ($p=1$ with $a=3$; $p=2$ with $a=5$), real symmetric upper bound $\mathrm {UB}_{\mathrm {S},{\mathbb{R}} }$, slice-by-slice real CP bound, and Alexander–Hirschowitz complex symmetric upper bound.

| $R$ | $1:2$ | Koszul ($a=3,p=1$) | Koszul ($a=5,p=2$) | $\mathrm {UB}_{\mathrm {S},{\mathbb{R}} }$ | Slice CP (${\mathbb{R}}$) | AH (${\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{C}} }$) |
| --- | --- | --- | --- | --- | --- | --- |
| $1$ | $2$ | — | — | $2$ (exact) | $3$ | $2$ |
| $2$ | $3$ | $3$ | — | $3$ (exact) | $5$ | $4$ |
| $3$ | $4$ | $4$ | — | $4$ (exact) | $7$ | $5$ |
| $4$ | $5$ | $6$ | $6$ | $6$ (exact) | $12$ | $8$ |
| $5$ | $5$ | $6$ | $6$ | $20$ | $18$ | $8$ ($10$ unreduced) |
| $6$ | $7$ | $9$ | $9$ | $15$ | $22$ | $12$ |
| $7$ | $7$ | $9$ | $9$ | $38$ | $28$ | $15$ |
| $8$ | $9$ | $12$ | $12$ | $18$ | $36$ | $19$ |
| $9$ | $10$ | $13$ | $15$ | $62$ | $45$ | $22$ |
| $10$ | $10$ | $14$ | $16$ | $39$ | $56$ | $26$ |

## 5 Exact CP and Waring Rank, Arbitrary Fillings, and Strict Separation from Border Rank

We now turn to exact CP rank and weighted Waring rank. Whereas border rank saturates at $R^2 + 1$ for all $d \ge 7$, for the indicator tensor $T_{d,R}$ in characteristic $0$, both exact CP rank and weighted Waring rank grow linearly in $d$ for every fixed $R \ge 1$ and jointly as $\Theta (R^2 d)$ across $R \ge 3$ and $d \ge 7$. The $\Omega (R^2 d)$ CP lower bound holds over every field ${\mathbb{F}}$ for every boundary-nonzero filling $A$ (by contrast, arbitrary boundary-nonzero fillings can have superlinear CP rank in $d$: for instance, at $R = 3$ and $d = 2n$, placing $1$ at the interior points $(v_{i,j}, v_{i,j})$ where $v_{i,j} \in \{0,1\}^n$ has ones in coordinates $1 \le i < j \le n$ and $0$ at all other interior points embeds an $\binom {n}{2} \times \binom {n}{2}$ identity submatrix into the $n:n$ flattening, since $\|(v_{i,j}, v_{k,l})\|_2^2 = 4 < 9$, forcing $\operatorname{rank} _{\mathrm {CP},{\mathbb{F}} }(A) = \Omega (d^2)$).

### 5.1 Elimination lemmas and leftover absorption

Fix $R \ge 1$, $N = R^2$, and an arbitrary field ${\mathbb{F}}$. Say that a tensor $B$ defined on a nonnegative box $\prod _{i=1}^k \{0,\dots ,u_i\}$ ($u_i \le R$) satisfies the *boundary invariant* if $B(x) \ne 0$ whenever $\|x\|_2^2 = N$ and $B(x) = 0$ whenever $\|x\|_2^2 > N$.

**Lemma 5.1 (Decreasing-index elimination).** Suppose $B$ on $\prod _{i=1}^k \{0,\dots ,u_i\}$ satisfies the boundary invariant, and fix an axis $i$ with $u_i \ge 1$. If there exists $y \in \prod _{j \ne i} \{0,\dots ,u_j\}$ with $\|y\|_2^2 = N - u_i^2$, then there exists a tensor $B'$ on $\{0,\dots ,u_i - 1\} \times \prod _{j \ne i} \{0,\dots ,u_j\}$ satisfying the boundary invariant such that

$$
\operatorname{rank} _{\mathrm {CP},{\mathbb{F}} }(B) \ge 1 + \operatorname{rank} _{\mathrm {CP},{\mathbb{F}} }(B').
$$

Moreover, if $u_i = R$, then $B'(x) = B(x)$ for every $x$ in the domain of $B'$ having at least two nonzero coordinates.

**Proof.** At $(y, u_i)$ the squared norm is $N$, so $B(y, u_i) \ne 0$ and slice $u_i$ on axis $i$ is nonzero. In an optimal CP decomposition of $B$, select a rank-one summand whose axis-$i$ vector $v$ satisfies $v_{u_i} \ne 0$. Apply to every axis-$i$ vector $w$ the linear map ${\mathbb{F}} ^{u_i+1} \to {\mathbb{F}} ^{u_i}$ given by $(w_t)_{0 \le t \le u_i} \mapsto (w_t - (v_t/v_{u_i}) w_{u_i})_{0 \le t < u_i}$. This annihilates the chosen summand, producing $B'$ with $\operatorname{rank} _{\mathrm {CP},{\mathbb{F}} }(B') \le \operatorname{rank} _{\mathrm {CP},{\mathbb{F}} }(B) - 1$.

For any $x$ in the domain of $B'$ with $\|x\|_2^2 \ge N$, its coordinate $t = x_i$ satisfies $t < u_i$, so replacing $x_i$ by $u_i$ gives a tuple $x'$ with $\|x'\|_2^2 = \|x\|_2^2 - t^2 + u_i^2 > \|x\|_2^2 \ge N$, whence $B(x') = 0$ and $B'(x) = B(x)$. Thus $B'$ inherits the boundary invariant. When $u_i = R$, the only point with $x'_i = R$ and $\|x'\|_2^2 \le N$ is the tip $(0,\dots ,0,R,0,\dots ,0)$, so $B(x') = 0$ whenever $x$ has a nonzero coordinate on some axis $j \ne i$; in particular, every $x$ with at least two nonzero coordinates is untouched. □

**Lemma 5.2 (Block elimination).** Suppose $B$ on $\prod _{i=1}^k \{0,\dots ,u_i\}$ satisfies the boundary invariant. Split the axes into $V := \prod _{i=1}^{k-b} \{0,\dots ,u_i\}$ and $U := \prod _{i=k-b+1}^k \{0,\dots ,u_i\}$ ($1 \le b < k$). Let $P \subseteq U$ contain $\mathbf {0} = (0,\dots ,0)$ and have pairwise distinct squared norms $\{\|p\|_2^2 : p \in P\} \subseteq [0,N]$. If for every $p \in P$ there exists $y_p \in V$ with $\|y_p\|_2^2 = N - \|p\|_2^2$, then there exists a tensor $C$ on $V$ satisfying the boundary invariant such that

$$
\operatorname{rank} _{\mathrm {CP},{\mathbb{F}} }(B) \ge (|P| - 1) + \operatorname{rank} _{\mathrm {CP},{\mathbb{F}} }(C).
$$

**Proof.** Order $P = \{p_0, p_1, \dots , p_{m-1}\}$ with $0 = \|p_0\|_2^2 < \|p_1\|_2^2 < \dots < \|p_{m-1}\|_2^2 \le N$ ($m = |P|$). The $m \times m$ matrix $M_{i,j} := B(y_{p_i}, p_j)$ has nonzero diagonal ($\|y_{p_i}\|_2^2 + \|p_i\|_2^2 = N$) and zero upper triangle ($j > i \implies \|y_{p_i}\|_2^2 + \|p_j\|_2^2 > N$), so the $m$ slices $B(\cdot , p_j)$ are linearly independent over ${\mathbb{F}}$. Write an optimal CP decomposition as $B = \sum _{l=1}^r w_l \otimes z_l$, where $z_l$ is the Kronecker product of the last $b$ factor vectors, and let $\tilde {z}_l \in {\mathbb{F}} ^m$ be its restriction to $P$. Linear independence of the slices forces $\operatorname{span} \{\tilde {z}_1,\dots ,\tilde {z}_r\} = {\mathbb{F}} ^m$. Select $m-1$ indices whose projections to $\{p_1,\dots ,p_{m-1}\}$ form a basis of ${\mathbb{F}} ^{m-1}$, and solve the invertible linear system for scalars $c_1,\dots ,c_{m-1} \in {\mathbb{F}}$ such that $\tilde {z}_{l, p_0} + \sum _{j=1}^{m-1} c_j \tilde {z}_{l, p_j} = 0$ on all $m-1$ chosen summands. Applying this linear functional to the last $b$ axes kills those $m-1$ summands and leaves $C(y) = B(y,\mathbf {0}) + \sum _{j=1}^{m-1} c_j B(y, p_j)$ on $V$. Whenever $\|y\|_2^2 \ge N$, every $j \ge 1$ gives $\|y\|_2^2 + \|p_j\|_2^2 > N$, so $B(y, p_j) = 0$ and $C(y) = B(y,\mathbf {0})$. □

**Lemma 5.3 (Leftover absorption).** Let ${\mathbb{F}}$ be a field of characteristic $0$. For every integer $d \ge 2$ and every linear form $\ell \in {\mathbb{F}} [x_0,\dots ,x_R]_1$ linearly independent of $x_0$, the form $x_0^{d-1}\ell$ has an explicit length-$d$ weighted Waring decomposition

$$
x_0^{d-1}\ell = \sum _{j=1}^d c_j (x_0 + s_j \ell )^d
$$

with rational scalars $c_j, s_j \in {\mathbb{Q}}$ (hence with rational vectors whenever $\ell$ has rational coefficients).

**Proof.** Set $(r_1,\dots ,r_d) := (1, 2, \dots , d-1, -d(d-1)/2)$ and $s_j := 1/r_j \in {\mathbb{Q}} \setminus \{0\}$. Then $s_1,\dots ,s_d$ are pairwise distinct and satisfy $\sum _{j=1}^d 1/s_j = \sum _{j=1}^d r_j = 0$. The polynomial $q(s) := \prod _{j=1}^d (s - s_j) = s^d + \dots + (-1)^{d-1}(\prod _j s_j)(\sum _j 1/s_j) s + (-1)^d \prod _j s_j$ therefore has zero linear coefficient. Because the $d$ distinct nodes $s_1,\dots ,s_d$ define a $d$-dimensional space of evaluation functionals on ${\mathbb{F}} [s]_{\le d}$, a functional $\Lambda : {\mathbb{F}} [s]_{\le d} \to {\mathbb{F}}$ is a linear combination $\sum _{j=1}^d c_j p(s_j)$ iff $\Lambda (q) = 0$. Taking $\Lambda (s^k) := {\mathbf{1}}\{k=1\}/d$ ($0 \le k \le d$) gives $\Lambda (q) = 0$, so the unique rational solution of $\sum _{j=1}^d c_j s_j^k = {\mathbf{1}}\{k=1\}/d$ ($0 \le k \le d-1$) automatically satisfies $\sum _{j=1}^d c_j s_j^d = 0$, yielding $\sum _{j=1}^d c_j (x_0 + s_j \ell )^d = x_0^{d-1}\ell$. □

### 5.2 Exact CP and Waring rank at radius two

**Theorem 5.4 (Exact CP and Waring rank at $R = 2$).** Let $T_{d,2}$ be the centred closed radius-$2$ lattice ball indicator tensor ($N = 4$).

- **(a)** Over ${\mathbb{F}} \in \{{\mathbb{Q}} , {\mathbb{R}} , {\mathbb{C}} \}$, the exact CP rank and weighted Waring rank of $T_{d,2}$ coincide and equal

  $$
  \operatorname{rank} _{\mathrm {CP},{\mathbb{F}} }(T_{d,2}) = \operatorname{rank} _{\mathrm {W},{\mathbb{F}} }(T_{d,2}) = \begin {cases} 1 & d = 1, \\ 3 & d = 2, \\ 4 & d = 3, \\ 2d - 3 & d \ge 4. \end {cases}
  $$

  An optimal weighted Waring decomposition exists with rational vectors and rational weights.
- **(b)** Over every field ${\mathbb{F}}$: for $d \ge 4$, every boundary-nonzero filling $A$ satisfies $\operatorname{rank} _{\mathrm {CP},{\mathbb{F}} }(A) \ge 2d - 3$; for $d \in \{2,3\}$, every full-support filling $A$ satisfies $\operatorname{rank} _{\mathrm {CP},{\mathbb{F}} }(A) \ge d + 1$ (whereas boundary-only fillings can achieve CP rank $d$).

**Proof.** *Lower bound.* For $d = 1$, $T_{1,2}$ is a nonzero vector (rank $1$). Assume $d \ge 2$ and restrict $A$ to $\{0,1,2\}^d$ (coordinate restriction is a linear projection on each axis and therefore cannot increase CP rank for any filling).

- *Tips (cost* $d$). Apply Lemma 5.1 with $u_i = 2$ on all $d$ axes in turn (using $y = \mathbf {0}$ of squared norm $0 = 4 - 2^2$). This eliminates $d$ summands and leaves a tensor $B$ on $\{0,1\}^d$ satisfying the boundary invariant ($B(x) \ne 0$ for Hamming weight $|x| = 4$ and $B(x) = 0$ for $|x| \ge 5$) and, moreover, $B(x) = A(x)$ for every $x \in \{0,1\}^d$ with $|x| \ge 2$.
- *Case* $d \in \{2,3\}$ *(full-support filling).* Since $A$ has full support, $B(1,1) = A(1,1) \ne 0$ ($d=2$) or $B(1,1,0) = A(1,1,0) \ne 0$ ($d=3$), so $B \ne 0$ and $\operatorname{rank} _{\mathrm {CP},{\mathbb{F}} }(B) \ge 1$, giving $\operatorname{rank} _{\mathrm {CP},{\mathbb{F}} }(A) \ge d + 1$. (By contrast, the tip-only boundary-nonzero filling $\sum _{i=1}^d e_0^{\otimes (i-1)} \otimes b_2 \otimes e_0^{\otimes (d-i)}$ has CP rank $d$.)
- *Case* $d \ge 4$ *(boundary-nonzero filling).* While $k \ge 5$ axes remain on $\{0,1\}^k$, there exists a binary tuple $y \in \{0,1\}^{k-1}$ of Hamming weight $3$ (squared norm $3 = 4 - 1^2$), so Lemma 5.1 at $u_k = 1$ eliminates one summand and reduces to $k-1$ axes while preserving the boundary invariant. After $d - 4$ steps, four axes remain on $\{0,1\}^4$, where the all-ones entry $(1,1,1,1)$ has squared norm $4$ and is therefore nonzero, costing one final summand. Total: $d + (d - 4) + 1 = 2d - 3$.

*Upper bound over* ${\mathbb{Q}}$. Work with the ternary form $F_{d,2}(x,y,w)$ of (11). We construct a rational binary part $H(x,y)$ matching $F_{d,2}$ on every monomial $x^{d-k} y^k$ with $2 \le k \le d$, using $m$ terms where $m = 1$ for $d \in \{2,3,4\}$, $m = 2$ for $d = 5$, and $m = d - 3$ for $d \ge 6$:

- For $2 \le d \le 4$: take $H(x,y) = (x+y)^d$ ($1$ term).
- For $d = 5$: take $H(x,y) = (x+y)^5 - y^5$ ($2$ terms).
- For $d \ge 6$ ($m = d-3 \ge 3$): let $v := (1, 2, \dots , m-1, -m(m-1)/2) \in {\mathbb{Q}} ^m$, and reflect $e_1 = (1,0,\dots ,0)$ across $v^\perp$ to obtain

  $$
  u := e_1 - \frac {2\langle e_1, v\rangle }{|v|^2} v = \left (1 - \frac {2}{|v|^2},\; -\frac {4}{|v|^2},\; \dots ,\; -\frac {2(m-1)}{|v|^2},\; \frac {m(m-1)}{|v|^2}\right ) \in {\mathbb{Q}} ^m.
  $$

  Because $\langle v, (1,\dots ,1)\rangle = 0$, the orthogonal reflection preserves both coordinate sum and Euclidean norm, so $\sum _{i=1}^m u_i = 1$ and $\sum _{i=1}^m u_i^2 = 1$. The middle entries $u_2,\dots ,u_{m-1}$ are negative and pairwise distinct; $u_1$ and $u_m$ are positive and distinct because $|v|^2 = \frac {(m-1)m(2m-1)}{6} + \frac {m^2(m-1)^2}{4}$ satisfies $|v|^2 - 2 > m(m-1)$ for all $m \ge 3$ (at $m = 3$, $|v|^2 = 14$, giving $u = (6/7, -2/7, 3/7)$). Set $t_i := 1/u_i \in {\mathbb{Q}} \setminus \{0\}$, which are $m$ pairwise distinct nonzero rationals. Solve the invertible shifted Vandermonde system $\mu _k := \sum _{i=1}^m \lambda _i t_i^k = {\mathbf{1}}\{k \le 4\}$ for $2 \le k \le m+1$ (the matrix $[t_i^k]$ is a Vandermonde matrix times $\operatorname {diag}(t_i^2)$). Writing $e_l$ for the elementary symmetric polynomials of $t_1,\dots ,t_m$ and $\sigma _l = e_{m-l}/e_m$ for those of $u_1,\dots ,u_m$, the moments obey $\mu _{j+m} = \sum _{l=1}^m (-1)^{l+1} e_l \mu _{j+m-l}$ for $j \ge 0$. Since $\sigma _1 = \sum u_i = 1$ and $\sigma _2 = \frac {1}{2}((\sum u_i)^2 - \sum u_i^2) = 0$, we have $e_{m-1} = e_m$ and $e_{m-2} = 0$, whence

  $$
  \begin{align*}
  \mu _{m+2} &= (-1)^{m+1}(e_m - e_{m-1} + e_{m-2}) = 0, \\ \mu _{m+3} &= e_1 \mu _{m+2} + (-1)^{m+1}(e_m - e_{m-1}) = 0.
  \end{align*}
  $$

  Since $m + 3 = d$, setting $H(x,y) := \sum _{i=1}^m \lambda _i (x + t_i y)^d$ matches $F_{d,2}$ on all $2 \le k \le d$.

Setting $\mu _0 = \mu _1 := 1$ for $2 \le d \le 5$ (and $\mu _0 := \sum _i \lambda _i$, $\mu _1 := \sum _i \lambda _i t_i$ for $d \ge 6$), in every case $d \ge 2$ the remainder $F_{d,2} - H$ equals $x^{d-1}\ell$, where $\ell = (1-\mu _0)x + d(1-\mu _1)y + d w$ is a rational linear form linearly independent of $x$ (as its $w$-coefficient is $d \ne 0$). Lemma 5.3 decomposes $x^{d-1}\ell$ in $d$ rational terms, giving $m + d$ terms in total: $3$ ($d=2$), $4$ ($d=3$), and $2d-3$ ($d \ge 4$). □

**Remark 5.5 (Diagonal rescalings, complex symmetric-rank precedent, and Hamming-ball tensors).**

- **(a)** Any invertible diagonal rescaling on each axis preserves CP rank, and using the same rescaling on every axis preserves Waring rank. For example, over ${\mathbb{R}}$, the truncated Gaussian filling $\exp (-a\sum _{i=1}^d x_i^2)\,{\mathbf{1}}\{\sum _{i=1}^d x_i^2 \le R^2\}$ ($a \in {\mathbb{R}}$) has the exact same CP and Waring ranks as $T_{d,R}$ for every $d$ and $R$, by scaling coordinate $j$ by $\exp (-aj^2)$.
- **(b)** As noted in Subsection 1.3, the complex *symmetric* rank of $F_{d,2}$ overlaps with Ballico and Bernardi [4, Prop. 5, Case II1.2.3] ($d=5$, giving $7$) and Ballico [3]: Ballico’s Theorem 1 requires $d \ge 2s+2$ (i.e. $d \ge 12$ for border rank $s = 5$), whereas his Lemmas 1, 2, and 5 [3, Lemmas 1, 2, and 5] yield $\operatorname{rank} _{\mathrm {W},{\mathbb{C}} }(F_{d,2}) \ge 2d-3$ for all $d \ge 4$. Indeed, the connected local jet scheme $A$ of degree $5$ parametrised by $(1, t, t^4) \bmod t^5$ minimally spans $F_{d,2}$ and lies in no line; if a reduced set $B$ of at most $2d-4$ points minimally spans $F_{d,2}$, then [3, Lemma 2] gives $h^1(\mathcal {I}_{A \cup B}(d)) > 0$ with $\deg (A \cup B) \le 2d+1$, so [3, Lemma 1] yields a line $L$ with $\deg ((A \cup B) \cap L) \ge d+2$; the residual scheme $\operatorname {Res}_L(A \cup B)$ then has degree at most $d-1$, forcing $h^1(\mathcal {I}_{\operatorname {Res}_L(A \cup B)}(d-1)) = 0$, whence [3, Lemma 5] forces $A \subset L$, a contradiction. Theorem 5.4 extends this beyond complex symmetric rank to unrestricted CP rank, arbitrary fields, arbitrary boundary-nonzero fillings ($d \ge 4$), and explicit rational Waring decompositions. Note also that $T_{d,2}$ is *not* a persistent tensor in the sense of [16, Thm. 1] for $d \ge 4$ (persistence on $\{0,1,2\}^d$ would force rank $\ge 2d-1$).
- **(c)** Dropping the tips of $T_{d,2}$ leaves the Hamming-ball indicator ${\mathbf{1}}\{|x| \le 4\}$ on $\{0,1\}^d$. More generally, for any Hamming cutoff $m \ge 1$ and $d \ge 2m$, the Hamming-ball indicator ${\mathbf{1}}\{|x| \le m\}$ on $\{0,1\}^d$ (a sum of unnormalised Dicke states [11]) has border rank $m+1$ (from the $m:(d-m)$ flattening and interpolation in $(x+ty)^d$), while Sylvester’s binary theorem [13, 25] (cf. [5, 7]) and substitution on $d-m$ axes give $\operatorname{rank} _{\mathrm {CP},{\mathbb{C}} } = \operatorname{rank} _{\mathrm {W},{\mathbb{C}} } = d - m + 1$.

### 5.3 Joint $\Theta (R^2 d)$ scaling for general $R$

We now show that for general $R \ge 3$ and $d \ge 7$, the indicator tensor $T_{d,R}$ has exact CP rank and weighted Waring rank $\Theta (R^2 d)$ over every field of characteristic $0$, while the $\Omega (R^2 d)$ CP lower bound holds for every boundary-nonzero filling over every field ${\mathbb{F}}$.

**Lemma 5.6 (Non-maximal three- and four-square representations of $R^2$).** For every integer $R \ge 2$:

- **(a)** $R^2$ is a sum of four squares in $\{0,1,\dots ,R-1\}$.
- **(b)** $R^2$ is a sum of three squares in $\{0,1,\dots ,R-1\}$ if and only if $R$ is not a power of $2$.

**Proof.** (a) If $R = 2m$ is even, then $R^2 = m^2 + m^2 + m^2 + m^2$ with $m < R$. If $R \ge 3$ is odd, then $R^2 - (R-1)^2 = 2R - 1 \equiv 1 \pmod 4$, which is not of the form $4^a(8q+7)$; by Legendre’s three-square theorem [26, 15, 17], $2R - 1 = a^2 + b^2 + c^2$ with $0 \le a,b,c \le \sqrt {2R-1} < R$, giving $R^2 = (R-1)^2 + a^2 + b^2 + c^2$.

(b) ($\Rightarrow$) If $R = 2^k$ ($k \ge 1$) and $x^2 + y^2 + z^2 = 4^k$ with $0 \le x,y,z < 2^k$, reducing modulo $4$ forces $x,y,z$ all even; dividing by $2$ and descending by induction on $k$ yields $a^2 + b^2 + c^2 = 1$ with $0 \le a,b,c < 1$, impossible.

($\Leftarrow$) Suppose $R$ is not a power of $2$, and let $p \ge 3$ be an odd prime divisor of $R$, with $R = pm$. Scaling by $m$, it suffices to represent $p^2 = a^2 + b^2 + c^2$ with $0 \le a,b,c < p$.

- If $p \equiv 1, 3, 5 \pmod 8$, Legendre’s three-square theorem gives $p = u^2 + v^2 + w^2$ with $u,v,w \ge 0$; since $p$ is prime, at least two are positive, say $u,v \ge 1$. Then

  $$
  p^2 = |u^2 - v^2 - w^2|^2 + (2uv)^2 + (2uw)^2,
  $$

  where $0 < 2uv \le u^2 + v^2 \le p$ and $p$ is odd, so $0 < 2uv < p$. Because the three nonnegative squares sum to $p^2$ and one is strictly between $0$ and $p^2$, all three roots are strictly less than $p$.
- If $p \equiv 7 \pmod 8$, then $2p \equiv 6 \pmod 8$, so Legendre’s three-square theorem gives $2p = u^2 + v^2 + w^2$. Modulo $4$, $2p \equiv 2$, so one coordinate is even (say $u$) and two ($v, w$) are odd, hence $v, w \ge 1$. Moreover $u \ne 0$ (otherwise $p = (\frac {v+w}{2})^2 + (\frac {v-w}{2})^2 \equiv 1 \pmod 4$, contradicting $p \equiv 7 \pmod 8$), so $u \ge 2$. Since $u^2 - v^2 - w^2$ is even,

  $$
  p^2 = \left (\frac {|u^2 - v^2 - w^2|}{2}\right )^{\!2} + (uv)^2 + (uw)^2,
  $$

  with $uv \ge 2$ and $uw \ge 2$; because at least two summands are positive, all three roots are strictly less than $p$. □

Put $u_1 := R - 1$, $u_2 := \lfloor R/\sqrt {2} \rfloor$, $u_3 := \lfloor R/\sqrt {3} \rfloor$, $u_4 := \lfloor R/2 \rfloor$, and $\delta (R) := {\mathbf{1}}\{R = 2^k \text { for some } k \ge 0\}$. Whenever $x_1 \ge x_2 \ge \dots \ge x_k \ge 0$ satisfy $\sum _{i=1}^k x_i^2 \le R^2$ and $x_1 \le R - 1$, automatically $i x_i^2 \le \sum _{j=1}^i x_j^2 \le R^2$, so $x_i \le u_i$ for each $1 \le i \le \min (k, 4)$. Define the $3$-axis block gain

$$
K_3(R) := R^2 - g(R^2) - \delta (R) + 2R + 1 - \lfloor R/\sqrt {2} \rfloor - \lfloor R/\sqrt {3} \rfloor . \tag{12}
$$

**Theorem 5.7 (Quadratic-in-$R$ block-substitution CP lower bound).** Fix integers $R \ge 2$, $d \ge 4$, and an arbitrary field ${\mathbb{F}}$, with $N = R^2$. Let $A$ be any boundary-nonzero filling of the centred closed ball of radius $R$ on $\{-R,\dots ,R\}^d$. Write $d = 3q + k$ with $k \in \{4,5,6\}$ ($q = \lfloor (d-4)/3 \rfloor \ge 0$). Then

$$
\operatorname{rank} _{\mathrm {CP},{\mathbb{F}} }(A) \ge q \cdot K_3(R) + E_k(R),
$$

where the endgame $E_k(R)$ on the remaining $k$ axes (including their $k$ tip eliminations) is

$$
\begin{align*}
E_4(R) &= 4 + \bigl |\{a \in A_2 \cap [1, N-1] : N - a \in A_2\}\bigr |, \\ E_5(R) &= 5 + (R - 1 - u_3) + \bigl |\{a \in A_2 \cap [0, N-1] : N - a \in L_3 \cap [0, N - \delta (R)]\}\bigr |, \\ E_6(R) &= 6 + 2(2R - 2 - u_2 - u_3) + \bigl (N + 1 - 2g(N) - 2\delta (R)\bigr ).
\end{align*}
$$

Moreover, for every $d \ge 8$,

$$
\operatorname{rank} _{\mathrm {CP},{\mathbb{F}} }(A) \ge (d - 8) + E_8(R) \ge E_8(R) \ge R^2 + 9,
$$

where $E_8(R) := R^2 + 6R + 3 - 2u_2 - 2u_3 - 2u_4 = R^2 + 9 + 2(3R - 3 - u_2 - u_3 - u_4) \ge R^2 + 9$; when $d \equiv 2 \pmod 3$, stopping Stage 2 one block earlier at $k = 8$ ($q' = (d-8)/3$) strengthens this to $\operatorname{rank} _{\mathrm {CP},{\mathbb{F}} }(A) \ge \frac {d-8}{3}\, K_3(R) + E_8(R)$.

**Proof.** Restrict $A$ to $\{0,\dots ,R\}^d$.

*Stage 1 (tips, cost* $d$). Apply Lemma 5.1 with $u_i = R$ on all $d$ axes (using $y = \mathbf {0}$ of squared norm $0 = N - R^2$). The remaining tensor on $\{0,\dots ,R-1\}^d$ satisfies the boundary invariant.

*Stage 2 (*$q$ *three-axis blocks, cost* $q(K_3(R) - 3)$). While $m \ge 7$ axes remain (so the first $m-3 \ge 4$ axes all keep domain $\{0,\dots ,R-1\}$):

- **1.** On axis $m-1$, apply Lemma 5.1 repeatedly for $j = R-1, R-2, \dots , u_2 + 1$ (cost $R - 1 - u_2$). On axis $m$, apply Lemma 5.1 repeatedly for $j = R-1, R-2, \dots , u_3 + 1$ (cost $R - 1 - u_3$). At every step $1 \le N - j^2 \le N - 1$, which is representable on the first $m-3 \ge 4$ axes by Lagrange’s four-square theorem (every coordinate of a representation of $n \le N-1$ is $< R$), so Lemma 5.1 applies.
- **2.** The last three axes now have domain $U = \{0,\dots ,u_1\} \times \{0,\dots ,u_2\} \times \{0,\dots ,u_3\}$. By Legendre’s three-square theorem, Lemma 5.6(b), and the coordinate-ordering bound $x_i \le u_i$, the set of squared norms attained on $U$ up to $N$ is precisely $S_3^* := L_3 \cap [0, N - \delta (R)]$, of size $m_3^*(R) := N + 1 - g(N) - \delta (R)$. Choose one representative $p \in U$ per level in $S_3^*$ (with $\mathbf {0}$ for level $0$). For every $s \in S_3^*$, $N - s$ is representable on $\{0,\dots ,R-1\}^4$ (by Lagrange for $s > 0$ and Lemma 5.6(a) for $s = 0$). Lemma 5.2 eliminates the $3$-axis block at cost $m_3^*(R) - 1 = N - g(N) - \delta (R)$.

Combining Stage 1 ($3$ per $3$-axis block) with these two substeps yields $3 + (R-1-u_2) + (R-1-u_3) + (N - g(N) - \delta (R)) = K_3(R)$ per block.

*Stage 3 (endgames on* $k \in \{4,5,6,8\}$).

- $k = 4$: group $2:2$ on $\{0,\dots ,R-1\}^2 : \{0,\dots ,R-1\}^2$. Ordering the matched levels $a \in A_2 \cap [1,N-1]$ with $N - a \in A_2$ produces a triangular submatrix with nonzero boundary anti-diagonal ($a + (N-a) = N$) and zero exterior below it.
- $k = 5$: shrink axis $5$ to $\{0,\dots ,u_3\}$ via Lemma 5.1 (cost $R-1-u_3$; for $j > u_3$, $N-j^2 \in [1,N-1]$ is representable on the first four axes $\{0,\dots ,R-1\}^4$). Then group $2:3$ on $\{0,\dots ,R-1\}^2 : \{0,\dots ,R-1\}^2 \times \{0,\dots ,u_3\}$; the left side attains every level in $A_2 \cap [0,N-1]$ (and may also attain $N$, e.g. $3^2 + 4^2 = 25$ at $R = 5$, deliberately omitted from the count) and the right side attains $S_3^* = L_3 \cap [0,N-\delta (R)]$, giving the stated triangular minor count.
- $k = 6$: shrink axes $2, 3, 5, 6$ in turn to $u_2, u_3, u_2, u_3$ (cost $2(2R-2-u_2-u_3)$). When shrinking any of these four axes, the other five axes contain $\{0,\dots ,u_1\} \times \{0,\dots ,u_2\} \times \{0,\dots ,u_3\} \times \{0,\dots ,u_2\}$; since $u_2 \ge u_4$, this $4$-axis subbox represents every $N - j^2 \in [1,N-1]$ by Lagrange’s theorem and coordinate ordering. Grouping $3:3$, both sides attain $S_3^*$. By Lemma 2.6, the number of $a \in L_3$ with $N-a \in L_3$ is $N+1-2g(N)$; when $\delta (R) = 1$, removing $N$ from $S_3^*$ excludes the two matched elements $a \in \{0, N\}$ (distinct since $N \ge 4$), leaving $N+1-2g(N)-2\delta (R)$ matched boundary pairs.
- $k = 8$: shrink axes $2,3,4$ and $6,7,8$ to $u_2, u_3, u_4$ (cost $2(3R-3-u_2-u_3-u_4)$; at every step the opposite $4$-axis block contains $\{0,\dots ,u_1\}\times \dots \times \{0,\dots ,u_4\}$, representing every $n \in [0,N]$ by Lagrange and Lemma 5.6(a)). The resulting $4:4$ flattening attains all $N+1$ levels $0,\dots ,N$, giving $8 + 2(3R-3-u_2-u_3-u_4) + (N+1) = E_8(R)$.

Finally, for arbitrary $d \ge 8$, applying Lemma 5.1 at $u_i = R$ on the last $d - 8$ axes (cost $d - 8$) and then restricting those $d - 8$ coordinates to $0$ preserves the boundary invariant on $\{0,\dots ,R\}^8$, where the $k = 8$ case yields $\operatorname{rank} _{\mathrm {CP},{\mathbb{F}} }(A) \ge (d - 8) + E_8(R) \ge E_8(R) \ge R^2 + 9$. □

By Proposition 2.2(c), $g(R^2) = \frac {1}{6}R^2 + O(\log R)$, so the $d$-slope of Theorem 5.7 is

$$
\frac {K_3(R)}{3} = \frac {5}{18} R^2 + \frac {2 - 1/\sqrt {2} - 1/\sqrt {3}}{3}\, R + O(\log R) \approx 0.2778\, R^2 + 0.2385\, R + O(\log R). \tag{13}
$$

At $R = 2$, $K_3(2) = 6$, recovering the sharp slope $2$ of Theorem 5.4. For $R \ge 6$, shrinking $u_2, u_3$ slightly further on a $3$-axis block can occasionally gain $1$ or $2$ extra eliminations at the cost of fewer levels (for instance, box $[5,4,2]$ yields $38$ instead of $37$ at $R = 6$, and $[9,6,4]$ yields $96$ instead of $94$ at $R = 10$, giving at least $3{,}091$ versus $3{,}027$ at $R=10, d=100$ with $q = 32$ and endgame $E_4(10) = 19$), without altering the leading $\frac {5}{18}R^2$ term.

For the matching upper bound on the indicator tensor $T_{d,R}$ in characteristic $0$, work in the polynomial model (4): $F_{d,R}(x_0,\dots ,x_R) = F_{d,R}^\circ (x_0,\dots ,x_{R-1}) + d x_0^{d-1} x_R$. Define the set of attainable weights of degree-$d$ monomials in $(x_0,\dots ,x_{R-1})$,

$$
W_{d,R-1} := \left \{\sum _{j=1}^{R-1} j^2 a_j : a_1,\dots ,a_{R-1} \in {\mathbb{Z}} _{\ge 0},\; \sum _{j=1}^{R-1} a_j \le d\right \} \subseteq [0, d(R-1)^2].
$$

For $R \ge 3$, let $\mathcal {S}_{R-1} := \langle (R-1)^2 - j^2 : 0 \le j \le R-2 \rangle \subseteq {\mathbb{Z}} _{\ge 0}$ be the numerical semigroup of complements from $(R-1)^2$. Since $(R-1)^2$ ($j=0$) and $(R-1)^2 - 1$ ($j=1$) are consecutive integers, $\gcd (\mathcal {S}_{R-1}) = 1$, so the *Frobenius number* $F_{R-1} := \max ({\mathbb{Z}} _{\ge 0} \setminus \mathcal {S}_{R-1})$ and gap count $\gamma _{R-1} := |{\mathbb{Z}} _{\ge 0} \setminus \mathcal {S}_{R-1}|$ are finite (for $R = 2$, $\mathcal {S}_1 = {\mathbb{Z}} _{\ge 0}$ has $\gamma _1 := 0$ and no gaps). Every $k \in {\mathbb{Z}} _{\ge 0} \setminus \mathcal {S}_{R-1}$ satisfies $d(R-1)^2 - k \notin W_{d,R-1}$, since $d(R-1)^2 - \sum _{j=1}^{R-1} j^2 a_j = \sum _{j=0}^{R-2} ((R-1)^2 - j^2) a_j \in \mathcal {S}_{R-1}$ (where $a_0 := d - \sum _{j=1}^{R-1} a_j \ge 0$).

**Theorem 5.8 (Constructive square-weight curve-quadrature Waring upper bounds).** Let $T_{d,R}$ be the centred closed lattice ball indicator tensor.

- **(a)** Rational, real, and complex bound (all $d \ge 2$, $R \ge 2$):

  $$
  \operatorname{rank} _{\mathrm {W},{\mathbb{C}} }(T_{d,R}) \le \operatorname{rank} _{\mathrm {W},{\mathbb{R}} }(T_{d,R}) \le \operatorname{rank} _{\mathrm {W},{\mathbb{Q}} }(T_{d,R}) \le d + |W_{d,R-1}| - 2 \le \bigl ((R-1)^2 + 1\bigr ) d - 1.
  $$

  Moreover, for every $R \ge 3$ and every $d \ge 2$ satisfying $d(R-1)^2 \ge F_{R-1}$, we have $|W_{d,R-1}| \le d(R-1)^2 + 1 - \gamma _{R-1}$ and hence

  $$
  \operatorname{rank} _{\mathrm {W},{\mathbb{Q}} }(T_{d,R}) \le \bigl ((R-1)^2 + 1\bigr ) d - 1 - \gamma _{R-1}.
  $$
- **(b)** Sharper complex bound via Frobenius gaps (all $R \ge 3$): whenever $M := d(R-1)^2 - R^2 - F_{R-1}$ satisfies $M \ge \max (R^2 + 1, F_{R-1} + 2)$,

  $$
  \operatorname{rank} _{\mathrm {W},{\mathbb{C}} }(T_{d,R}) \le \bigl ((R-1)^2 + 1\bigr ) d - R^2 - F_{R-1}.
  $$

**Proof.** (a) Put $W^* := W_{d,R-1} \setminus \{0,1\}$, of size $M := |W_{d,R-1}| - 2 \ge 1$ (since $0, 1, 2 \in W_{d,R-1}$ for $d, R \ge 2$). Choose $M$ positive rationals $0 < t_1 < \dots < t_M$ (e.g. $t_i = i$). By Descartes’ rule of signs, no nonzero polynomial $\sum _{w \in W^*} c_w t^w$ has $M$ positive real roots, so the $M \times M$ generalized Vandermonde matrix $[t_i^w]_{w \in W^*,\, 1 \le i \le M}$ is invertible over ${\mathbb{Q}}$. Solve for $\lambda _1,\dots ,\lambda _M \in {\mathbb{Q}}$ satisfying $\sum _{i=1}^M \lambda _i t_i^w = {\mathbf{1}}\{w \le R^2\}$ ($w \in W^*$). Then $H(x_0,\dots ,x_{R-1}) := \sum _{i=1}^M \lambda _i (x_0 + \sum _{j=1}^{R-1} t_i^{j^2} x_j)^d$ matches $F_{d,R}^\circ$ on every monomial of weight $w \in W^*$. Because the only monomials of weight $0$ or $1$ are $x_0^d$ and $x_0^{d-1}x_1$, the remainder $F_{d,R} - H$ equals $x_0^{d-1}\ell$ with $\ell = (1-\mu _0)x_0 + d(1-\mu _1)x_1 + d x_R$ ($\mu _k := \sum _i \lambda _i t_i^k \in {\mathbb{Q}}$), linearly independent of $x_0$. Lemma 5.3 decomposes $x_0^{d-1}\ell$ in $d$ rational terms, giving $M + d = d + |W_{d,R-1}| - 2$ terms. Always $|W_{d,R-1}| \le d(R-1)^2 + 1$; when $R \ge 3$ and $d(R-1)^2 \ge F_{R-1}$, all $\gamma _{R-1}$ semigroup gaps $k \in {\mathbb{Z}} _{\ge 0} \setminus \mathcal {S}_{R-1}$ yield distinct absent weights $d(R-1)^2 - k \in [0, d(R-1)^2] \setminus W_{d,R-1}$, reducing the bound by $\gamma _{R-1}$.

(b) Let $p(t) := 1 - t + t^M \in {\mathbb{Q}} [t]$. For every $M \ge 2$, $p$ has $M$ distinct nonzero complex roots $t_1,\dots ,t_M$: clearly $p(0) = 1 \ne 0$, and if $p(\alpha ) = p'(\alpha ) = 0$ then $p'(\alpha ) = -1 + M\alpha ^{M-1} = 0$ gives $\alpha ^{M-1} = 1/M$ and $0 = 1 - \alpha + \alpha /M$, so $\alpha = M/(M-1)$ and $(M/(M-1))^{M-1} = 1/M$, impossible since the left side exceeds $1$ while the right side is less than $1$.

Solve the invertible $M \times M$ Vandermonde system for $\lambda _1,\dots ,\lambda _M \in {\mathbb{C}}$ such that $\mu _k := \sum _{i=1}^M \lambda _i t_i^k = {\mathbf{1}}\{k \le R^2\}$ for $0 \le k \le M-1$ (valid since $M \ge R^2 + 1$). Because $t_i^M = t_i - 1$ for every $i$, the moments obey $\mu _{M+j} = \mu _{j+1} - \mu _j$ for all $j \ge 0$:

- For $0 \le j \le R^2 - 1$: $j+1 \le R^2 \le M-1$, so $\mu _{M+j} = 1 - 1 = 0$. Combining with $\mu _{R^2+1} = \dots = \mu _{M-1} = 0$ gives $\mu _k = 0$ for every $k \in [R^2+1,\, M + R^2 - 1]$ (including $k = M = R^2+1$ when $M = R^2+1$).
- For $j = R^2$: $\mu _{M+R^2} = \mu _{R^2+1} - \mu _{R^2} = 0 - 1 = -1$. The index $M + R^2 = d(R-1)^2 - F_{R-1}$ does *not* lie in $W_{d,R-1}$ because $F_{R-1} \notin \mathcal {S}_{R-1}$.
- For $R^2 + 1 \le j \le R^2 + F_{R-1}$: since $M \ge F_{R-1} + 2$, we have $j + 1 \le R^2 + F_{R-1} + 1 \le M + R^2 - 1$, so both $j$ and $j+1$ lie in $[R^2+1, M+R^2-1]$, giving $\mu _j = \mu _{j+1} = 0$ and $\mu _{M+j} = 0$.

Thus $\mu _w = {\mathbf{1}}\{w \le R^2\}$ for *every* $w \in W_{d,R-1} \subseteq [0, M + R^2 + F_{R-1}]$, so $\sum _{i=1}^M \lambda _i (x_0 + \sum _{j=1}^{R-1} t_i^{j^2} x_j)^d = F_{d,R}^\circ$ identically. Adding $d$ rational terms from Lemma 5.3 for $d x_0^{d-1} x_R$ yields $M + d = ((R-1)^2 + 1)d - R^2 - F_{R-1}$ complex terms. □

**Corollary 5.9 (Joint $\Theta (R^2 d)$ scaling).** Over every field ${\mathbb{F}}$ of characteristic $0$, both $\operatorname{rank} _{\mathrm {CP},{\mathbb{F}} }(T_{d,R})$ and $\operatorname{rank} _{\mathrm {W},{\mathbb{F}} }(T_{d,R})$ grow as $\Theta (R^2 d)$ jointly across all $R \ge 3$ and $d \ge 7$, while the lower bound $\operatorname{rank} _{\mathrm {CP},{\mathbb{F}} }(A) = \Omega (R^2 d)$ holds for every boundary-nonzero filling $A$ over every field ${\mathbb{F}}$. As $R \to \infty$, the ratio of proved upper- and lower-bound $d$-slopes $((R-1)^2+1)/(K_3(R)/3)$ approaches $18/5 = 3.6$.

**Proof.** For $d \ge 7$, $q = \lfloor (d-4)/3 \rfloor \ge d/9$, and by (12) and (13), $K_3(R) \gg R^2$ uniformly for all $R \ge 3$ (starting at $K_3(3) = 12$); hence Theorem 5.7 gives $\operatorname{rank} _{\mathrm {CP},{\mathbb{F}} }(A) \ge q K_3(R) = \Omega (R^2 d)$ uniformly across $R \ge 3$ and $d \ge 7$ over every field ${\mathbb{F}}$. Conversely, in characteristic $0$, the rational weighted Waring decomposition of Theorem 5.8(a) extends to ${\mathbb{F}}$ and gives $\operatorname{rank} _{\mathrm {CP},{\mathbb{F}} }(T_{d,R}) \le \operatorname{rank} _{\mathrm {W},{\mathbb{F}} }(T_{d,R}) \le ((R-1)^2+1)d - 1 = O(R^2 d)$. □

Table 6 compares the $d$-slopes of Theorems 5.7 and 5.8 for $R = 2,\dots ,12$. Exploiting the shared square-weight curve dramatically beats monomial-by-monomial decomposition: by the Carlini–Catalisano–Geramita formula for monomial Waring rank [9] (cf. [10] over ${\mathbb{R}}$), already at $R = 10$ and $d \ge 32$, the single boundary monomial $x_0^{d-29} x_1^{16} x_2^8 x_3^4 x_4$ (weight $100$) has complex Waring rank $17\cdot 9\cdot 5\cdot (d-28) = 765(d-28)$, exceeding Theorem 5.8(a)’s bound of $82d - 1$ rational terms for the entire tensor $T_{d,10}$.

**Table 6:** Exact-rank $d$-slope comparison from Theorems 5.7 and 5.8 for $R = 2,\dots ,12$. Starred entries record the refined $3$-axis block boxes $[5,4,2]$ ($R=6$) and $[9,6,4]$ ($R=10$).

| $R$ | $R^2$ | $g(R^2)$ | $\delta (R)$ | $K_3(R)$ | LB $K_3(R)/3$ | UB $(R-1)^2+1$ | UB/LB | $\gamma _{R-1}$ | $F_{R-1}$ |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| $2$ | $4$ | $0$ | $1$ | $6$ | $2.000$ | $2$ | $1.000$ | $0$ | — |
| $3$ | $9$ | $1$ | $0$ | $12$ | $4.000$ | $5$ | $1.250$ | $3$ | $5$ |
| $4$ | $16$ | $2$ | $1$ | $18$ | $6.000$ | $10$ | $1.667$ | $8$ | $12$ |
| $5$ | $25$ | $3$ | $0$ | $28$ | $9.333$ | $17$ | $1.821$ | $15$ | $25$ |
| $6$ | $36$ | $5$ | $0$ | $37$ ($38^*$) | $12.333$ ($12.667^*$) | $26$ | $2.108$ | $27$ | $47$ |
| $7$ | $49$ | $7$ | $0$ | $49$ | $16.333$ | $37$ | $2.265$ | $34$ | $61$ |
| $8$ | $64$ | $10$ | $1$ | $61$ | $20.333$ | $50$ | $2.459$ | $45$ | $68$ |
| $9$ | $81$ | $12$ | $0$ | $77$ | $25.667$ | $65$ | $2.532$ | $59$ | $89$ |
| $10$ | $100$ | $15$ | $0$ | $94$ ($96^*$) | $31.333$ ($32.000^*$) | $82$ | $2.617$ | $72$ | $108$ |
| $11$ | $121$ | $19$ | $0$ | $112$ | $37.333$ | $101$ | $2.705$ | $86$ | $143$ |
| $12$ | $144$ | $23$ | $0$ | $132$ | $44.000$ | $122$ | $2.773$ | $106$ | $172$ |

**Remark 5.10 (Real-node obstruction for the Theorem 5.8(b) quadrature ansatz).** In Theorem 5.8(b), $1 - t + t^M$ has at most three real roots (its derivative $-1 + M t^{M-1}$ has at most two), so for $M \ge 4$ not all of its nodes are real (indeed, $1 - t + t^M$ has no real roots for even $M \ge 4$ and exactly one negative real root for odd $M \ge 5$). More generally, even on the binary slice $\sum _{k=2}^K \binom {d}{k} x_0^{d-k} x_1^k$ ($K \ge 5$, $d \ge 2K$), set $m := d - K + 1$; forcing an $m$-node reciprocal-node quadrature recurrence to attain the prescribed moments $\mu _2 = \dots = \mu _K = 1$ and $\mu _{K+1} = \dots = \mu _d = 0$ (annihilating $\mu _{m+2},\dots ,\mu _d$) requires the reciprocal nodes $u_i = 1/t_i$ to satisfy $\sigma _1 = 1$ and $\sigma _2 = \dots = \sigma _{K-2} = 0$ (as in Theorem 5.4 for $K = 4$). For $K \ge 5$, $\sigma _1 = 1$ and $\sigma _2 = \sigma _3 = 0$ imply $\sum u_i^2 = \sigma _1^2 - 2\sigma _2 = 1$ and $\sum u_i^3 = \sigma _1 \sum u_i^2 - \sigma _2 \sigma _1 + 3\sigma _3 = 1$; any real solution therefore has $|u_i| \le 1$ and $\sum u_i^2(1-u_i) = 0$, forcing $u_i \in \{0,1\}$, which is impossible for $m \ge 2$ distinct nonzero real nodes. This explains why Theorem 5.8(a) pays a constant-term overhead relative to Theorem 5.8(b) (such as $5d-4$ versus $5d-14$ at $R=3$), but it obstructs only this reciprocal-node curve-quadrature ansatz and does *not* prove a lower bound on the intrinsic real Waring rank $\operatorname{rank} _{\mathrm {W},{\mathbb{R}} }(T_{d,R})$ (cf. Open Problem 6.3).

### 5.4 Detailed results for radius three

At $R = 3$ ($N = 9$), the polynomial (4) is $F_{d,3}(x_0,x_1,x_2,x_3) = F_{d,3}^\circ (x_0,x_1,x_2) + d x_0^{d-1} x_3$, where

$$
\begin{align*}
F_{d,3}^\circ (x_0,x_1,x_2) &= \sum _{k=0}^{\min (9,d)} \binom {d}{k} x_0^{d-k} x_1^k + d x_2 \sum _{k=0}^{\min (5,d-1)} \binom {d-1}{k} x_0^{d-1-k} x_1^k \\ &\quad + \binom {d}{2} x_2^2 \bigl (x_0^{d-2} + (d-2) x_0^{d-3} x_1\bigr )
\end{align*}
$$

(the final term is present for $d \ge 2$, and its $x_1$ piece for $d \ge 3$).

**Theorem 5.11 (Exact ranks and tight bounds at $R = 3$).** Let $T_{d,3}$ be the centred closed radius-$3$ lattice ball indicator tensor, and let $A$ be any boundary-nonzero filling over any field ${\mathbb{F}}$. Then the border ranks, arbitrary-field CP lower bounds, and characteristic-$0$ Waring upper bounds in Table 7 hold. In particular:

- **(a)** For $d = 1, 2, 3$, over ${\mathbb{F}} \in \{{\mathbb{Q}} ,{\mathbb{R}} ,{\mathbb{C}} \}$, $\operatorname{rank} _{\mathrm {CP},{\mathbb{F}} }(T_{d,3}) = \operatorname{rank} _{\mathrm {W},{\mathbb{F}} }(T_{d,3}) = 1, 3, 5$ respectively (with exact border rank ${\underline{\mathrm{R}}} (T_{3,3}) = 4 < 5$; at $d = 2$ the boundary-nonzero minimum is $2$, while full-support fillings have rank $\ge 3$).
- **(b)** At $d = 6$, the arbitrary-field boundary-nonzero CP lower bound meets the complex Waring upper bound at $16$, proving an exact factor-of-two separation from border rank:

  $$
  \operatorname{rank} _{\mathrm {CP},{\mathbb{C}} }(T_{6,3}) = \operatorname{rank} _{\mathrm {W},{\mathbb{C}} }(T_{6,3}) = 16 \;=\; 2 \cdot {\underline{\mathrm{R}}} _{\mathbb{C}} (T_{6,3}) = 2 \cdot {\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{R}} }(T_{6,3}).
  $$
- **(c)** At $d = 7$, $20 \le \operatorname{rank} _{\mathrm {CP},{\mathbb{C}} }(T_{7,3}) \le \operatorname{rank} _{\mathrm {W},{\mathbb{C}} }(T_{7,3}) \le 21$, and for all $d \ge 7$,

  $$
  4d - 9 \le \operatorname{rank} _{\mathrm {CP},{\mathbb{C}} }(T_{d,3}) \le \operatorname{rank} _{\mathrm {W},{\mathbb{C}} }(T_{d,3}) \le 5d - 14
  $$

  (with lower bound $4d - 8$ whenever $d \equiv 0, 1 \pmod 3$, and rational Waring upper bound $5d - 4$ for all $d \ge 3$).

**Table 7:** Border rank and exact CP/Waring rank bounds at radius $R = 3$ ($N = 9$). Single border-rank values denote equality of all four border ranks via (1); $[6,8]$ brackets ${\underline{\mathrm{R}}} _{\mathbb{C}}$ through ${\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{R}} }$. The CP lower bound holds for every boundary-nonzero filling $A$ over every field ${\mathbb{F}}$ (with full-support refinement noted at $d = 2$).

| $d$ | Border rank | CP LB (any $A,{\mathbb{F}}$) | Waring UB (${\mathbb{C}}$) | Waring UB (${\mathbb{Q}}$) | Status |
| --- | --- | --- | --- | --- | --- |
| $1$ | $1$ | $1$ | $1$ | $1$ | Exact $1$ (${\mathbb{Q}} ,{\mathbb{R}} ,{\mathbb{C}}$) |
| $2$ | $3$ | $2$ ($3$ full supp.) | $3$ | $3$ | Exact $3$ for $T_{2,3}$ (${\mathbb{Q}} ,{\mathbb{R}} ,{\mathbb{C}}$) |
| $3$ | $4$ | $5$ | $5$ | $5$ | Exact $5$ (${\mathbb{Q}} ,{\mathbb{R}} ,{\mathbb{C}}$); strict gap |
| $4$ | $[6, 8]$ | $8$ | $10$ | $11$ | $\operatorname{rank} _{\mathrm {CP},{\mathbb{C}} },\operatorname{rank} _{\mathrm {W},{\mathbb{C}} } \in [8,10]$ |
| $5$ | $8$ | $11$ | $14$ | $21$ | Strict gap ($11 > 8$) |
| $6$ | $8$ | $16$ | $16$ | $26$ | Exact $16$ (${\mathbb{C}}$); $2\times$ gap |
| $7$ | $10$ | $20$ | $21$ | $31$ | Width-$1$ window $\{20,21\}$ |
| $8$ | $10$ | $23$ | $26$ | $36$ | $4d-9$ vs. $5d-14$ |
| $9$ | $10$ | $28$ | $31$ | $41$ | $4d-8$ vs. $5d-14$ |
| $d \ge 6$ | $10$ ($d \ge 7$) | $4d-8$ ($d\not \equiv 2\!\!\pmod 3$), $4d-9$ | $5d-14$ | $5d-4$ | Bounding slopes $4$ and $5$ |

**Proof.** Border ranks in Table 7 are established in Theorems 3.4, 4.8(c)(i), Corollary 2.5, Remark 4.7, and Table 4. We establish the exact-rank bounds by dimension:

- $d = 1, 2$: $T_{1,3}$ is a nonzero vector (rank $1$). At $d = 2$, the only lattice points of squared norm $9$ are the four tips $(\pm 3, 0)$ and $(0, \pm 3)$. For any boundary-nonzero filling $A$, the $2 \times 2$ submatrix on $\{0,3\}^2$ has nonzero anti-diagonal and $A(3,3) = 0$, giving $\operatorname{rank} _{\mathrm {CP},{\mathbb{F}} }(A) \ge 2$; this is tight via $A = e_0 \otimes b_3 + b_3 \otimes e_0$. For any full-support filling, Stage 1 eliminates index $3$ on both axes (cost $2$) while leaving $(1,1)$ untouched and nonzero, forcing rank $\ge 3$. For $T_{2,3}$, the indicator matrix rank is $3$ over every field [36], and $F_{2,3} = (x_0+x_1+x_2)^2 + \frac {1}{2}(x_0+x_3)^2 - \frac {1}{2}(x_0-x_3)^2$ gives $\operatorname{rank} _{\mathrm {W},{\mathbb{Q}} }(T_{2,3}) = 3$.
- $d = 3$: Stage 1 eliminates index $3$ on all three axes of any boundary-nonzero filling $A$ (cost $3$), leaving $B$ on $\{0,1,2\}^3$ with boundary entries $B(1,2,2), B(2,2,1) \ne 0$ and exterior $B(2,2,2) = 0$. The $2 \times 2$ submatrix of $B_{1:2}$ on rows $\{1,2\}$ and columns $\{(2,2),(2,1)\}$ is $\begin {pmatrix} B(1,2,2) & * \\ 0 & B(2,2,1) \end {pmatrix}$ of rank $2$, giving $\operatorname{rank} _{\mathrm {CP},{\mathbb{F}} }(A) \ge 5$. Conversely, $F_{3,3} = (x_0+x_1+x_2)^3 - x_2^3 + 3x_0^2 x_3$ decomposes in $2 + 3 = 5$ rational terms by Lemma 5.3.
- $d = 4$: Theorem 5.7 gives $E_4(3) = 4 + |\{1,4,5,8\}| = 8$. Putting $u := x_0 + x_1$, we have $F_{4,3} = (u^4 + 4u^3 x_2 + 6u^2 x_2^2) - 6 x_1^2 x_2^2 + 4 x_0^3 x_3$. Over ${\mathbb{C}}$, the three distinct roots of $1 - t + t^3 = 0$ satisfy $\mu _0 = \mu _1 = \mu _2 = 1 \implies \mu _3 = \mu _4 = 0$, decomposing $u^4 + 4u^3 x_2 + 6u^2 x_2^2$ in $3$ terms; with $\omega = e^{2\pi i/3}$, $-6x_1^2 x_2^2 = -\frac {1}{3}\sum _{j=0}^2 \omega ^j(x_1 + \omega ^j x_2)^4$ uses $3$ terms; and Lemma 5.3 decomposes $4x_0^3 x_3$ in $4$ rational terms, totaling $10$. Over ${\mathbb{Q}}$, the nodes $(t_1,t_2,t_3) = (0, 3, 3/2)$ satisfy $e_1 - e_2 + e_3 = 9/2 - 9/2 + 0 = 0$, so solving $\mu _0 = \mu _1 = \mu _2 = 1$ forces $\mu _3 = 0$ and yields $u^4 + 4u^3 x_2 + 6u^2 x_2^2 = \sum _{i=1}^3 \lambda _i(u+t_i x_2)^4 - \mu _4 x_2^4$; merging the $x_2^4$ term with $-6x_1^2 x_2^2 = -\frac {1}{2}(x_1+x_2)^4 - \frac {1}{2}(x_1-x_2)^4 + x_1^4 + x_2^4$ gives $3 + 4 = 7$ rational terms for $F_{4,3}^\circ$, plus $4$ for $4x_0^3 x_3$, totaling $11$.
- $d = 5$: Theorem 5.7 gives $E_5(3) = 5 + (2-1) + |\{0,1,4,5,8\}| = 11$. Over ${\mathbb{C}}$, take the $9$ distinct nonzero roots of $1 - t + t^9 = 0$ and solve the shifted Vandermonde system for $\mu _2 = \dots = \mu _9 = 1$, $\mu _{10} = 0$. The recurrence $\mu _{9+j} = \mu _{j+1} - \mu _j$ ($j \ge 2$) yields $\mu _{11} = \dots = \mu _{17} = 0$, $\mu _{18} = -1$ (and $18 = 20 - 2 \notin W_{5,2}$ since $2 \notin \mathcal {S}_2 = \langle 3,4 \rangle$), and $\mu _{19} = \mu _{20} = 0$. Absorbing weights $0,1$ and $5x_0^4 x_3$ into $x_0^4 \ell$ via Lemma 5.3 costs $5$ terms, giving $9 + 5 = 14$.
- $d \ge 6$: Theorem 5.7 has $K_3(3) = 12$ and $E_4(3) = 8$, $E_5(3) = 11$, $E_6(3) = 16$, giving $4d - 8$ ($d \equiv 0,1 \pmod 3$) and $4d - 9$ ($d \equiv 2 \pmod 3$). For the upper bounds, $\mathcal {S}_2 = \langle 3,4 \rangle$ has $\gamma _2 = 3$ and $F_2 = 5$, so Theorem 5.8(a) gives $\operatorname{rank} _{\mathrm {W},{\mathbb{Q}} }(T_{d,3}) \le 5d - 4$ for all $d \ge 3$ (and indeed $W_{d,2} = \bigcup _{b=0}^d [4b,\, 4b + d - b] = [0,4d] \setminus \{4d-1, 4d-2, 4d-5\}$ has exact size $4d-2$ for all $d \ge 3$). Theorem 5.8(b) applies once $4d - 14 \ge \max (10, 7) = 10$, i.e. for all $d \ge 6$, giving $\operatorname{rank} _{\mathrm {W},{\mathbb{C}} }(T_{d,3}) \le 5d - 14$. At $d = 6$, $4(6) - 8 = 16 = 5(6) - 14$, giving exact equality over ${\mathbb{C}}$ and the exact $2\times$ separation from ${\underline{\mathrm{R}}} (T_{6,3}) = 8$. □

### 5.5 Universal strict exact-vs-border separation

In dimensions $d \ge 8$, Theorem 5.7 already gives $\operatorname{rank} _{\mathrm {CP},{\mathbb{F}} }(A) \ge (d - 8) + E_8(R) \ge R^2 + 9 > R^2 + 1 = {\underline{\mathrm{R}}} (T_{d,R})$ for every $R \ge 2$ and every boundary-nonzero filling $A$ over every field ${\mathbb{F}}$ (for $R = 1$, see Theorem 5.14(a)). In dimension seven, however, $K_3(R) + E_4(R) \sim \frac {5}{6}R^2$ falls below $R^2 + 1$ for large $R$. By combining Stage 1 tip elimination with the unimodular Koszul flattening of Section 3 restricted to the untouched interior level set $L_+$, we prove a universal strict separation for $T_{7,R}$ across *all* $R \ge 2$ and *every* field ${\mathbb{F}}$.

**Theorem 5.12 (Universal strict exact-vs-border gap in dimension seven).** For every integer $R \ge 2$ and every field ${\mathbb{F}}$, the seven-dimensional centred closed lattice ball indicator tensor $T_{7,R}$ satisfies

$$
\operatorname{rank} _{\mathrm {CP},{\mathbb{F}} }(T_{7,R}) \ge R^2 + 6.
$$

In particular, over ${\mathbb{R}}$ and ${\mathbb{C}}$, exact CP rank exceeds border rank ${\underline{\mathrm{R}}} _{\mathbb{R}} (T_{7,R}) = {\underline{\mathrm{R}}} _{\mathbb{C}} (T_{7,R}) = R^2 + 1$ by at least $5$ for every $R \ge 2$.

**Proof.** Restrict $T_{7,R}$ to $\{0,\dots ,R\}^7$ and apply Lemma 5.1 with $u_i = R$ on all seven axes (Stage 1), eliminating at least $7$ summands and leaving a tensor $B$ on $\{0,\dots ,R-1\}^7$ such that $B(x) = (T_{7,R})_x$ for every $x \in \{0,\dots ,R-1\}^7$ having at least two nonzero coordinates.

Group the seven axes as $1:3:3$, and define the interior representable three-square level set

$$
L_+ := [1, N-1] \setminus G, \qquad m_+ := |L_+| = N - 1 - g(N).
$$

By Legendre’s three-square theorem, every $l \in L_+$ has a representation $l = x^2 + y^2 + z^2$ with $0 \le x,y,z \le R-1$ (as $l < R^2$) and at least one coordinate nonzero (as $l \ge 1$). Therefore, for every $r \in \{0,\dots ,R-1\}$ and every pair $l,l' \in L_+$, the $7$-tuple $(r; x(l),y(l),z(l); x(l'),y(l'),z(l'))$ has *at least two nonzero coordinates*, so the slice matrices $(X_{r^2})_{l,l'} := {\mathbf{1}}\{l + l' + r^2 \le N\}$ on $L_+ \times L_+$ are completely untouched by Stage 1.

Form the three linear combinations of untouched slices on $L_+ \times L_+$ (summing over $4^k < N$, so $r = 2^k \le R-1$ lies in the surviving domain $\{0,\dots ,R-1\}$):

$$
X_a := X_0 - X_1, \qquad X_b := \sum _{\substack {k \ge 0 \\ 4^k < N}} X_{4^k}, \qquad X_c := \sum _{\substack {k \ge 0 \\ 4^k < N}} k\, X_{4^k}.
$$

Set $B^{(3)} := (X_a, X_b, X_c) \in {\mathbb{F}} ^3 \otimes {\mathbb{F}} ^{m_+} \otimes {\mathbb{F}} ^{m_+}$. By Lemma 3.1, we have $\operatorname{rank} _{\mathbb{F}} (\Phi (B^{(3)})) \le 2\,\operatorname{rank} _{\mathrm {CP},{\mathbb{F}} }(B^{(3)}) \le 2\,\operatorname{rank} _{\mathrm {CP},{\mathbb{F}} }(B)$.

By Lemma 2.6, $N' := N - G \subseteq L_+$ (since $7 \le \gamma \le N-1$ implies $1 \le N-\gamma \le N-7$ for every $\gamma \in G$), and $M_+ := L_+ \setminus N'$ has size $|M_+| = m_+ - g = N - 1 - 2g$. The block Schur-complement proof of Lemma 3.2 uses only invertibility of $\begin {pmatrix} 0 & J_{M_+} \\ -J_{M_+} & 0 \end {pmatrix}$ and $\det \begin {pmatrix} K_0 & P_0 \\ -P_0^{\mathsf{T}} & 0 \end {pmatrix} = (\det P_0)^2$, valid over every field ${\mathbb{F}}$, yielding

$$
\operatorname{rank} _{\mathbb{F}} \bigl (\Phi (B^{(3)})\bigr ) \ge 2|M_+| + 2\,\operatorname{rank} _{\mathbb{F}} (P), \qquad P := \begin {pmatrix} (X_c)_{L_+, N'} & -(X_b)_{L_+, N'} \end {pmatrix}.
$$

For $R = 2$, $g = 0$ and $|M_+| = 3 = N - 1$, giving $\operatorname{rank} _{\mathrm {CP},{\mathbb{F}} }(B) \ge 3$. For $R \ge 3$, retain the proof of Lemma 3.3 with one boundary adjustment on $L_+$: for every $\gamma = 4^a(8q+7) \in G$, both $l_2(\gamma ) = 4^a(8q+3) \ge 3$ and $l_1(\gamma ) = 4^a(8q+6) \ge 6$ lie in $L_+$, $4^{a+1} < 7\cdot 4^a \le \gamma < N$ ensures $k = a, a+1$ appear in $X_b, X_c$, and $l_2'(\gamma ) \le l_1(\gamma ) < N$ lies in $L_+$. If $l_1'(\gamma ) < N$, take $u_\gamma := e_{l_1(\gamma )}^{\mathsf{T}} - e_{l_1'(\gamma )}^{\mathsf{T}}$ as before. If $l_1'(\gamma ) = N$ (which occurs when $a = 0$ and $\gamma = N - 1$, e.g. $R = 4, \gamma = 15$), set simply $u_\gamma := e_{l_1(\gamma )}^{\mathsf{T}}$: for every $\gamma ' \in G$ and $k \ge 0$, $\gamma ' - 4^k < \gamma ' < N$, so $(X_{4^k})_{l_1(\gamma ),\, N-\gamma '} = {\mathbf{1}}\{\gamma ' - 4^k \in [l_1(\gamma ), N)\}$ agrees identically with (8)–(9). Thus $W_{\mathrm {rows}} P \Pi$ is again block upper triangular with $2 \times 2$ diagonal blocks of determinant $1$, forcing $\operatorname{rank} _{\mathbb{F}} (P) = 2g$ over every field ${\mathbb{F}}$.

Consequently $2\,\operatorname{rank} _{\mathrm {CP},{\mathbb{F}} }(B) \ge 2(N - 1 - 2g) + 4g = 2(N - 1)$, so $\operatorname{rank} _{\mathrm {CP},{\mathbb{F}} }(B) \ge N - 1$. Adding the $7$ tip eliminations yields $\operatorname{rank} _{\mathrm {CP},{\mathbb{F}} }(T_{7,R}) \ge 7 + (N - 1) = R^2 + 6$. □

**Remark 5.13.** Theorem 5.12 relies on the untouched interior entries of $T_{7,R}$ so that $X_a = X_0 - X_1$ cancels interior entries and $X_b, X_c$ yield the unimodular matrix $Q$; for arbitrary boundary-nonzero fillings in $d = 7$, Theorem 5.7 still gives $\operatorname{rank} _{\mathrm {CP},{\mathbb{F}} }(A) \ge K_3(R) + E_4(R)$ (e.g. $11$ at $R = 2$ and $20$ at $R = 3$).

**Theorem 5.14 (Low-dimensional strict gaps and a dimension-three CP lower bound).**

- **(a)** Radius one ($d \ge 3$): over every field ${\mathbb{F}}$, $\operatorname{rank} _{\mathrm {CP},{\mathbb{F}} }(T_{d,1}) = d$ (and $\operatorname{rank} _{\mathrm {W},{\mathbb{Q}} }(T_{d,1}) = d$), while ${\underline{\mathrm{R}}} _{\mathbb{C}} (T_{d,1}) = {\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{R}} }(T_{d,1}) = 2 < d$.
- **(b)** Radius two ($d \ge 3$): over ${\mathbb{F}} \in \{{\mathbb{Q}} ,{\mathbb{R}} ,{\mathbb{C}} \}$, exact CP and weighted Waring rank strictly exceed border rank in every tensor dimension $d \ge 3$: $4 > 3$ ($d = 3$), $5 > 3$ ($d = 4$), $7 > 4$ ($d = 5$), and $2d - 3 > 5$ ($d \ge 6$), with the lower bound holding over every field for every boundary-nonzero filling ($d \ge 4$) and every full-support filling ($d = 3$).
- **(c)** Dimension six ($R \in \{2,\dots ,10\}$ and all dyadic $R = 2^k$): for every boundary-nonzero filling $A$ over every field ${\mathbb{F}}$, $\operatorname{rank} _{\mathrm {CP},{\mathbb{F}} }(A) \ge E_6(R) > {\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{R}} }(T_{6,R})$ holds for every $R \in \{2,3,\dots ,10\}$ and for every dyadic radius $R = 2^k$ ($k \ge 1$), with exact dyadic separation

  $$
  E_6(2^k) - {\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{R}} }(T_{6,2^k}) = 4 + 2(2R - 2 - u_2 - u_3) \ge 4 > 0.
  $$

  (Against the universal ceiling $R^2 + 1$, $E_6(R) > R^2 + 1$ for $R \in \{2,3,4,5,6\}$, equals $R^2+1$ at $R = 7$, and satisfies $E_6(R) < R^2 + 1$ for every $R \ge 8$.)
- **(d)** Dimension three (general $R \ge 2$): over every field ${\mathbb{F}}$,

  $$
  \operatorname{rank} _{\mathrm {CP},{\mathbb{F}} }(T_{3,R}) \ge 3 + \bigl |\bigl \{\max (A_2 \cap [1, R^2 - j^2]) : 1 \le j \le R - 1\bigr \}\bigr |.
  $$

**Proof.** (a) At $R = 1$, $F_{d,1}(x_0,x_1) = x_0^d + d x_0^{d-1} x_1 = \lim _{\varepsilon \to 0} \varepsilon ^{-1}((x_0+\varepsilon x_1)^d - (1-\varepsilon ) x_0^d)$ gives ${\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{R}} }(T_{d,1}) \le 2$, matching $\operatorname{rank} _{1:(d-1)}(T_{d,1}) = 2$. For exact rank, Stage 1 eliminates index $1$ on all $d$ axes (cost $d$), giving $\operatorname{rank} _{\mathrm {CP},{\mathbb{F}} }(A) \ge d$ for every boundary-nonzero filling over every field ${\mathbb{F}}$; conversely, $T_{d,1} = (e_0 + b_1)\otimes e_0^{\otimes (d-1)} + \sum _{i=2}^d e_0^{\otimes (i-1)} \otimes b_1 \otimes e_0^{\otimes (d-i)}$ has CP rank $d$ over every field, and $F_{d,1} = x_0^{d-1}(x_0 + d x_1)$ has rational Waring rank $d$ by Lemma 5.3.

(b) Immediate from comparing Theorems 4.2 and 5.4.

(c) Direct evaluation of $E_6(R) = 6 + 2(2R-2-u_2-u_3) + (N+1-2g(N)-2\delta (R))$ from Theorem 5.7 against Table 3 gives $(E_6(R),\, \mathrm {UB}_{\mathrm {S},{\mathbb{R}} })$ equal to $(9,5)$, $(16,8)$, $(21,13)$, $(32,20)$, $(39,27)$, $(50,38)$, $(59,45)$, $(74,62)$, $(89,71)$ for $R = 2,\dots ,10$ respectively, with $E_6(R) > \mathrm {UB}_{\mathrm {S},{\mathbb{R}} }$ in every case. For every dyadic $R = 2^k$ ($k \ge 1$), $\delta (R) = 1$ and Theorem 4.6 gives ${\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{R}} }(T_{6,2^k}) = N + 1 - 2g(N)$, so subtracting gives

$$
E_6(2^k) - \bigl (N + 1 - 2g(N)\bigr ) = 4 + 2(R - 1 - u_2) + 2(R - 1 - u_3) \ge 4 > 0
$$

since $u_2 = \lfloor R/\sqrt {2} \rfloor \le R - 1$ and $u_3 = \lfloor R/\sqrt {3} \rfloor \le R - 1$ for every $R \ge 1$ (growing linearly as $2(2 - 1/\sqrt {2} - 1/\sqrt {3})R + O(1)$). Against $N + 1$, we have $(E_6(R) - (N+1))/2 = 1 + 2R - u_2 - u_3 - g(N) - \delta (R)$, which is positive for $R \in \{2,\dots ,6\}$ ($E_6(2) = 9 > 5$), zero at $R = 7$ ($50 = 50$), and negative at $R = 8, 9$ ($59 < 65$, $74 < 82$); for all $R \ge 10$, counting just the $a = 0$ gaps $8q+7 \le N$ gives $g(N) \ge \lfloor (N+1)/8 \rfloor \ge (R^2 - 7)/8 > 3 + (2 - 1/\sqrt {2} - 1/\sqrt {3})R > 1 + 2R - u_2 - u_3 - \delta (R)$, whence $E_6(R) < R^2 + 1$ for every $R \ge 8$.

(d) Stage 1 eliminates index $R$ on all three axes of $T_{3,R}$ (cost $3$), leaving $B$ on $\{0,\dots ,R-1\}^3$ untouched at every point with at least two nonzero coordinates. Restrict $B_{1:2}$ to rows $j \in \{1,\dots ,R-1\}$ and columns $(x,y) \in \{0,\dots ,R-1\}^2 \setminus \{(0,0)\}$. Every entry in this submatrix has at least two nonzero coordinates and thus equals ${\mathbf{1}}\{x^2 + y^2 \le R^2 - j^2\}$. Since $R^2 - (R-1)^2 = 2R - 1 \ge 3$, every row is nonempty and its nested support is determined by $\max (A_2 \cap [1, R^2 - j^2])$, so the number of distinct values equals its rank over every field ${\mathbb{F}}$. □

Figure 2 illustrates the growing separation between exact CP/Waring rank and border rank across dimensions at $R = 2$ and $R = 3$, as well as the $d$-slope comparison across radii from Table 6.

![Complex ranks in dimensions 1 to 12. Border rank levels off at 5 for radius 2 and 10 for radius 3. At radius 3 in six dimensions both exact ranks are 16 and border rank is 8.](tensor2x-fe8ad663.svg)

![Radii 2 to 12: the lower and upper bounds on the slope of exact rank with dimension grow quadratically in radius, with leading terms 5R²/18 and R².](tensor3x-d7a28516.svg)

**Figure 2:** Complex ranks of the centred closed lattice ball indicator $T_{d,R}$ on $\mathbb Z^d$. (a) Solid curves bound the exact CP and Waring ranks; dashed curves bound border rank. Filled and open circles mark exact $R=3$ CP/Waring and border ranks, respectively. Split curves indicate unresolved cases, including $[6,8]$ for border rank at $(d,R)=(4,3)$. At $(6,3)$ both exact ranks are twice the border rank. (b) The curve quadrature upper bound and three-axis substitution lower bound have coefficients of order $R^2$ in $d$. The dotted curve gives the leading term of the lower coefficient. Border rank is constant in $d$ for $d\ge 7$.

## 6 Open Problems

We close with five open problems left by this study of centred lattice ball tensors.

**Open Problem 6.1 (Exact border rank in dimension six).** Theorem 4.6 and Remark 4.7 prove ${\underline{\mathrm{R}}} _{\mathbb{C}} (T_{6,R}) = {\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{R}} }(T_{6,R}) = R^2 + 1 - 2g(R^2)$ for every dyadic radius $R = 2^k$ ($k \ge 1$) and every $R \in \{1,2,3,4,5,6,8,10,16\}$. Does ${\underline{\mathrm{R}}} _{\mathbb{C}} (T_{6,R}) = {\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{R}} }(T_{6,R}) = R^2 + 1 - 2g(R^2)$ hold for *all* $R \ge 1$, starting with $T_{6,7}$ (where all four border ranks lie in $[36,38]$)? An affirmative answer would also extend the strict exact-vs-border gap $E_6(R) > {\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{R}} }(T_{6,R})$ of Theorem 5.14(c) to every $R \ge 2$.

**Open Problem 6.2 (Asymptotic border rank in $d = 3,4,5$ and frequency of drops).** By Corollary 4.11, every $3$-way Koszul flattening is capped at $2(R+1)$ in $d = 3$ and $o(R^2)$ in $d = 4, 5$, while Theorem 4.8 gives $\Theta (R^2)$ upper bounds ($\sim \frac {1}{6}R^2$ over ${\mathbb{C}}$ in $d = 3$, and $\frac {1}{4}R^2 + 3$, $\frac {1}{3}R^2 + \frac {8}{3}$ along $R = 2^k$ in $d = 4, 5$). For each $d \in \{3,4,5\}$, determine the asymptotic order of ${\underline{\mathrm{R}}} _{\mathbb{C}} (T_{d,R})$—in particular, determine $\liminf _{R \to \infty } {\underline{\mathrm{R}}} _{\mathbb{C}} (T_{d,R})/R^2$ and $\limsup _{R \to \infty } {\underline{\mathrm{R}}} _{\mathbb{C}} (T_{d,R})/R^2$. (Methods beyond $3$-way Koszul flattenings, such as border apolarity [8, 14, 29]—and in $d = 3$, beyond all linear flattenings [28]—are required to prove a quadratic lower bound.) Moreover, in $d = 5$, how frequently does ${\underline{\mathrm{R}}} _{\mathbb{C}} (T_{5,R})$ decrease when $R$ increases, as occurs from $R = 7$ to $R = 8$ in Theorem 4.9?

**Open Problem 6.3 (Exact slope at $R = 3$ and real versus complex Waring rank).** Close the gap between the arbitrary-field CP lower bound $4d - 9$ and the complex Waring upper bound $5d - 14$ for $T_{d,3}$ ($d \ge 7$), starting with the first unresolved case in that range, $\operatorname{rank} _{\mathrm {CP},{\mathbb{C}} }(T_{7,3}) \in [20, 21]$ (at $R = 3$, the lower-dimensional cases $d = 4, 5$ also remain open). In particular, determine whether $\operatorname{rank} _{\mathrm {CP},{\mathbb{C}} }(T_{d,3}) = \operatorname{rank} _{\mathrm {W},{\mathbb{C}} }(T_{d,3})$ for all $d$, and whether real Waring rank strictly exceeds complex Waring rank already at $T_{6,3}$, i.e. whether $\operatorname{rank} _{\mathrm {W},{\mathbb{R}} }(T_{6,3}) > 16 = \operatorname{rank} _{\mathrm {W},{\mathbb{C}} }(T_{6,3})$.

**Open Problem 6.4 (Tightening the $\Theta (R^2 d)$ slope factor and minimum-filling optimality).** Narrow the asymptotic ratio $18/5 = 3.6$ between the $3$-axis block-substitution lower-bound slope $\frac {5}{18}R^2 + O(R)$ (Theorem 5.7) and the square-weight curve-quadrature upper-bound slope $(R-1)^2 + 1$ (Theorem 5.8). Also decide whether the indicator $T_{d,R}$ minimises CP rank over ${\mathbb{C}}$: (i) among all boundary-nonzero fillings for every $d \ge 4$ and $R \ge 1$ (for $R \ge 2$, Lemma 5.6(a) rules out tip-only boundaries, whereas at $R = 1$ the boundary consists solely of tips in every dimension and the indicator already attains the minimum rank $d$; in $d = 2$ the boundary-nonzero minimum equals $|\{x \ge 0 : R^2 - x^2 \text { is a square}\}|$, which is strictly smaller than $\operatorname{rank} (T_{2,R})$ for every $R \ge 2$ with no prime divisor $\equiv 1 \pmod 4$ and even for non-tip-only radii such as $R = 10$, while in $d = 3$ every dyadic $R = 2^k$, $k \ge 1$, has a tip-only boundary of CP rank $3$ by Lemma 5.6(b)); and (ii) among all *full-support* fillings for every $d \ge 2$ and $R \ge 1$.

**Open Problem 6.5 (Universal low-dimensional strict separation).** Theorem 5.12 establishes $\operatorname{rank} _{\mathrm {CP},{\mathbb{F}} }(T_{7,R}) > {\underline{\mathrm{R}}} (T_{7,R})$ for all $R \ge 2$ and every field ${\mathbb{F}}$, and Theorem 5.14 establishes strict separation for $R \in \{1,2\}$ ($d \ge 3$) and in $d = 6$ for $R \le 10$ and all dyadic $R = 2^k$. Prove strict separation $\operatorname{rank} _{\mathrm {CP},{\mathbb{F}} }(T_{d,R}) > {\underline{\mathrm{R}}} _{\mathrm {S},{\mathbb{R}} }(T_{d,R})$ for every field ${\mathbb{F}}$ and all sufficiently large $R$ in dimensions $d \in \{3,4,5,6\}$.

Off-centre lattice ball tensors in dimensions $d \ge 3$—which exhibit a qualitatively different, super-quadratic flattening-rank explosion under generic translations for $d \ge 6$—are left to a separate paper.

## Use of generative AI

This paper was produced with extensive use of multiple generative AI tools. Under my direction, these tools contributed substantially to developing the results and proofs, drafting the text, writing the computational verification and figure-generation code, searching the literature, and reviewing the manuscript for errors. The mathematical results and tabulated bounds have been formally verified in the Lean 4 proof assistant (Mathlib v4.33.1, using only Lean’s standard three axioms, with Landau’s two-square asymptotic and the Alexander–Hirschowitz theorem remaining cited external results, and with the Lean development working directly in the symmetric coordinate-tensor model rather than passing through multivariate polynomial polarization). The formal proofs were also written with these tools, some of them follow a different route from the proofs printed here (in particular, the finite modular Koszul-flattening lower bounds are certified in Lean’s kernel via small-prime witnesses rather than modulo $1{,}000{,}003$ and $1{,}000{,}033$, which are checked independently by the accompanying scripts), and the agreement between the formal statements and the text was checked independently with these tools. All finite examples, modular Koszul-flattening certificates, rational and complex Waring decompositions, and tabulated bounds reported in the paper have also been verified computationally in exact integer, rational, and finite-field arithmetic. I take full responsibility for the contents of the paper, including any errors.

## Code availability

The Lean 4 formalisation (`lean/LatticeBall/`) and the scripts that independently verify the numerical examples, modular rank certificates, rational and complex decompositions, and tabulated values, together with the script that generates the figure data, are available at [`https://github.com/joshbla/lattice-ball-tensors`](https://github.com/joshbla/lattice-ball-tensors) and archived on Zenodo together with this paper at [`https://doi.org/10.5281/zenodo.25700937`](https://doi.org/10.5281/zenodo.25700937).

## References

- [1] J. Alexander and A. Hirschowitz. Polynomial interpolation in several variables. *Journal of Algebraic Geometry*, 4(2):201–222, 1995.
- [2] Boris Alexeev, Michael A. Forbes, and Jacob Tsimerman. Tensor rank: Some lower and upper bounds. In *2011 IEEE 26th Annual Conference on Computational Complexity (CCC 2011)*, pages 283–291. IEEE, 2011. arXiv:1102.0072.
- [3] Edoardo Ballico. Gaps in the pairs (border rank, symmetric rank) for symmetric tensors. *Sarajevo Journal of Mathematics*, 9(2):169–181, 2013. arXiv:1111.1428.
- [4] Edoardo Ballico and Alessandra Bernardi. Stratification of the fourth secant variety of Veronese varieties via the symmetric rank. *Advances in Pure and Applied Mathematics*, 4(2):215–250, 2013. arXiv:1005.3465.
- [5] Alessandra Bernardi, Alessandro Gimigliano, and Monica Idà. Computing symmetric rank for symmetric tensors. *Journal of Symbolic Computation*, 46(1):34–53, 2011. arXiv:0908.1651.
- [6] Markus Bläser, Matthias Christandl, and Jeroen Zuiddam. The border support rank of two-by-two matrix multiplication is seven. *Chicago Journal of Theoretical Computer Science*, 2018(5):1–16, 2018. arXiv:1705.09652.
- [7] Laura Brustenga i Moncusí and Shreedevi K. Masuti. The Waring rank of binary binomial forms. *Pacific Journal of Mathematics*, 313(2):327–342, 2021. arXiv:2106.15658.
- [8] Weronika Buczyńska and Jarosław Buczyński. Apolarity, border rank, and multigraded Hilbert scheme. *Duke Mathematical Journal*, 170(16):3659–3702, 2021. arXiv:1910.01944.
- [9] Enrico Carlini, Maria Virginia Catalisano, and Anthony V. Geramita. The solution to the Waring problem for monomials and the sum of coprime monomials. *Journal of Algebra*, 370:5–14, 2012. arXiv:1110.0745.
- [10] Enrico Carlini, Mario Kummer, Alessandro Oneto, and Emanuele Ventura. On the real rank of monomials. *Mathematische Zeitschrift*, 286(1–2):571–577, 2017. arXiv:1602.01151.
- [11] Lin Chen, Eric Chitambar, Runyao Duan, Zhengfeng Ji, and Andreas Winter. Tensor rank and stochastic entanglement catalysis for multipartite pure states. *Physical Review Letters*, 105(20):200501, 2010.
- [12] Matthias Christandl, Fulvio Gesmundo, Daniel Stilck França, and Albert H. Werner. Optimization at the boundary of the tensor network variety. *Physical Review B*, 103(19):195139, 2021. arXiv:2006.16963.
- [13] Gonzalo Comas and Malena Seiguer. On the rank of a binary form. *Foundations of Computational Mathematics*, 11(1):65–78, 2011. arXiv:math/0112311.
- [14] Austin Conner, Alicia Harper, and J. M. Landsberg. New lower bounds for matrix multiplication and $\det _3$. *Forum of Mathematics, Pi*, 11:e17, 2023. arXiv:1911.07981.
- [15] Carl Friedrich Gauss. *Disquisitiones Arithmeticae*. Gerhard Fleischer, jun., Leipzig, 1801.
- [16] Masoud Gharahi and Vladimir Lysikov. Persistent tensors and multiqudit entanglement transformation. *Quantum*, 8:1238, 2024. arXiv:2211.00652.
- [17] Emil Grosswald. *Representations of Integers as Sums of Squares*. Springer-Verlag, New York, 1985.
- [18] G. H. Hardy and E. M. Wright. *An Introduction to the Theory of Numbers*. Oxford University Press, Oxford, 6th edition, 2008. Revised by D. R. Heath-Brown and J. H. Silverman.
- [19] Paul Haubenwallner and Matthias Heller. Factorizing binary tensors into quantics tensor trains. arXiv:2606.04506, 2026.
- [20] Joachim Jelisiejew, J. M. Landsberg, and Arpan Pal. Concise tensors of minimal border rank. *Mathematische Annalen*, 388(3):2473–2517, 2024. Published online 2023; arXiv:2205.05713.
- [21] Edmund Landau. Über die Einteilung der positiven ganzen Zahlen in vier Klassen nach der Mindestzahl der zu ihrer additiven Zusammensetzung erforderlichen Quadrate. *Archiv der Mathematik und Physik (3)*, 13:305–312, 1908.
- [22] J. M. Landsberg. *Tensors: Geometry and Applications*, volume 128 of *Graduate Studies in Mathematics*. American Mathematical Society, Providence, RI, 2012.
- [23] J. M. Landsberg and Giorgio Ottaviani. Equations for secant varieties of Veronese and other varieties. *Annali di Matematica Pura ed Applicata*, 192(4):569–606, 2013. arXiv:1111.4567.
- [24] J. M. Landsberg and Giorgio Ottaviani. New lower bounds for the border rank of matrix multiplication. *Theory of Computing*, 11:285–298, 2015. arXiv:1112.6007.
- [25] J. M. Landsberg and Zach Teitler. On the ranks and border ranks of symmetric tensors. *Foundations of Computational Mathematics*, 10(3):339–366, 2010. arXiv:0901.0487.
- [26] Adrien-Marie Legendre. *Essai sur la théorie des nombres*. Duprat, Paris, 1798. An VI.
- [27] Jianze Li. Rank additivity and Comon’s conjecture for real Hankel tensors. arXiv:2611.13823, 2026.
- [28] Benjamin Lovitz. Explicit tensors beyond the linear flattening barrier. arXiv:2610.08504, 2026.
- [29] Tomasz Mańdziuk. Border rank lower bounds beyond weak border apolarity. arXiv:2609.12121, 2026.
- [30] Pieter Moree and Jilyana Cazaran. On a claim of Ramanujan in his first letter to Hardy. *Expositiones Mathematicae*, 17(4):289–311, 1999.
- [31] Ryoma Onaka, Kengo Nakamura, Masaaki Nishino, and Norihito Yasuda. Tensor decomposition meets knowledge compilation: A study comparing tensor trains with OBDDs. *Proceedings of the AAAI Conference on Artificial Intelligence*, 39(14):15109–15117, 2025. arXiv:2502.03702.
- [32] I. V. Oseledets. Tensor-train decomposition. *SIAM Journal on Scientific Computing*, 33(5):2295–2317, 2011.
- [33] David Raveh and Rafael I. Nepomechie. Dicke states as matrix product states. *Physical Review A*, 110(5):052438, 2024. arXiv:2408.04729.
- [34] Gleb Ryzhakov and Ivan Oseledets. Constructive TT-representation of the tensors given as index interaction functions with applications. arXiv:2206.03832, 2022.
- [35] Joshua Blake Smith. Efficiency of direct methods on circular matrices and quality of solutions. Course project manuscript, Introduction to Numerical Analysis (MATH 5610), Department of Mathematics, University of Utah; code at [`https://github.com/joshbla/math_5610`](https://github.com/joshbla/math_5610).
- [36] Joshua Blake Smith. Rank geometry of lattice disk matrices. Zenodo preprint, Version 1, [`https://doi.org/10.5281/zenodo.25515043`](https://doi.org/10.5281/zenodo.25515043), 2026.
- [37] Volker Strassen. Rank and optimal computation of generic tensors. *Linear Algebra and its Applications*, 52–53:645–685, 1983.
- [38] Jeroen Zuiddam. A note on the gap between rank and border rank. *Linear Algebra and its Applications*, 525:33–44, 2017. arXiv:1504.05597.
