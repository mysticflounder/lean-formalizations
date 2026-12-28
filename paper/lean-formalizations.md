---
title: "Formalizations in discrete geometry and additive combinatorics in Lean 4"
author: Adam McKenna
date: "December 2026"
abstract: |
  We describe a library of Lean 4 formalizations built on Mathlib. Its
  completed parts are: the Balog–Szemerédi–Gowers theorem for difference sets
  in an arbitrary abelian group, with explicit constants; Dumitrescu's bound
  $(11n^2-18n)/12$ on the number of isosceles triangles in a planar set in
  convex position, in the case where at least three points lie on the minimum
  enclosing circle; the inequality $V-E+F\le 2$ for connected combinatorial
  maps and the planar edge bounds that follow from Euler's formula; a finite
  intersection bound of Bézout type for real plane curves; the elementary
  layer of the Elekes–Sharir and Guth–Katz approach to distinct distances;
  and a theorem on generic planar projections that minimize the bisector
  energy of Lund, Sheffer and de Zeeuw. We also give a formal proof that the
  Pach–de Zeeuw theorem on distinct distances on a plane curve, for an
  irreducible curve that is not a line or a circle, follows from three
  incidence statements of their paper, which we state but do not prove.
  For each result we give the statement that Lean checks, its source, and
  the points where the two differ. We list the parts of the library that are
  incomplete. No new bound on a problem in discrete geometry is claimed.
---

# 1. Introduction

This paper documents the library `lean-formalizations` [Repo], a collection
of formal proofs in Lean 4 [MU21] over Mathlib [mC20]. The subjects are
additive combinatorics, incidence and distance problems in the plane, convex
geometry, and planar maps. Most of the results are known theorems. The
purpose of the paper is to say exactly what has been formalized, so that a
reader can use or cite a result without reading the Lean source.

The library has 166 Lean files and about 89,000 lines. Its only dependency
is Mathlib. The descriptions refer to commit
`cad5f52ddf961fabdf9f6e7a59e618ba97bda4cf`, with Lean and Mathlib at
version 4.33.1.

Each result has one of three statuses.

- *Proved.* Lean accepts a complete proof. The proof uses no axioms beyond
  `propext`, `Classical.choice` and `Quot.sound`, the three standard axioms
  on which Mathlib relies. All results in Sections 2 to 7 and 10 have this status, and so
  does Proposition 9.1.
- *Conditional.* Lean accepts a complete proof of an implication whose
  hypotheses include named statements from the literature that the library
  does not prove. Section 8 contains the one result of this kind that we
  present.
- *Incomplete.* The Lean text contains `sorry`, the placeholder for a missing
  proof. Section 9 lists every such declaration.

The main results are the following.

| Result | Source | Status | Section |
|:------------------------------|:------------------|:------------------|:-------|
| Balog–Szemerédi–Gowers theorem, difference sets | [BS94, Gow98] | Proved | 2 |
| Isosceles triangles in convex position, at least three points on the minimum enclosing circle | [Dum06, (5)] | Proved | 3 |
| $V-E+F\le2$, $E\le 3V-6$, $E\le M(3V-6)$ | Classical | Proved | 4 |
| Finite intersection of real plane curves | Bézout; [PdZ17, Thm 2.1] | Proved, without the sharp constant | 5 |
| Distance energy and rich isometries | [ES11, GK15] | Proved, elementary layer only | 6 |
| Projections of minimal bisector energy | See Section 7 | Proved | 7 |
| Distinct distances on an irreducible curve | [PdZ17, Thm 1.1] | Conditional on three statements | 8 |

**Notation.** All point sets are finite. We write $|x-y|$ for the Euclidean
distance. For finite subsets $X,Y$ of an abelian group,
$X-Y=\{x-y:x\in X,\ y\in Y\}$, and the *additive energy* $E(X,Y)$ is the
number of $(x,x',y,y')\in X^2\times Y^2$ with $x+y=x'+y'$. A planar set is in
*general position* when no three of its points are collinear and no four lie
on a circle.

# 2. The Balog–Szemerédi–Gowers theorem

**Theorem 2.1.** *Let $G$ be an abelian group and let $0<\eta\le1$. Let
$X,Y\subseteq G$ be nonempty finite sets with $|X|=|Y|=n$ and
$E(X,Y)\ge\eta n^3$. Then there are $X'\subseteq X$ and $Y'\subseteq Y$ with*
$$|X'|\ge\frac{\eta}{16}\,n,\qquad |Y'|\ge\frac{\eta}{16}\,n,\qquad
|X'-Y'|\le C(\eta)\,n,$$
*where*
$$C(\eta)=\frac{16}{\eta}\left(\frac{16}{\eta}\cdot
\frac{2^{13}(4/\eta)^3+2^{12}}{(\eta/2)^5}\right)^{3}+1 .$$

The library also has two forms with unspecified positive constants
$c,C$ that depend only on $\eta$ and the group. The first is the statement
above. The second is the case of one set: if $E(X,X)\ge\eta|X|^3$, then some
$X'\subseteq X$ has $|X'|\ge c|X|$ and $|X'-X'|\le C|X|$. It is not a
special case of Theorem 2.1, because there $X'$ and $Y'$ may be different
even if $X=Y$.

**Sources.** The theorem is due to Balog and Szemerédi [BS94], and Gowers
[Gow98] gave the proof with polynomial bounds. The formal proof follows the
graph-theoretic argument in Tao and Vu [TV06, §6.4] and the
dependent-random-choice lemmas of Fox and Sudakov [FS11, §5]. The constant
$C(\eta)$ grows like $\eta^{-28}$ as $\eta\to0$. It is the constant that this
proof gives, and we made no attempt to improve it.

**Proof route.** Let $r(s)$ be the number of representations $s=x+y$ with
$x\in X$, $y\in Y$. The first step passes from energy to a dense graph.

**Lemma 2.2.** *Suppose $\eta>0$, $|X|=|Y|=n\ge1$, $\eta n\ge4$ and
$E(X,Y)\ge\eta n^3$. Then for some threshold $\theta$ the set
$S=\{s\in X+Y: r(s)\ge\theta\}$ has $|S|\le(4/\eta)n$, and at least
$(\eta/2)n^2$ pairs $(x,y)\in X\times Y$ have $x+y\in S$.*

The pairs in Lemma 2.2 are the edges of a bipartite graph on $X\cup Y$.
Dependent random choice gives large $X'$ and $Y'$ such that every
$x\in X'$ and $y\in Y'$ are joined by many paths of length three. A path
$x,y_1,x_1,y$ gives $x+y=(x+y_1)-(x_1+y_1)+(x_1+y)$ with the three terms in
$S$, and counting these representations bounds $|X'+Y'|$. The
Plünnecke–Ruzsa inequality then bounds $|Y'+Y'|$, and Ruzsa's triangle
inequality gives the bound for $|X'-Y'|$.

**Earlier formalizations.** Koutsoukou-Argyraki, Bakšys and Edmonds
formalized the theorem in Isabelle/HOL [KBE23]. Mathlib 4.33.1 does not
contain it.

A small related lemma is also in the library: a subset of a real vector space
with no three collinear points contains no nontrivial three-term arithmetic
progression.

# 3. Isosceles triangles in convex position

For a finite planar set $P$ let $I(P)$ be the number of pairs
$(p,\{q,r\})$ with $p,q,r\in P$ distinct and $|p-q|=|p-r|$. So $I(P)$ counts
isosceles triangles, and each equilateral triangle is counted three times. The
set $P$ is in *convex position* if no $p\in P$ is in the convex hull of
$P\setminus\{p\}$.

**Theorem 3.1.** *Let $P$ be a set of $n$ points in the plane that is in
convex position and is not contained in a line. Suppose that at least three
points of $P$ lie on the minimum enclosing circle of $P$. Then*
$$I(P)\le\frac{11n^2-18n}{12}.$$

**Source.** This is inequality (5) in Dumitrescu's paper [Dum06], where it is
a step in the proof of a lower bound for the number of distinct distances
from a vertex of a convex polygon. Dumitrescu derives (5) in the case where
the smallest enclosing disk has more than two points of $P$ on its boundary.
He treats the case of two boundary points by a different argument, which
bounds distances directly and does not use (5). The hypothesis on the
enclosing circle in Theorem 3.1 is therefore the hypothesis of the source
argument. We have not formalized the bound without it, nor Dumitrescu's
theorem on distances. Nivasch, Pach, Pinchasi and Zerbib [NPPZ13] later
improved the bound, and that improvement is not formalized.

**Proof route.** The proof follows [Dum06]. Three points of $P$ on the
minimum enclosing circle can be chosen so that they form a triangle with no
obtuse angle. This triangle cuts $P$ into three caps with $m_1$, $m_2$ and
$m_3$ points, where the corners are shared, so $m_1+m_2+m_3=n+3$. A segment
$qr$ is the base of at most two isosceles triangles, because its
perpendicular bisector contains at most two points of $P$. This gives
$I(P)\le n(n-1)$. In a cap with $m$ points, at least
$\binom m2-(m-1)^2/4=(m^2-1)/4$ of the segments are the base of at most one
isosceles triangle. The three families of segments are disjoint. Hence
$$I(P)\le n(n-1)-\sum_{i=1}^{3}\frac{m_i^2-1}{4}
\le n(n-1)-\frac{n^2+6n}{12}=\frac{11n^2-18n}{12},$$
where the second inequality is Cauchy–Schwarz.

Most of the formal work is in steps that the paper proof takes from a
figure. The development constructs the minimum enclosing circle, finds the
non-obtuse triangle on its boundary, constructs the cyclic order of a set in
convex position, and proves that each cap is a contiguous arc in that order.
It has 40 files and about 17,000 lines.

# 4. Planar maps and trees

## 4.1. Combinatorial maps

A *combinatorial map* on a finite set $D$ of darts is a triple of
permutations $\sigma,\alpha,\varphi$ of $D$ with $\varphi\alpha\sigma=1$ such
that $\alpha$ is an involution with no fixed point. The vertices, edges and
faces are the cycles of $\sigma$, $\alpha$ and $\varphi$, and $V$, $E$ and
$F$ are their numbers. The map is *connected* if $\sigma$ and $\alpha$
generate a transitive group on $D$, and it is *planar* if $V-E+F=2$. It is
*simple* if the two ends of each edge are different vertices and no two
edges have the same pair of ends. This model is standard; see
[LZ04, §1.3.3].

**Theorem 4.1.** *Every connected combinatorial map has $V-E+F\le2$.*

**Theorem 4.2.** *Every connected, planar, simple combinatorial map with
$V\ge3$ has $E\le3V-6$.*

**Theorem 4.3.** *Let $H$ be a finite multigraph with $v\ge3$ vertices in
which each unordered pair of vertices, equal or different, is the pair of
ends of at most $M$ edges. Suppose there is a connected, planar, simple combinatorial map with
$v$ vertices whose number of edges is at least the number of distinct pairs
of ends in $H$. Then $H$ has at most $M(3v-6)$ edges.*

**Theorem 4.4.** *Let the dual of $(\sigma,\alpha,\varphi)$ be
$(\varphi^{-1},\alpha^{-1},\sigma^{-1})$. The dual is connected when the map
is connected, and conversely. The dual is planar when the map is planar, and
conversely.*

These are classical facts. Planarity here is the numerical condition
$V-E+F=2$. The library does not prove that a graph drawn in the plane without
crossings gives a planar combinatorial map; see Section 9. For the same
reason the hypothesis of Theorem 4.3 is about a combinatorial map and not
about a drawing.

**Proof route for Theorem 4.1.** Let $C^0$, $C^1$ and $C^2$ be the spaces of
functions from the vertices, edges and faces to $\mathbb F_2$, with the
coboundary maps $\delta_0:C^0\to C^1$ and $\delta_1:C^1\to C^2$. Then
$\delta_1\delta_0=0$, so
$\operatorname{rank}\delta_0+\operatorname{rank}\delta_1\le E$. For a
connected nonempty map, $\ker\delta_0$ and the kernel of the transpose of
$\delta_1$ have dimension at most one. So
$\operatorname{rank}\delta_0\ge V-1$ and
$\operatorname{rank}\delta_1\ge F-1$, and the theorem follows.

**Credits and earlier work.** The definition of a combinatorial map and its
basic lemmas are not ours. We copied them from a proposed addition to Mathlib
by Kyle Miller and Rida Hamadani [MH24], which was closed without being
merged, and added five lemmas to that file. The theorems above are proved in
this library. In Coq, Dufourd [Duf08] proved the genus theorem and Euler's
formula for hypermaps, which are more general than the maps used here. He
notes that the Coq proof of the four colour theorem by Gonthier and others
also uses hypermaps.

## 4.2. Trees

Three lemmas support arguments that build a tree one leaf at a time.

**Proposition 4.5.** *(a) The vertices of a finite tree can be listed as
$v_1,\dots,v_n$ so that each $v_k$ with $k\ge2$ has exactly one neighbour
among $v_1,\dots,v_{k-1}$.
(b) If the vertices $v_1,\dots,v_m$ of a graph are listed so that each $v_k$
with $k\ge2$ has a neighbour among $v_1,\dots,v_{k-1}$, then each nonempty
initial segment of the list induces a connected subgraph.
(c) A function on the vertices of a connected graph that has equal values at
adjacent vertices is constant.*

For a tree and a list as in (a), the library also constructs the bijection
between $v_2,\dots,v_n$ and the edges that sends $v_k$ to the edge joining it
to its earlier neighbour.

# 5. Real plane curves

For $p\in\mathbb R[x,y]$ let $Z(p)\subseteq\mathbb R^2$ be its real zero set.
Irreducible means irreducible over $\mathbb R$, and an irreducible curve is
the real zero set of an irreducible polynomial.

**Theorem 5.1.** *For all $d_1,d_2$ there is a constant $C$ with the
following property. Let $p$ and $q$ be nonzero polynomials of total degree at
most $d_1$ and $d_2$. Suppose that no infinite set of the form $Z(f)$ with
$f$ irreducible is contained in $Z(p)\cap Z(q)$. Then $Z(p)\cap Z(q)$ is
finite and has at most $C$ points.*

The proof gives $C=(d_1+d_2+1)^8+1$. Bézout's inequality, which is
[PdZ17, Theorem 2.1], has the constant $d_1d_2$, and the library does not
prove that in general. The hypotheses also differ. The theorem in [PdZ17]
assumes that $p$ and $q$ have no common factor, while Theorem 5.1 allows a
common factor whose real zero set is finite, such as $x^2+y^2$. The library
proves the bound $d_1d_2$ in two special cases.

**Proposition 5.2.** *Let $h$ and $k$ be irreducible, not associated, and of
total degree at most $d_1$ and $d_2$. Suppose that $h$ involves only $y$
and that $k$ has positive degree in $x$. Then
$Z(h)\cap Z(k)$ is finite and has at most $d_1d_2$ points.*

In the second case $h$ is a nonzero polynomial in $y$ that need not be
irreducible, and $k$ is a nonzero polynomial of positive degree in $x$ that
need not be irreducible either. The hypothesis is then
that $k$ is not divisible by the equation of any line contained in $Z(h)$.

**Proof route.** If $p$ and $q$ are primitive and coprime as polynomials in
one variable over the polynomial ring in the other, their resultant is a
nonzero polynomial in one variable. Its roots contain the corresponding
coordinates of all common zeros. Each fibre over such a root is finite, with
at most $\max(\deg p,\deg q)$ points. Theorem 5.1 follows by a sum over pairs
of irreducible factors. If the two factors in a pair are associated, their
resultant is zero and this argument does not apply. Their common zero set is
then finite by hypothesis. It consists of singular points, and it is bounded
by the same method, applied to the factor and one of its partial derivatives.
The resultant is Mathlib's.

# 6. Distances in the plane

## 6.1. The elementary layer of the energy method

Let $P$ be a set of $n$ points in the plane. For $r>0$ let $m_r$ be the number of
ordered pairs $(p,q)\in P^2$ with $|p-q|=r$. Let $D$ be the number of
distinct nonzero distances, and let $Q(P)=\sum_r m_r^2$ be the *distance
energy*. For an isometry $g$ of the plane, let $\rho(g)=|\{p\in P:g(p)\in P\}|$.
A *direct* isometry preserves orientation.

**Theorem 6.1.** *(a) $(n(n-1))^2\le D\cdot Q(P)$.*

*(b) If $P$ is in general position, then $m_r\le3n$ for all $r$, and
$Q(P)\le3n^3$. Hence $(n(n-1))^2\le3n^3D$.*

*(c) If $P$ is in general position, the set $\mathcal G$ of direct isometries
$g$ with $\rho(g)\ge2$ is finite.* (The proof does not use
general position, so in fact (d) applies to every $P$, but the library states
finiteness only in general position.)

*(d) If the set $\mathcal G$ is finite, then*
$$Q(P)=\sum_{k=0}^{\lfloor\log_2n\rfloor}\
\sum_{\substack{g\in\mathcal G\\2^k\le\rho(g)<2^{k+1}}}\rho(g)(\rho(g)-1).$$

*(e) For every $n$ there is a set of $n$ points in general position.*

This is the reduction from distances to isometries on which Elekes and
Sharir [ES11] and Guth and Katz [GK15] build. The theorem of Guth and Katz,
$D\ge cn/\log n$ for every planar set, is a much deeper result and is *not*
formalized here. Part (b) gives only $D\ge(n-1)^2/(3n)$, and only in general
position. Its proof is short: no four points are on a circle, so each $p$ has
at most three points of $P$ at distance $r$. Part (e) uses points on a
parabola. The definition of general position in the formal text is copied from
the Formal Conjectures project [FC].

Part (c) uses the following fact, which is standard.

**Proposition 6.2.** *Let $a\ne b$ and $|a-b|=|c-d|$ in the plane. At most two
isometries $g$ satisfy $g(a)=c$ and $g(b)=d$.*

The proof uses the Mazur–Ulam theorem from Mathlib to reduce to linear
isometries.

## 6.2. Lines in space

Elekes and Sharir [ES11] assign to a pair $p,q$ of plane points a curve in
$\mathbb R^3$ that represents the rotations taking $p$ to $q$. In the
coordinates of Guth and Katz [GK15, Proposition 2.7] this curve is a line. Up
to the sign of $t$ it is
$$\ell_{p,q}=\left\{\left(\tfrac{p+q}2+\tfrac t2J(q-p),\,t\right):
t\in\mathbb R\right\}\subset\mathbb R^3,\qquad J(x,y)=(-y,x).$$

**Proposition 6.3.** *(a) If $|p-p'|=|q-q'|$, then $\ell_{p,q}$ and
$\ell_{p',q'}$ meet or are parallel.
(b) Let $g$ be a map of the plane that preserves distances. A set of pairs of
the form $(p,g(p))$ whose lines are pairwise skew has at most one element.*

The library also contains the linear algebra that goes with this. For a real
$2\times2$ matrix $A$ and $p\in\mathbb R^2$,
$|Ap|^2-|p|^2=p^{\mathsf T}(A^{\mathsf T}A-I)p$. If this vanishes for all
$p$, then $A^{\mathsf T}A=I$, and conversely. A linear functional on a space
of dimension three has a kernel of dimension at least two. The determinant of
$a_1-2w$ and $a_2-2w$ is an affine function of $w\in\mathbb R^2$.

## 6.3. Unit distances and an ordering

**Proposition 6.4.** *Let $p_1,\dots,p_n\in\mathbb R^2$, and suppose that for
each $i$ at most $k$ indices $j>i$ have $d(p_i,p_j)=1$. Then at most $nk$
pairs $i<j$ have $d(p_i,p_j)=1$.*

In the Lean statement the points are in the product type `ℝ × ℝ`, on which
Mathlib's distance is the maximum metric
$d(p,q)=\max(|p_x-q_x|,|p_y-q_y|)$ and not the Euclidean one. The argument
counts pairs by their smaller index and does not depend on the metric, but
the formal statement is for the maximum metric.

# 7. Projections of minimal bisector energy

For $a\ne b$ in the plane let $\beta(a,b)$ be the perpendicular bisector of
the segment $ab$. The *bisector energy* of $P$, introduced by Lund, Sheffer
and de Zeeuw [LSZ15, LSZ16], is
$$\mathcal E(P)=\left|\{(a,b,c,e)\in P^4:a\ne b,\ c\ne e,\
\beta(a,b)=\beta(c,e)\}\right|.$$
We also use the number $\mathcal R(P)$ of $(a,b,c,e)\in P^4$ with $a\ne b$,
$c\ne e$, $|a-b|=|c-e|$ and $a-b\ne\pm(c-e)$. These are the congruent pairs
that are not related by a translation or a half-turn.

**Proposition 7.1.** *Every $n$-point planar set $P$ has
$\mathcal E(P)\ge2n(n-1)$. If different unordered pairs of points of $P$ have
different perpendicular bisectors, then $\mathcal E(P)=2n(n-1)$.*

Lund, Sheffer and de Zeeuw state the second part, with its proof, in
[LSZ15, footnote 1]. The first part is the same count: the quadruples
$(a,b,a,b)$, $(a,b,b,a)$, $(b,a,a,b)$ and $(b,a,b,a)$ are always present.

**Theorem 7.2.** *Let $G\subset\mathbb R^d$ be a set of $n$ points, no three
collinear. There is a linear map $T:\mathbb R^d\to\mathbb R^2$ such that*

1. *$T$ is injective on $G$;*
2. *$\mathcal E(T(G))=2n(n-1)$, the minimum over all planar sets of $n$
   points;*
3. *$T(G)$ is in general position;*
4. *$\mathcal R(T(G))=0$;*
5. *for $a,b,c,e\in G$, $|T(a)-T(b)|=|T(c)-T(e)|$ holds exactly when
   $a-b=\pm(c-e)$. So the number of distinct nonzero distances in $T(G)$ is
   the number of classes $\{v,-v\}$ of nonzero differences in $G$.*

The hypothesis holds for every finite subset of a sphere, and the library
states this case separately. In the Lean source the theorem is called the
*Near Enemy Theorem*.

**Proof route.** Identify $T$ with its two rows $T_1,T_2\in\mathbb R^d$. Each
condition excludes the zero set of finitely many polynomials in the $2d$
entries of $T$. If none of these polynomials is identically zero, their
product is not zero either, and any $T$ outside its zero set works. We show
the main case. Suppose $\{a,b\}\ne\{c,e\}$ and $T(a),T(b)$ has the same
bisector as $T(c),T(e)$. Put $v=a-b$ and $m=a+b-c-e$. Then $T(v)$ and
$T(c-e)$ are parallel, and $T(m)$ is orthogonal to $T(v)$, that is,
$$\langle T_1,m\rangle\langle T_1,v\rangle
+\langle T_2,m\rangle\langle T_2,v\rangle=0 .$$
If the left side is identically zero in $T$, then $m=0$ since $v\ne0$. If also
$\det(T(v),T(c-e))$ is identically zero, then $v$ and $c-e$ are parallel. Two
segments with the same midpoint and parallel directions lie on one line. So
$a,b,c,e$ are collinear, and since $\{a,b\}\ne\{c,e\}$ at least three of them
are distinct, which contradicts the hypothesis. Hence one of the two polynomials is not
identically zero. For item 5, with $v=a-b$ and $w=c-e$,
$$|T(v)|^2-|T(w)|^2=\sum_{k=1}^2
\langle T_k,v-w\rangle\langle T_k,v+w\rangle,$$
which is identically zero only if $w=\pm v$. Item 4 follows from item 5.
General position of the image needs two more families of polynomials, one for
collinear triples and one for concyclic quadruples, and the library proves
that none of them is identically zero.

**What is known.** Most ingredients of Theorem 7.2 are in the literature.
Erdős, Füredi, Pach and Ruzsa [EFPR93, proof of Theorem 3.1] project a
subset of a lattice sphere to a plane so that the map is injective, the
image is in general position, and equal differences give equal distances.
Solymosi and Tao [ST12, §5.1] describe the general method of generic
projection. Proposition 7.1 is discussed above, and the
value $2n(n-1)$ is attained by any set in general position,
because two different segments with a common perpendicular bisector have their
four ends on a circle or on a line. Item 4 is weaker
than the property that all distances between pairs of points of the set are
different. Sets with that property are called distance Sidon sets and have
been studied; see [CFR26]. In the sources we searched we found no earlier
statement that includes item 4, or that combines the bisector energy with the
other conclusions for one map.
The theorem gives no new bound for distinct distances: item 5 only transfers
the count from $G$ to $T(G)$.

# 8. Distinct distances on a curve: a conditional result

Pach and de Zeeuw [PdZ17, Theorem 1.1] proved that $n$ points on a plane
algebraic curve of degree $d$ that contains no line and no circle determine at
least $c_dn^{4/3}$ distinct distances. The library derives the case of an
irreducible curve from three statements in their paper: Lemma 3.4, Corollary
2.4 and Lemma 3.6.

Let $C_1,C_2$ be irreducible plane curves of degree at most $d$, let
$S_1\subset C_1$ and $S_2\subset C_2$ be finite sets with $m$ and $n$ points,
and suppose that the normalizing conditions [PdZ17, Assumption 3.1] hold and
that the curves are not parallel lines, orthogonal lines or concentric
circles. For $p,p'\in S_1$ let
$$C_{p,p'}=\{(q,q')\in C_2\times C_2:|p-q|=|p'-q'|\}\subset\mathbb R^4 .$$
Let $\Gamma$ be the family of these $m^2$ curves, indexed and counted by the
pairs $(p,p')$, and let
$\Pi=S_2\times S_2$, a set of $n^2$ points in $\mathbb R^4$. The hypotheses
are as follows.

- **(H1)** [PdZ17, Lemma 3.4]. With $L=2d^2+1$, there are partitions
  $\Pi=\Pi_0\cup\dots\cup\Pi_L$ and $\Gamma=\Gamma_0\cup\dots\cup\Gamma_L$
  with $|\Gamma_0|\le4dm$ and $|\Pi_0|\le4dn$ such that, for
  $\alpha,\beta\ge1$, two curves in $\Gamma_\beta$ that differ as point sets
  meet in at most $16d^4$ points, and two different points of $\Pi_\alpha$ lie on at most
  $16d^4$ common curves of $\Gamma$.
- **(H2)** [PdZ17, Corollary 2.4, applied in Lemma 3.5]. For each $M$ there
  is a constant $A=A(d,M)$ such that the following holds for
  $\Pi'\subseteq\Pi$ and $\Gamma'\subseteq\Gamma$. If two
  curves in $\Gamma'$ that differ as point sets meet in at most $M$ points, and two different points of
  $\Pi'$ lie on at most $M$ common curves in $\Gamma'$, then the number of
  incidences between $\Pi'$ and $\Gamma'$ is at most
  $A\max\{|\Pi'|^{2/3}|\Gamma'|^{2/3},|\Pi'|,|\Gamma'|\}$.
- **(H3)** [PdZ17, Lemma 3.6, with an unspecified constant]. There is
  $K=K(d)$ such that a subfamily of at most $4dm$ curves has at most $Kmn$
  incidences with $\Pi$, and a subset of at most $4dn$ points of $\Pi$ has at
  most $Kmn$ incidences with $\Gamma$.

Two of these differ slightly from the published statements. Corollary 2.4 is
about a set of curves, while (H2) allows curves with different indices to
coincide and counts them separately. (H2) follows from Corollary 2.4 with a
larger constant: if a curve occurs more than $M$ times, then at most one
point of $\Pi'$ lies on it, so such curves contribute at most $|\Gamma'|$
incidences, and the other curves cost at most a factor $M$. Lemma 3.6 is about
the exceptional sets $\Gamma_0$ and $\Pi_0$, while (H3) is about all sets of
the same size. The published proof uses only the size.

**Theorem 8.1.** *Assume that (H1), (H2) and (H3) hold for all $d$ and all
such $C_1,C_2,S_1,S_2$. Then for every $d$ there is a constant $C$ such that
every set of $n\ge2$ points on an irreducible plane curve of degree at most
$d$ that is not a line or a circle determines $D$ distinct distances with
$n^4\le CD^3$.*

What Lean checks is this implication. The library contains no proof of (H1),
(H2) or (H3), so it does not contain a proof of the theorem of Pach and
de Zeeuw. The formal part is the step from the three statements to a bound
$O_d((mn)^{4/3})$ on the number of incidences when $m$ and $n$ differ by at
most a factor of two, the Cauchy–Schwarz argument that turns this into a bound for the
distances between $S_1$ and $S_2$, and the splitting of a point set on one
curve into two parts. The published theorem also covers reducible curves. That
extension is not formalized.

# 9. Incomplete parts

The build reports nine declarations that contain `sorry`. No result in
Sections 2 to 8 depends on any of them.

| Area | Declarations with `sorry` | Missing content |
|:------------|:--------------------------------------------|:------------------|
| Crossing lemma | `exists_twoSidedPartition_of_arc`, `union_collarPlus_collarMinus`, `vertexSubsetAveraging_bound` | An arc across a simply connected region cuts it in two; one case at an interior vertex of a polygonal arc; an averaging inequality that no other proof uses |
| Szemerédi–Trotter theorem | `straightLineCanonicalComponentResidualMapPlanarityOfARR` | A straight-line drawing without crossings gives a planar combinatorial map |
| Components of curves | `componentCount_le_totalDegree`, `lineCircle_components_meet_finite`, `exists_genuine_component_rich` | A step toward general curves in Section 8, for point sets with few points on each line and circle |
| Cayley distance system | `equalDistanceSystem_empty_of_ge_17`, `equalDistanceSystem_empty_of_small` | See below |

Some statements are defined in the library without any proof, and no `sorry`
marks them. Apart from (H1), (H2) and (H3), these are Theorem 2.2 (the
Milnor–Thom bound), Corollary 2.4 and Lemmas 2.5 and 2.6 of [PdZ17], and the
statement that $Q(P)=o(n^3)$ for sets in general position, which is a target
and not a theorem from the literature. No result in this paper uses them as
if they were proved.

The first two rows belong to a development of the crossing lemma for
multigraphs of Pach and Tóth [PT20] and of the incidence theorem of Pach and
Sharir [PS98]. It is the largest part of the library, about 47,000 lines, and
it contains many complete lemmas on plane arcs, on drawings, and on inserting
edges into combinatorial maps. Its main theorems are not proved. The main
obstruction is the passage from topology to combinatorics, namely the proof
that a crossing-free drawing has $V-E+F=2$.

The last row is about the system of equations for points
$(x_i,y_i)\in\mathbb C^2$, $i\in\mathbb Z_n$, in which
$(x_i-x_j)^2+(y_i-y_j)^2$ depends only on $i+j$ for $i\ne j$, with
$(x_0,y_0)=(0,0)$ and $(x_1,y_1)=(1,0)$. The library states that there is no
solution for odd $n\ge7$, but this is not proved in Lean and we do not claim
it here. One step toward it is proved. For
$f:\mathbb Z_n\to\mathbb C$ let
$\hat f(r)=\sum_jf(j)e^{-2\pi ijr/n}$, where the $i$ in the exponent is the
imaginary unit.

**Proposition 9.1.** *Let $n$ be odd and let $z,w,g:\mathbb Z_n\to\mathbb C$
satisfy $(z_i-z_j)(w_i-w_j)=g(i+j)$ for all $i\ne j$. Then for all
$r,s\in\mathbb Z_n$*
$$n[s=0]\,\widehat{zw}(r)+n[r=0]\,\widehat{zw}(s)
-\hat z(r)\hat w(s)-\hat z(s)\hat w(r)
=n[r=s]\,\hat g(r)-\hat g\!\left(\tfrac{r+s}2\right),$$
*where $[\,\cdot\,]$ is $1$ if the condition holds and $0$ otherwise, and
$zw$ is the pointwise product.*

# 10. Other lemmas

**Convexity.** Let $K$ be a convex set in a real normed space. The
intersection of $K$ with a line is empty or connected, and in the parameter of the
line it is an interval. If $K$ is strictly convex, no three distinct
points of $K$ on its boundary are collinear. If $K$ is a closed convex set in a plane, and
$b$ is strictly between $a$ and $c$ with $a,b,c$ on the boundary of $K$, then
the segment $ac$ is in the boundary. If three vertices of a convex polygon
are collinear and their line contains no other vertex, they are consecutive in
the cyclic order.

**Matrices.** For a commutative ring the library defines the invertible
diagonal matrix of a vector of units and the matrix
$u(t)=\begin{pmatrix}1&t\\0&1\end{pmatrix}$ in $GL_2$, and proves
$u(s)u(t)=u(s+t)$, $u(t)^{-1}=u(-t)$, $\det u(t)=1$, and the formulas for
the row operations. The two definitions and the first identities are due to
Bryan Wang.

# 11. Checking the results

The commands `./lake-build.sh` and `./scripts/check-axioms.sh` in the
repository build the library and print the axioms of 65 declarations, which
include the results of Sections 2 to 7. We ran both at the commit named in
Section 1. The build succeeded, and each of the 65 declarations depends only
on the three axioms named there. We checked Theorem 8.1 and Proposition 9.1
separately, with the same result.

A proof checker does not decide whether a formal statement says what its
author intends. For this purpose 53 of the results are restated in files that
import only Mathlib, one file for each of nine groups, at
`comparator/<Group>/Challenge.lean`. All definitions of the library are
expanded there. A reader who wants to know what these 53 results say needs to read
only these files. The tool `comparator` [Cmp] checks that each restated theorem has the
same statement as the one proved from the library, that its proof uses only the
permitted axioms, and that the Lean kernel accepts it.
We ran it on a local machine for all nine groups, and it accepted each of them.
In each run the proofs were also accepted by the independent kernel `nanoda`.
The tool normally runs the build in a sandbox. We ran it without one, because
the sandbox is not available on macOS.
The 53 do not include Theorem 8.1, Proposition 9.1, the bijection in
Section 4.2 or the matrix identities in Section 10.

# 12. Use of AI models

The Lean code was written by AI systems under the direction of the author,
mainly Claude (Anthropic) in Claude Code and OpenAI models in Codex. The file
`formalization.yaml` in the repository records the usage up to June 2026. The
text of this paper was drafted with Claude (model Claude Opus 5.6) from the
Lean statements.

In June 2026 we also tried models with open weights on the incomplete
development of Section 9. They ran in the agent tool OpenCode.
DeepSeek-V4-Pro ran on a remote service, and the others on a local machine
with the MLX server.

| Model | Outcome |
|:------------------------------|:------------------------------------------------------|
| DeepSeek-V4-Pro | Partly useful on combinatorial lemmas. It failed on the plane geometry, where it gave a degenerate construction (see below) and reported lemmas as missing from Mathlib that are there |
| Qwen3.6-35B-A3B, 8 bit | Read files and searched without starting on a proof; made no edit |
| Gemma 4 26B-A4B, 4 bit | Repeated one file search many times; made no edit |
| DeepSeek-Prover-V2-7B, 4 bit | Asked to fill missing proofs, it repeated one string; made no edit |
| Gemma 4 12B, 4 bit | Not tested: the server did not support the architecture |
| DeepSeek-V4-Flash, 4 bit | Not tested: the download was incomplete, and the server did not support the architecture |

This was an informal trial with a few sessions, not a benchmark. The local
server ran at its default temperature of zero, which we think was the main
cause of the repetition, so the outcomes do not measure what these models can
do. DeepSeek-Prover-V2 is also built to prove one given statement and not to
act as an agent. In a separate test in that mode, with the prompt format from
its documentation, it proved three of five test goals.

Two of the failures show why a successful build is not enough.

- In the separate test, DeepSeek-Prover-V2 replaced a goal $a-1\le b$ by
  $a-1=b$ and proved that. The file compiled. We then changed the test so that
  only the proof returned by the model is used, under the original statement.
  A changed statement then no longer compiles.
- DeepSeek-V4-Pro had to choose a point in the plane for each dart of a
  drawing. It proved an existence statement that did not mention the dart, so
  the chosen point was the same for every dart, and a later step that needed
  different regions could not be proved. The file compiled here too. The error
  was found by reading the statement.

**Acknowledgements.** The library uses code by Kyle Miller and Rida Hamadani,
by the authors of the Formal Conjectures project, and by Bryan Wang, as stated
in Sections 4, 6 and 10.

# Appendix. Names of the Lean declarations

| Result | Declaration |
|:--------------------|:------------------------------------------------------------|
| Theorem 2.1 | `Finset.balog_szemeredi_gowers_asymmetric_explicit` |
| Section 2, unspecified constants | `Finset.balog_szemeredi_gowers_asymmetric`, `Finset.balog_szemeredi_gowers_symmetric` |
| Lemma 2.2 | `Finset.energy_to_popular_graph` |
| Section 2, progressions | `threeAPFree_of_forall_not_collinear` |
| Theorem 3.1 | `IsoscelesCounting.iCount_le_of_convexIndep_circumscribed` |
| Theorem 4.1 | `CombinatorialMap.eulerCharacteristic_le_two` |
| Theorem 4.2 | `CombinatorialMap.card_edge_le_three_card_vertex_sub_six` |
| Theorem 4.3 | `planar_multigraph_edge_bound` |
| Theorem 4.4 | `CombinatorialMap.dual_connected_iff`, `CombinatorialMap.dual_isPlanar_iff` |
| Proposition 4.5 | `SimpleGraph.IsTree.exists_leaf_insertion_order`, `SimpleGraph.connected_induce_take_of_leaf_insertion_parent`, `SimpleGraph.Connected.apply_eq_of_forall_adj` |
| Section 4.2, bijection | `SimpleGraph.IsTree.parentEdgeEquiv` |
| Theorem 5.1 | `PachDeZeeuw.Algebraic.bezout` |
| Proposition 5.2 | `PachDeZeeuw.Algebraic.zeroCurry_nonvertical_pair_intersection_bound` |
| Section 5, second case | `PachDeZeeuw.Algebraic.coeffline_nonvertical_pair_intersection_bound` |
| Theorem 6.1(a) | `Esgk.energy_lower_bound_of_few_distances` |
| Theorem 6.1(b) | `Esgk.orderedMultiplicity_le_three_mul`, `Esgk.distanceEnergy_le_three_mul_cube`, `Esgk.numDistances_ge_of_ceiling` |
| Theorem 6.1(c) | `Esgk.elekes_sharir_guth_katz_decomposition` |
| Theorem 6.1(d) | `Esgk.distanceEnergy_eq_sum_energyAtLevel` |
| Theorem 6.1(e) | `Esgk.gp_config_nonempty` |
| Proposition 6.2 | `EuclideanGeometry.twoPoint_isometry_set_finite`, `EuclideanGeometry.twoPoint_isometry_ncard_le_two` |
| Proposition 6.3 | `ElekesSharir.intersect_or_parallel_of_dist2_eq`, `ElekesSharir.atMostOneLine_of_skewRuling_isometryGraph` |
| Section 6.2, linear algebra | `ElekesSharir.quadraticPart_eq`, `ElekesSharir.quadraticPart_vanishes_iff`, `ElekesSharir.finrank_ker_ge_two_of_finrank_eq_three`, `ElekesSharir.twoPinnedDet_affine` |
| Proposition 6.4 | `unitPairIndexFinset_card_le_mul_of_forward_neighbor_card_le` |
| Proposition 7.1 | `NearEnemy.two_mul_pairCount_le_bisectorEnergy`, `NearEnemy.bisectorEnergy_eq_of_bisectorInjective` |
| Theorem 7.2 | `NearEnemy.nearEnemy_noThreeCollinear_exists_bisectorEnergy_minimal_image_generalPosition_distanceTransport` |
| Section 7, spheres | `NearEnemy.nearEnemy_sphereSlice_exists_bisectorEnergy_minimal_image_generalPosition_distanceTransport` |
| (H1), (H2), (H3) | `PachDeZeeuw.Lemma34PartitionStatement`, `PachDeZeeuw.Lemma35AuxIncidenceStatement`, `PachDeZeeuw.Lemma36MinorIncidenceStatement` |
| Theorem 8.1 | `IncidenceAssembly.irreducibleCurve_distinctDistances_of_sectionThreeInputs` |
| Proposition 9.1 | `CayleyDesigns.dft_reduction` |
| Section 10, convexity | `convex_line_intersection_isPreconnected`, `convex_line_slice_ordConnected`, `strictlyConvex_boundary_no_three_collinear`, `chord_in_frontier_of_collinear_boundary_triple`, `SimpleConvexPolygon.collinear_vertices_cyclicInterval` |
| Section 10, matrices | `Matrix.GeneralLinearGroup.diagonal`, `Matrix.GeneralLinearGroup.GL2.unipotent`, `Matrix.GeneralLinearGroup.GL2.unipotent_mul` |

# References

- [BS94] A. Balog, E. Szemerédi, A statistical theorem of set addition,
  Combinatorica 14 (1994), 263–268. doi:10.1007/BF01212974.
- [CFR26] F. C. Clemen, J. Führer, O. Roche-Newton, Geometric Sidon problems,
  preprint (2026). arXiv:2606.05841.
- [Cmp] Lean FRO, comparator, software.
  <https://github.com/leanprover/comparator>.
- [Duf08] J.-F. Dufourd, Discrete Jordan curve theorem: a proof formalized in
  Coq with hypermaps, in: STACS 2008, 253–264. arXiv:0802.2853.
- [Dum06] A. Dumitrescu, On distinct distances from a vertex of a convex
  polygon, Discrete Comput. Geom. 36 (2006), no. 4, 503–509.
  doi:10.1007/s00454-006-1262-y.
- [EFPR93] P. Erdős, Z. Füredi, J. Pach, I. Z. Ruzsa, The grid revisited,
  Discrete Math. 111 (1993), no. 1–3, 189–196.
  doi:10.1016/0012-365X(93)90155-M.
- [ES11] G. Elekes, M. Sharir, Incidences in three dimensions and distinct
  distances in the plane, Combin. Probab. Comput. 20 (2011), no. 4, 571–608.
  doi:10.1017/S0963548311000137.
- [FC] The Formal Conjectures Authors, Formal Conjectures, software.
  <https://github.com/google-deepmind/formal-conjectures>.
- [FS11] J. Fox, B. Sudakov, Dependent random choice, Random Structures
  Algorithms 38 (2011), 68–99. doi:10.1002/rsa.20344. arXiv:0909.3271.
- [GK15] L. Guth, N. H. Katz, On the Erdős distinct distances problem in the
  plane, Ann. of Math. (2) 181 (2015), no. 1, 155–190.
  doi:10.4007/annals.2015.181.1.2.
- [Gow98] W. T. Gowers, A new proof of Szemerédi's theorem for arithmetic
  progressions of length four, Geom. Funct. Anal. 8 (1998), 529–551.
  doi:10.1007/s000390050065.
- [KBE23] A. Koutsoukou-Argyraki, M. Bakšys, C. Edmonds, A formalisation of
  the Balog–Szemerédi–Gowers theorem in Isabelle/HOL, in: Proceedings of the
  12th ACM SIGPLAN International Conference on Certified Programs and Proofs
  (CPP 2023), ACM (2023), 225–238. doi:10.1145/3573105.3575680.
- [LSZ15] B. Lund, A. Sheffer, F. de Zeeuw, Bisector energy and few distinct
  distances, in: 31st International Symposium on Computational Geometry
  (SoCG 2015), LIPIcs 34 (2015), 537–552. doi:10.4230/LIPIcs.SOCG.2015.537.
- [LSZ16] B. Lund, A. Sheffer, F. de Zeeuw, Bisector energy and few distinct
  distances, Discrete Comput. Geom. 56 (2016), no. 2, 337–356.
  doi:10.1007/s00454-016-9783-5. arXiv:1411.6868.
- [LZ04] S. K. Lando, A. K. Zvonkin, Graphs on Surfaces and Their
  Applications, Encyclopaedia of Mathematical Sciences 141, Springer (2004).
  doi:10.1007/978-3-540-38361-1.
- [mC20] The mathlib Community, The Lean mathematical library, in:
  Proceedings of the 9th ACM SIGPLAN International Conference on Certified
  Programs and Proofs (CPP 2020), ACM (2020), 367–381.
  doi:10.1145/3372885.3373824.
- [MH24] K. Miller, R. Hamadani, Combinatorial maps and planar graphs,
  Mathlib pull request 16074 (opened 2024, closed 2026).
  <https://github.com/leanprover-community/mathlib4/pull/16074>.
- [MU21] L. de Moura, S. Ullrich, The Lean 4 theorem prover and programming
  language, in: Automated Deduction – CADE 28, Lecture Notes in Comput. Sci.
  12699, Springer (2021), 625–635. doi:10.1007/978-3-030-79876-5_37.
- [NPPZ13] G. Nivasch, J. Pach, R. Pinchasi, S. Zerbib, The number of distinct
  distances from a vertex of a convex polygon, J. Comput. Geom. 4 (2013),
  no. 1, 1–12. doi:10.20382/jocg.v4i1a1.
- [PdZ17] J. Pach, F. de Zeeuw, Distinct distances on algebraic curves in the
  plane, Combin. Probab. Comput. 26 (2017), no. 1, 99–117.
  doi:10.1017/S0963548316000225. arXiv:1308.0177.
- [PS98] J. Pach, M. Sharir, On the number of incidences between points and
  curves, Combin. Probab. Comput. 7 (1998), no. 1, 121–127.
  doi:10.1017/S0963548397003192.
- [PT20] J. Pach, G. Tóth, A crossing lemma for multigraphs, Discrete Comput.
  Geom. 63 (2020), 918–933. doi:10.1007/s00454-018-00052-z.
- [Repo] A. McKenna, lean-formalizations, software, Apache License 2.0.
  <https://github.com/mysticflounder/lean-formalizations>.
- [ST12] J. Solymosi, T. Tao, An incidence theorem in higher dimensions,
  Discrete Comput. Geom. 48 (2012), no. 2, 255–280.
  doi:10.1007/s00454-012-9420-x. arXiv:1103.2926.
- [TV06] T. Tao, V. H. Vu, Additive Combinatorics, Cambridge Studies in
  Advanced Mathematics 105, Cambridge University Press (2006).
