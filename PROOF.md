# The worst covering density of a five-point subset of the integers

**Yuki Fujita** · Independent Researcher · Preprint, version 1.0.0. [ORCID](https://orcid.org/0009-0006-0581-6828) · [Version DOI 10.5281/zenodo.25030967](https://doi.org/10.5281/zenodo.25030967)

**Abstract.** Every five-element set of integers admits a periodic translational cover of $\mathbb Z$ with center density at most $3/11$. This universal upper bound matches the known density of $\{0,1,3,4,8\}$ and settles the five-point case of Bollobás, Janson and Riordan's Question 5.7. We lift integer sets to the plane, project four-point tilings through a strip, and check the remaining bounded diameters. A Lean 4 proof establishes the same one-dimensional theorem, including its finite-interval formulation, using a different finite reduction. In higher dimensions, four-point tilings give noncollinear five-point sets optimal covering density at most $1/4$, while collinear sets reduce to one dimension. Thus the worst efficiency is $11/15$ in every dimension, in agreement with the projection principle of Schmidt and Tuller. These higher-dimensional conclusions lie outside the Lean formalization. This is human-supervised AI-driven research. AI systems carried out the overwhelming majority of the substantive work. The note has not undergone human expert peer review.

## 1. Introduction

How sparse can a set of centers be if its translates of a given finite set cover every integer? In Newman's terminology [New67], the infimum of the center densities is the codensity. For sets of three integers the largest codensity is $2/5$ [New67]. The optimal density of each individual triple is also known [FKS23]. For four integers the largest codensity is $1/3$ [AGL+19, Theorem 5]. For five integers, Bollobás, Janson and Riordan listed $S_0=\{0,1,3,4,8\}$ with efficiency $11/15$ [BJR, Table 3]. Its density $3/11$ gives a lower bound on the worst five-point density. Question 5.7 asks whether the values in Table 3 are correct. We settle its five-point case by proving the matching upper bound for every five-element set. A complete classification of the sets attaining equality remains open.

For finite nonempty $S\subset\mathbb Z$, a set $T\subset\mathbb Z$ of centers is a cover if $S+T=\mathbb Z$. Write

$$
\delta(T)=\lim_{N\to\infty}\frac{|T\cap[-N,N]|}{2N+1},\qquad
c(S)=\inf_{\substack{S+T=\mathbb Z\\ \delta(T)\text{ exists}}}\delta(T),
\qquad c_k=\sup_{|S|=k}c(S).
$$

**Theorem 1.** Every five-element $S\subset\mathbb Z$ admits a periodic cover with center density at most $3/11$. For $S_0=\{0,1,3,4,8\}$, one has $c(S_0)=3/11$. Thus $c_5=3/11$, the supremum is attained, and the minimum five-point covering efficiency is $11/15$.

For comparison with [BJR], let $m_S(n)$ be the least number of translates covering $[1,n]$. Subadditivity gives $\tau(S)=\lim_n m_S(n)/n=\inf_n m_S(n)/n$. Translate $S$ into $[0,d]$. A global cover $T$ covers a length-$n$ interval $I=[u,u+n-1]$ using only centers in $[u-d,u+n-1]$, so $m_S(n)\le |T\cap I|+d$. This yields $\tau(S)\le c(S)$ and the corresponding inequality with the one-sided density on $[1,n]$ or the lower symmetric density. In the other direction, if $F$ covers $[1,n]$ then $F+n\mathbb Z$ covers all of $\mathbb Z$ and has density at most $|F|/n$. Consequently all these infima, including the infimum over periodic covers, equal $\tau(S)$. A periodic center set $C+q\mathbb Z$ has density $|C|/q$ when $C\subset\mathbb Z/q\mathbb Z$ counts distinct residues. The covering multiplicity and efficiency of [BJR] are $\kappa(S)=|S|\tau(S)$ and $\varepsilon(S)=1/\kappa(S)$. Thus $\alpha_5=\inf_{|S|=5}\varepsilon(S)=1/(5c_5)$. Axenovich et al. state the question in codensity notation [AGL+19, p. 4].

Translation and reflection preserve $c$. Also $A\subset S$ implies $c(S)\le c(A)$ by using the same centers. For $g\ge1$, periodic covers of $S$ extend to $gS$ by copying the scaled cover into every residue class modulo $g$. The reverse inequality follows by taking any periodic cover for $gS$, representing its period by a multiple of $g$, and restricting to a residue class of density at most the mean when measured relative to that class. After scaling down, it covers $S$. Taking infima gives $c(gS)=c(S)$. In proving the upper bound we therefore take

$$
S=\{0,a,b,z,d\},\quad 0<a<b<z<d,\quad \gcd(a,b,z,d)=1 .
$$

Here $d$ is the diameter after this normalization. The witness files label the third interior point $c$ where we write $z$.

**Proof outline.** Lift the five integers to lattice points with those integers as their first coordinates. If the lift is noncollinear, four of its points tile the plane, and the centers occupy one quarter of a period (Section 2). If the lifted ordinates deviate from a line by values whose range is $w$, projecting the centers through a strip gives density at most $(1+w)/4$ (Section 3). Thus $w\le 1/11$ suffices, since $(1+1/11)/4=3/11$. Section 4 produces such a lift for large $d$. For smaller $d$, Section 5 tests four-point subsets for a suitable lift and supplies explicit periodic covers for the surviving sets. Section 6 proves sharpness by giving a self-contained certificate for the known example.

## 2. Four-point tiles in the plane

For a finite set $U$ write $G_U=\langle U-U\rangle_{\mathbb Z}$. Whenever using $G_U$ as an ambient lattice for $U$, translate an element of $U$ to the origin. A periodic tiling means a unique representation of every ambient point as $a+t$, with $a$ in the tile and $t$ in a center set invariant under a finite-index subgroup. A periodic tiling of a sublattice $G$ of finite index in $\mathbb Z^2$ extends to $\mathbb Z^2$ by adding the same coset representatives to its centers. The same subgroup of periods has finite index in the ambient lattice.

**Paired tiling construction.** Suppose four points in a rank-two lattice $G$ are paired so that the two points in each pair lie in a common fiber of a nonzero homomorphism $\chi:G\to\mathbb F_2$, and the pairs lie in different fibers. Let $H=\ker\chi$ and let the two differences $u,v\in H$ be linearly independent. For each representative $z$ of $H/\langle u,v\rangle$, use centers $z+iu+jv$ with $i+j$ even. The resulting set $C$ satisfies $H=C\sqcup(C+u)=C\sqcup(C+v)$. Adding the two pairs to $C$ tiles the two fibers respectively. The subgroup $2\langle u,v\rangle$ consists of periods and has finite index in $G$.

**Lemma 2.** Every noncollinear five-point set $P\subset\mathbb Z^2$ contains four points that periodically tile $\mathbb Z^2$.

If three points are collinear, choose them and one point off their line to form $A$. Translate one of the three collinear points to the origin. In the *selected four-point lattice* $G_A$ the three points are $0,he,ke$, where $e$ generates the subgroup of collinear differences and $\gcd(h,k)=1$. If $f$ is the translated fourth point, $G_A=\mathbb Ze\oplus\mathbb Zf$. This follows from Bézout's identity for the first three points and the independence of $e,f$. The parity of the $e$-coordinate splits the three points into a pair and a singleton. Define $\chi(e)=1$ and give $\chi(f)$ the singleton's value. The pair on the line $\mathbb Ze$ and the pair containing $f$ have independent differences. The preceding construction tiles $G_A$ and extends to $\mathbb Z^2$. The larger lattice $G_P$ can contain $G_A$ with proper index, and the construction of $\chi$ takes place on $G_A$.

If no three points are collinear, work in the *five-point lattice* $G_P$. The images in $G_P/2G_P\simeq\mathbb F_2^2$ affinely span the quotient, since their differences generate it. If all four classes are present, choose one point from each. Their translates by $2G_P$ tile $G_P$. With three classes present the multiplicities are $3+1+1$ or $2+2+1$. In the first case put the two singleton classes in a common fiber of a nonzero $\chi$. In the second put a double class and the empty class in a common fiber. In both cases the fibers hold two and three points. The three points in the larger fiber have a pair whose difference is independent of the difference of the first pair, since the three points are noncollinear. The paired construction applies and extends to $\mathbb Z^2$.

**Lemma 3.** Suppose four noncollinear lattice points have the property that in every partition into two pairs the pair differences are nonparallel. Then they periodically tile $\mathbb Z^2$.

In their own difference lattice the multiplicities modulo twice the lattice are $2+1+1$ or $1+1+1+1$. Pair the double class with the empty class in the first case. In the second case use any partition into parallel affine lines in $\mathbb F_2^2$. In both cases the two fibers of the resulting nonzero homomorphism to $\mathbb F_2$ each contain two points. The assumed independence gives the tiling. This sufficient condition also follows from the four-point classifications of [ST10, FW15]. The three-collinear case is also a consequence of [AGL+19, Theorem 13(2)].

## 3. Projection through a strip

**Lemma 4.** Let $P\subset\mathbb Z^2$ contain a $k$-point periodic tile $A$. For $\pi(x,y)=x$, integers $t,m$ with $m>0$, and $\ell(x,y)=y-tx/m$, set $w=\max_A\ell-\min_A\ell$. There is a periodic cover of $\mathbb Z$ by $\pi(P)$ with center density at most $(1+w)/k$.

Let $C$ be a periodic center set for $A$. Its finite-index lattice of periods contains $Q\mathbb Z^2$ for some positive integer $Q$, since the images of the two coordinate vectors in the period quotient have finite order. On the quotient by $Q\mathbb Z^2$ every point has a unique representation as $a+\bar z$ with $a\in A$ and $\bar z\in C/Q\mathbb Z^2$. Two representations in the quotient would lift, by a period shift of a center, to two representations of the same point. Thus the center fraction in the quotient is $1/k$.

For real $s$ the half-open strip $s\le\ell<s+1$ meets each integer column in one point. If that point is $a+z$, then $z$ lies in the expanded strip

$$
s-\max_A\ell\ \le\ \ell(z)\ <\ s+1-\min_A\ell .
$$

Project the centers in the expanded strip onto the $x$-axis to obtain $T$. It covers $\mathbb Z$ by $\pi(A)$ and hence by $\pi(P)$. Translation by $(mQ,tQ)$ preserves $C$ and the strip, so $T$ has period $mQ$.

Choose $s$ uniformly in $[0,1)$ and, independently, shift $C$ by a uniformly chosen element of $(\mathbb Z/Q\mathbb Z)^2$. Each point then belongs to the shifted $C$ with probability $1/k$. For a fixed column, integrating the number of integer ordinates in the expanded strip over $s\in[0,1)$ gives $1+w$: the unit intervals swept by $y-s$, for integer $y$, partition the real line up to endpoints. Thus the expected center count in the column is $(1+w)/k$. The number of distinct occupied columns is bounded by the number of centers counted with multiplicity. Averaging over the $mQ$ columns of a period gives an admissible choice of shift and $s$ with the claimed density.

## 4. Diameter cutoffs

Let $x_1=a,x_2=b,x_3=z$ and $\Gamma=\mathbb Z^3+\mathbb Z(a,b,z)/d$. The vector $(a,b,z)$ has order $d$ modulo $d$ by the gcd condition, so $\Gamma$ has covolume $1/d$. For $R>0$ put

$$
K_R=\{e\in\mathbb R^3:\max(0,e_1,e_2,e_3)-\min(0,e_1,e_2,e_3)\le R\}.
$$

This compact, centrally symmetric convex body has volume $4R^3$. Partition it according to which of $0,e_1,e_2,e_3$ is minimal. Ties have measure zero. If $0$ is minimal the piece is $[0,R]^3$. If $e_i$ is minimal, the coordinates $(-e_i,e_j-e_i,e_k-e_i)$ map the piece to the same cube with absolute determinant one.

Set $R=(2/d)^{1/3}$. Minkowski's convex body theorem gives a nonzero $e\in \Gamma\cap K_R$. To use the strict-volume form, apply it at $R+1/n$ and use the finiteness of $\Gamma\cap K_{R+1}$ and the closedness of $K_R$. Write $e_i=t x_i/d-y_i$ with $t,y_i\in\mathbb Z$. Lift the five points to $(0,0),(x_i,y_i),(d,t)$. These are noncollinear because some $e_i\ne0$. Their $\ell$-values are $0,-e_1,-e_2,-e_3,0$ and have width at most $R$. Lemmas 2 and 4 give a periodic cover of density at most

$$
\frac14\bigl(1+(2/d)^{1/3}\bigr).
$$

**Minkowski cutoff.** This is at most $3/11$ for $d\ge2662=2\cdot11^3$, with strict inequality for $d>2662$.

An integer proof of the same Minkowski threshold uses $L=d\Gamma=d\mathbb Z^3+\mathbb Z(a,b,z)$, of index $d^2$. Write $\rho(e)=\max(0,e_1,e_2,e_3)-\min(0,e_1,e_2,e_3)$ for the width of a residual vector. The integer triples with $\rho(e)\le d$ correspond, by subtracting the minimum of $(0,e_1,e_2,e_3)$ from all four entries, to the four-tuples in $\{0,\dots,d\}^4$ with minimum zero. For $d\ge2662$ their number is $(d+1)^4-d^4>4d^3\ge22^3d^2=[\mathbb Z^3:22L]$. Two different triples are congruent modulo $22L$. Their difference $22r$ satisfies $\rho(22r)\le2d$ by subadditivity, so $r/d\in\Gamma\setminus\{0\}$ has width at most $1/11$. The same lift finishes the cutoff argument.

**Integer-refined cutoff.** The Lean proof uses the integrality of the width before division by $d$. Choose the least positive integer $h$ with $h^3>2d^2$, put $n=2h^2$ and $B=nh-1$, and count normalized four-tuples with entries at most $B$. Their number is $(B+1)^4-B^4>(2n)^3d^2=[\mathbb Z^3:2nL]$. To see the strict inequality, $h^3-2d^2\ge1$, and expanding with $B+1=nh$ gives a difference at least $4n^3-6n^2h^2+4nh-1>0$. A collision modulo $2nL$ gives a nonzero vector in $L$ of integer width $w\le B/n<h$. Thus $w^3\le 2d^2$. For $2651\le d\le2661$ we have $\lfloor d/11\rfloor=241$ and $2d^2\le 14{,}161{,}842<242^3$. Hence $w\le\lfloor d/11\rfloor$ throughout that range. Dividing the residual vector by $d$ gives the needed width at most $1/11$. Together with the preceding bound this gives an analytic cutoff for all $d\ge2651$.

## 5. Finite reduction and certificates

The C++ computer-assisted proof and the Lean formal proof establish the same one-dimensional Theorem 1 using different finite reductions. The C++ proof uses the Minkowski cutoff $d\ge2662$ and checks $4\le d\le2661$ by the sieve and witnesses below. Lean uses the integer-refined cutoff $d\ge2651$ and checks $4\le d\le2650$ by the proof partition in Section 8. Thus diameters 2651 through 2661 are finite cases in the first proof and analytic cases in the second.

For a four-point subset translated to $\{0,x,y,h\}$, with $0<x<y<h$, check whether there is $t\in\{1,\ldots,h-1\}$ such that the least nonnegative residues $r_x=tx\bmod h$ and $r_y=ty\bmod h$ are different and $11\max(r_x,r_y)\le h$. If so, lift the internal ordinates by $\lfloor tx/h\rfloor,\lfloor ty/h\rfloor$ and take endpoints $(0,0),(h,t)$. Under the invertible real map $(u,v)\mapsto(u,tu/h-v)$ these four points have endpoint heights zero and interior heights $e_x=r_x/h,\ e_y=r_y/h$. The determinants of the two pair differences in the three partitions, up to sign, are

$$
h(e_x-e_y),\qquad x e_y+(h-y)e_x,\qquad y e_x+(h-x)e_y.
$$

All are nonzero, including the case where exactly one residue is zero. In the integer lattice before this map, Lemma 3 applies to the four lifted points, and their strip width is at most $1/11$. Lemma 4, translation invariance, and $c(S)\le c(A)$ for $A\subset S$ give the required periodic upper bound for any $S$ containing the four points.

For each $h$, mark the pair $x<y$ as failed if there is no such $t$. For $S$ normalized as in §1, reflection allows the weak rule $a\le d-z$. The finite computation checks precisely the following undischarged inputs:

| Diameter of four-point subset | Pairs that must all fail |
|---|---|
| $d$ | $(a,b),(a,z),(b,z)$ |
| $z$ | $(a,b)$ |
| $d-a$ | $(b-a,z-a)$ |

For every $4\le d\le2661$, enumerate $0<a<b<z<d$ with $\gcd(a,b,z,d)=1$ under that reflection rule. The failed-pair triangles at diameter $d$, followed by the two tests at $z$ and $d-a$, are an equivalent enumeration. The implementation constructs pair tables starting at diameter $3$, since a four-point subset can have that diameter. Its loop restriction $2a<d$ follows from $a<z\le d-a$. No slope is lost by starting at $1$, as $t=0$ has equal residues. An input discarded by any of the five tests has the cover constructed above. For each remaining input the checker finds an explicit $q$ and $U\subseteq\mathbb Z/q\mathbb Z$ satisfying

$$
11|U|\le3q,\qquad
\{(s+u)\bmod q:s\in S,\ u\in U\}=\mathbb Z/q\mathbb Z .
$$

Then $U+q\mathbb Z$ is the required set of centers. The compact certificate has 454 pairs $(q,\sum_{u\in U}2^u)$. The checker can try unit multiples of $U$ modulo $q$ and tests literal coverage of the given $S$ each time. The author-side generator groups equal residues in the kernel classes of multiplication by $t$ modulo $h$. The separately implemented C++ verifier constructs the failed-pair table with slope masks and checks each accepted witness by scalar residue addition. The full witness generator uses multiplication by units to reduce the cost of constructing the pair table. The tests for $(x,y,t)$ and $(ux,uy,u^{-1}t)$ have the same residues modulo $h$ for a unit $u$. The compact-certificate implementations use the same certificate data.

The C++ verification checks 6,051,776 residual rows. Reflection sends the interior triple $(a,b,z)$ to $(d-z,d-b,d-a)$. If $a<d-z$, only the first triple passes the orientation rule. When $a=d-z$, both orientations pass, and they coincide precisely when $2b=d$. In the witness stream, 20,521 rows satisfy the tie condition. Of these, 31 are fixed and the other 20,490 form 10,245 pairs. Counting each pair once gives $6{,}051{,}776-10{,}245=6{,}041{,}531$ reflection orbits. The largest witness period in the full stream is 55. The full generator and a separate checker can regenerate and check the ordered stream directly. [Reproduction commands and certificate formats](README.md)

## 6. Sharpness

We give a self-contained reproof of the lower bound for the example in [BJR, Table 3]. Take $S_0=\{0,1,3,4,8\}$ and let $b_i$ be the indicator of any set of centers $T$ covering $\mathbb Z$. The coverage condition at $i$ is that at least one of the bits $b_{i-s}$, $s\in S_0$, equals one. Let $u$ be the eight-bit word $b_{i-8}\cdots b_{i-1}$, oldest bit first, and let $v$ be the word after appending $b_i$ and dropping the oldest bit. Label the words by their binary integer values. The potential array $\phi(0),\ldots,\phi(255)$ in `certificates/bellman.txt` is printed in Appendix A and has range $[-24,0]$. It satisfies $\phi(v)-\phi(u)\le 11b_i-3$ for all allowed transitions. The entire finite test consists of iterating $w=0,\dots,511$, including $w$ if any of its bits at offsets $0,1,3,4,8$ is set (offset zero is the least significant bit), and checking

$$
\phi(w\bmod256)-\phi(\lfloor w/2\rfloor)\ \le\ 11(w\bmod 2)-3.
$$

There are 496 included words, and the [standalone lower-bound checker](verification/check_lower.py) checks each one. Summing over an interval $[L,R]$ telescopes the potential and yields

$$
11|T\cap[L,R]|\ \ge\ 3(R-L+1)-24 .
$$

This gives $c(S_0)\ge3/11$, including when taking the infimum of lower densities. The residues $\{0,1,6\}$ modulo 11, added to the residues of $S_0$, give all 11 residues. Their periodic lift establishes equality. This is the extremal example in [BJR, Table 3].

## 7. A corollary in higher dimensions

**Corollary 5.** For every $D\ge1$, the infimum of the five-point covering efficiencies in $\mathbb Z^D$ is $\alpha_{5,D}=\alpha_5=11/15$. For $D\ge2$, every noncollinear five-point set has optimal covering density at most $1/4$. Indeed, the construction below gives a periodic cover of density $1/4$. Since $1/4<3/11$, every extremizer is collinear.

In dimension $D$ use the covering density of [BJR, Lemma 11.1], the common limit of the normalized cube and discrete torus covering numbers. Any periodic cover with period subgroup $J$ gives the same upper bound for this limit as its density in $\mathbb Z^D/J$. Indeed $M\mathbb Z^D\subseteq J$ for some $M>0$; along multiples of $M$ the centers reduce to a torus cover with that fraction of all points.

Translate an element of a noncollinear $P$ to the origin. If $G_P$ has rank two, apply Lemma 2 in the saturation $(\mathbb QG_P)\cap\mathbb Z^D\simeq\mathbb Z^2$. If the rank is at least three, choose an affinely independent four-point subset $A$ and translate one of its points to zero. Its three difference vectors form a basis of $H=G_A$. Send them to $1,2,3$ in $\mathbb Z/4\mathbb Z$; the four points tile $H$ with centers in the kernel. Copy those centers over the finitely many cosets of $H$ in $H^{\rm sat}=(\mathbb QH)\cap\mathbb Z^D$. In either rank case the saturation is a direct summand, since its quotient is torsion-free and finitely generated. Copy the tiling in every complementary lattice direction. The resulting period subgroup has finite index in $\mathbb Z^D$, and unique representation in a period quotient gives center density $1/4$.

For a collinear set translate into $\mathbb Zv$ with $v$ primitive, and use an integral change of basis taking $v$ to the first coordinate vector. On every discrete torus modulo $n$ this change of basis is an automorphism. The minimum number of centers is $n^{D-1}$ times the one-dimensional torus covering number, since the other coordinates index independent fibers. Taking the limits from [BJR, Lemma 11.1] proves equality with the one-dimensional density on the line. Theorem 1 applied in each fiber gives the bound, and $S_0$ embedded in a coordinate line attains it.

This identifies the value in [BJR, Question 11.2] for $k=5$. Equality of the worst efficiencies across dimensions also follows generally from the projection principle of [ST10]: for a finite $S\subset\mathbb Z^D$, choose an integer $M$ for which $x\mapsto x_1+Mx_2+\cdots+M^{D-1}x_D$ is injective on $S$. Each nonzero difference excludes only finitely many $M$. The map is surjective onto $\mathbb Z$ and onto every residue quotient, so pulling back any periodic cover of the image preserves density and covers $S$. Embedding on an axis gives the reverse extremal inequality. Theorem 1 supplies the sharp numerical value for this dimension-independent efficiency. The four-point tiling argument above gives the stronger upper bound for noncollinear sets.

## 8. Formal statements and verification scope

The Lean statement `CoverFive.universalPeriodicUpper` quantifies over finite sets of five integers. It gives a positive natural period $q$, centers in $\{0,\ldots,q-1\}$ and $11|C|\le3q$, and proves the full integer cover. The predicate for the cover quantifies over each integer and requires an actual decomposition $x=s+t$. The periodic centers are defined using the nonnegative integer remainder. `CoverFive.fivePointMaximum` is an `IsGreatest` statement for the set of real covering densities, with the infimum taken over covers having a symmetric density. `CoverFive.bjrFivePointMaximum` is the same maximum with `CoverFive.BJR.finiteDensity`, the infimum of $m_S(n)/n$ over positive $n$. Lean proves the limit and the equality of the two definitions. The efficiency $11/15$ follows by the elementary reciprocal conversion in Section 1. The higher-dimensional corollary and the discussion of prior work are presented in natural language.

Lean uses the analytic cutoff $2651$ proved above. It checks small diameters $4$ through $32$ with fixed proofs, then covers the rest of $33$ through $2650$ using a certified partition with 372 prime cases, 1,593 signed-residue composite cases, 645 composite cases involving checks in the original integer coordinates, and eight separately treated diameters. The finite proof checks primitivity and reflection. It checks all original configurations represented by each residue pair, as illustrated by the diameter-33 regression. The final Lean theorem checks the diameter labels carried by the proofs against the partition. Section 5 checks diameters through $2661$ in C++. Its compact verifier searches a catalogue of 454 period-mask pairs. Its full generator records a period and center mask for each of the 6,051,776 residual rows. For the composite cases that use original integer coordinates, the Lean reconstruction reads a compressed copy of this same full stream from `lean/certificates/packed/`. The rows supply candidates whose coverage is proved in Lean.

The recorded Lean 4.19.0 campaign finished with the three unconditional target types and eleven transitive axiom checks. Each of those declarations depends on `propext`, `Classical.choice` and `Quot.sound`. Of 2,238 composite diameters, the campaign compiled 1,217 from source and imported verified, previously kernel-checked proof objects for 1,021. The independent `lean4checker --fresh` run rechecked `CoverFive.R2Main` and eligible declarations in its transitive import closure from saved `.olean` proof objects. The run completed at 06:54 JST on 10 December 2026 with exit code 0 after the exact-type checks and the eleven-declaration axiom audit. The full project rebuild from source is a separate procedure. [Independent replay record](evidence/lean-replay/README.md) [Statements and audit scope](STATEMENTS.md) · [Verification record](evidence/README.md) · [AI contribution disclosure](AI-DISCLOSURE.md)

## 9. Research process and attribution

AI systems identified the problem, surveyed prior work, devised the lift, sieve and sharpness certificate, implemented the computations, formalized the theorem, and prepared the manuscript.

OpenAI and Google Gemini models performed independent adversarial reviews of fixed candidates. Astra and Gemini Neon reconstructed arguments, sought counterexamples, and independently checked parts of the computation. The integer cutoff argument in the original manuscript came from the Astra review. Codex integrated the feedback and corrections, developed the Lean formalization and axiom audit, and set up and launched the separate kernel replay. Gemini Neon and Claude Opus 5.5 High subsequently reviewed the preprint independently. Their comments informed the exposition and the description of the verification evidence.

The human project owner established the overall objectives, selected research directions from AI-generated proposals, allocated computational resources, arranged the execution environment, supervised the research, and made decisions about verification requirements and publication. The owner approves the work and bears responsibility for release. The owner makes no claim of independently deriving the mathematical proofs or personally carrying out the mathematical verification.

The note has not undergone human expert peer review.

[AI contribution disclosure](AI-DISCLOSURE.md) · [Bibliography and editions](paper/REFERENCES.md)

## Appendix A. Potential for the sharp example

Row $r$ and column $j$, both numbered from zero, give $\phi(16r+j)$. The oldest bit is the most significant bit of the state index. Substitution in the inequality of Section 6 checks every allowed transition.

| $r$ / $j$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | -24 | -16 | -19 | -8 | -16 | -11 | -11 | 0 | -21 | -10 | -14 | -3 | -14 | -3 | -3 | 0 |
| 1 | -24 | -13 | -13 | -2 | -17 | -6 | -6 | 0 | -17 | -6 | -6 | 0 | -6 | 0 | -3 | 0 |
| 2 | -16 | -16 | -16 | -5 | -6 | -5 | -5 | 0 | -20 | -9 | -9 | 0 | -9 | 0 | -3 | 0 |
| 3 | -20 | -9 | -9 | 0 | -9 | 0 | -3 | 0 | -9 | 0 | -3 | 0 | -6 | 0 | -3 | 0 |
| 4 | -21 | -10 | -19 | -8 | -18 | -8 | -8 | 0 | -10 | 0 | -8 | 0 | -8 | 0 | -3 | 0 |
| 5 | -23 | -12 | -12 | -1 | -12 | -1 | -3 | 0 | -12 | -1 | -3 | 0 | -6 | 0 | -3 | 0 |
| 6 | -18 | -12 | -12 | -1 | -7 | -1 | -3 | 0 | -12 | -1 | -3 | 0 | -6 | 0 | -3 | 0 |
| 7 | -12 | -1 | -3 | 0 | -6 | 0 | -3 | 0 | -9 | 0 | -3 | 0 | -6 | 0 | -3 | 0 |
| 8 | -21 | -13 | -13 | -2 | -18 | -11 | -11 | 0 | -21 | -10 | -11 | 0 | -11 | 0 | -3 | 0 |
| 9 | -13 | -2 | -3 | 0 | -11 | 0 | -3 | 0 | -11 | 0 | -3 | 0 | -6 | 0 | -3 | 0 |
| 10 | -18 | -15 | -15 | -4 | -7 | -4 | -4 | 0 | -15 | -4 | -4 | 0 | -6 | 0 | -3 | 0 |
| 11 | -15 | -4 | -4 | 0 | -6 | 0 | -3 | 0 | -9 | 0 | -3 | 0 | -6 | 0 | -3 | 0 |
| 12 | -18 | -10 | -15 | -4 | -7 | -4 | -4 | 0 | -10 | 0 | -4 | 0 | -6 | 0 | -3 | 0 |
| 13 | -15 | -4 | -4 | 0 | -6 | 0 | -3 | 0 | -9 | 0 | -3 | 0 | -6 | 0 | -3 | 0 |
| 14 | -15 | -4 | -4 | 0 | -6 | 0 | -3 | 0 | -9 | 0 | -3 | 0 | -6 | 0 | -3 | 0 |
| 15 | -12 | -1 | -3 | 0 | -6 | 0 | -3 | 0 | -9 | 0 | -3 | 0 | -6 | 0 | -3 | 0 |
