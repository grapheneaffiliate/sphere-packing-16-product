# Product packings and lattices with a 6-frame in dimension 16

## Statement

Work in $\mathbb R^{16}$ with unit balls and centers at distance at least two. Density is the upper limit, as $R$ tends to infinity, of the occupied volume inside the ball of radius $R$ about the origin divided by its volume. In each of the following classes the **maximum density** is

$$
\Delta_*=\frac{\pi^8}{16\cdot 8!}.
$$

1. **Product packings.** The centers are $(A+6\mathbb Z^{16})/\sqrt6$. The image of $A\subseteq(\mathbb Z/6\mathbb Z)^{16}$ by reduction modulo two and three is a Cartesian product $U\times C$, where $|U|=2^i$ and $|C|=3^j$ for integers $0\le i,j\le16$. The codes need not be linear. The largest possible $|A|$ is $104976$.
2. **Intermediate groups.** An additive subgroup $L$ satisfies $\sqrt6\,\mathbb Z^{16}\subseteq L\subseteq \mathbb Z^{16}/\sqrt6$. These groups are full lattices. The **minimum covolume is 16**.
3. **Integral lattices with a 6-frame.** The lattice has integral inner products and contains sixteen mutually orthogonal vectors of squared norm six. No orientation is prescribed. For the upper bound, integrality against the frame vectors suffices.

One explicit lattice attains all three maxima. These conclusions leave optimality among unrestricted lattices and general packings open. No identification of the example up to isometry is required.

## Distances in the two factors

Write $G=(\mathbb Z/6\mathbb Z)^{16}$ and $A=3U+4C\bmod6$. Both inputs are recovered by reduction. Index an ordered pair by $u,x\in U$, $v,y\in C$. Denote the counts of the coordinate magnitudes $0,1,2,3$ of the difference in $G$ by $a,b,c,d$. The magnitudes are the least absolute values of representatives. Set
$$
  t=b+d,\quad w=b+c,\quad D=b+4c+9d.
$$
The first two quantities are Hamming distances in the binary and ternary inputs. $D$ is six times the minimum squared distance between lifts. Every nonzero shift by a period has squared length at least 6. Hence separation is exactly $D\ge24$ off the diagonal.

## A projection forced by separation

Write $m=|U|, n=|C|$. We consider nonempty factors. Holding one factor fixed shows that each positive $t$ is at least 3 and each positive $w$ is at least 6. Fix $v,y$ with $w\le8$. If two distinct binary words agree off the support of $v-y$, then $d=0$ and $b=t\ge3$. Thus $D=4w-3t\le23$, a contradiction. Projection to the complement of that support is injective. This gives $m\le 2^{16-w}$. These are precisely the extra restrictions in `permittedProduct`.

## A weighted sum over all ordered pairs

For a proposed pair of sizes, evaluate the following five terms on every allowed shape, **including the diagonal**. The coefficient names below are the keys in the JSON file for the proposed sizes. The first two sums vanish regardless of the coefficient signs. All remaining weights are nonnegative.

**(i)** `tw` at $w$ multiplied by $1-m\,1_{t=0}$.

**(ii)** `wt` at $t$ multiplied by $1-n\,1_{w=0}$.

**(iii)** A nonnegative linear combination of the full frequency-orbit sums of the group. The `full` indices start at zero for the 969 shapes in descending lexicographic order. For frequency shape $\alpha$ the term is the coefficient of $z^\alpha$ in
$$
 \prod_{h=0}^3\left(\sum_{j=0}^3 M_{hj}z_j\right)^{n_h},\qquad
 M=\begin{pmatrix}
 1&2&2&1\\1&1&-1&-1\\1&-1&-1&1\\1&-2&2&-1
 \end{pmatrix},\qquad (n_h)=(a,b,c,d).
$$

**(iv)** The `binary` terms indexed by $w,i,j$, each a nonnegative coefficient times $K^{(2)}_i(b;w)K^{(2)}_j(d;16-w)$.

**(v)** The `ternary` terms indexed by $t,i,j$, each a nonnegative coefficient times $K^{(3)}_i(b;t)K^{(3)}_j(c;16-t)$.

Here $K^{(q)}_i(x;s)=[z^i](1-z)^x(1+(q-1)z)^{s-x}$. The first sum vanishes for each fixed $v,y$ as there are exactly $m$ choices with $u=x$ out of $m^2$. The second vanishes for each fixed $u,x$ by counting the $n$ ternary diagonal pairs.

For the third, $M_{hj}$ sums the six-letter group characters with frequency magnitude $j$ at difference of magnitude $h$. Summing one character over the ordered pairs gives the squared modulus of its sum over $A$. For the fourth, fix the **actual** $v,y$, with change set $S$. On each coordinate the sum of all nonconstant binary characters is $1$ for equal letters and $-1$ otherwise. The product of the two Krawtchouk coefficients sums the characters supported at exactly $i$ coordinates in $S$ and $j$ outside. Summing over $u,x$ again gives a sum of squares. For the fifth, fix the actual $u,x$, with their change set $T$. The two nonconstant ternary characters sum to $2$ on an equal coordinate and $-1$ on a different one. Group by $i$ coordinates in $T$ and $j$ outside. Summing over $v,y$ gives nonnegativity. The independence of the two inputs matters for these fixed-pair sums.

The Lean proof uses sums of squares for integer-weighted kernels and a signed-digit construction with base $2^{152}$. The coefficient bounds are proved in `weight_ok` and in the extraction lemmas. The independent `exact.py` works in the ring with $z^2=z-1$ for sixth roots, forms the coefficient arrays as integers and multiplies one-variable polynomials for the split terms. The two computations agree on strict negativity for every admissible shape of each of the following profiles.

| Binary size | Ternary size | Shapes | Largest summand |
|---:|---:|---:|---:|
|1|177147|580|−9999998516544|
|2|59049|580|−9999999994182|
|8|19683|580|−9999830939374|
|32|6561|580|−9999562163936|
|64|2187|580|−9999865395552|
|256|729|580|−9999990189416|
|512|243|513|−9999995869894|
|2048|81|381|−9999999454612|
|4096|1|381|−1|

Summation over the nonempty set of ordered pairs yields a strictly negative total, contradicting nonnegativity. Each profile is therefore impossible. If both sizes dominate a forbidden profile, take independent subsets of exactly those sizes and retain separation. The 289 exponent pairs $0\le i,j\le16$ cover all power sizes. In every case with $2^i3^j>104976$ the pair dominates one of the profiles.

## From subgroups to Euclidean volume

A subgroup $H$ of $G$ contains $3x+4y$ for all $x,y\in H$, so its two projections can be chosen independently. The finite subgroup order theorem gives the two power sizes. A group $L$ between the indicated grids is the full lift of its residue subgroup because it contains all periods. Subtraction of offsets differs from the offset of a difference by a period. This checks both closure and the converse construction.

For these periodic packings the fundamental cell has volume $6^8$. With $|A|$ centers per cell and interior-disjoint balls, the occupied density is $|A|\pi^8/(6^8 8!)$. The volume proof below justifies the limiting statement. A separated intermediate subgroup is discrete by the separation and spans by the contained periods. Its one-center lattice expression for the density yields covolume at least 16, with equality at $|A|=104976$.

For a 6-frame $v_i$ in arbitrary orientation, $b_i=v_i/\sqrt6$ gives an orthonormal basis. The coordinates of $x$ in this basis are $\langle v_i,x\rangle/\sqrt6$. Thus integrality against the frame gives the fine inclusion and the frame gives the coarse inclusion. The isometry preserves both the covering region and the centered windows up to their images, and preserves volume. Conversely, for the constructed example every squared norm is an even integer by the lift congruence modulo 12. Polarization gives integral inner products. The 16 period vectors are an actual 6-frame.

## Equality example on the grid

The script `frames.py` starts with the six-frame construction supplied by Tempest. It produces integer rows and takes their spans modulo two and modulo three by exact row reduction. Call these codes $C_2,C_3$. It checks their dimensions, 4 and 8, and the distinctness of every element generated by all possible coefficient vectors. It maps $u\in C_2,v\in C_3$ to $3u+4v\bmod 6$ coordinatewise. This is additive and the two reductions recover the inputs, so there are exactly $2^4 3^8=104976$ distinct words. Differences of words are again words. The direct enumeration therefore checks every possible difference by testing the distance from zero. It finds one zero and all other squared distances are multiples of 12 at least 24. This establishes attainability independently of any identification of the construction with Barnes–Wall. The counts are for **wrapped** distances, before counting ties in the periodic lift.

### Direct formal check of the equality case

The proof in `FrameData` through `SharpGrid` is independent of the enumeration. In the notation of `FrameData`, $B=W-4I$ has integer entries and $BB^\top=24I$. Combine the four binary and eight ternary generators with coefficients in $\{0,1\}$ and $\{0,1,2\}$ respectively. Multiply the binary sum by 3 and the ternary sum by 4, add them, then reduce modulo 6. The two sets of pivot columns recover all twelve coefficients by reduction modulo two and modulo three. Thus this construction is injective.

Take an integer lift $x$ of a word difference. Set $a=B^\top x$. All entries of $a$ are divisible by 6 and congruent to each other modulo 12. The total sum and the four sums over coordinates whose labels have the selected bit set are divisible by 24. Direct integer tests verify the conditions for each binary generator multiplied by 3, each ternary generator multiplied by 4, and every $6e_i$. They therefore hold on the difference and after every change of the lift.

We have $\sum_j a_j^2=24\sum_i x_i^2$. If all $a_j$ are zero modulo 12, then $a_j^2\equiv12a_j\bmod288$. The total sum condition gives divisibility of the squared norm by 288. In the other case $a_j\equiv6\bmod12$, so $a_j^2\equiv36\bmod288$ and the squared norm is again divisible by 288. In the second case the norm squared is at least $16\cdot36=576$. In the first case the only way to get squared norm 288 is to have exactly two nonzero coordinates, both of absolute value 12. Their labels differ in at least one bit. The sum for that bit would be $12$ or $-12$, violating divisibility by 24.

Choose the lift with representatives $-3,-2,-1,0,1,2$. Its norm squared is exactly the wrapped squared distance. For different words the norm is positive. The argument proves that the distance is a multiple of 12 other than 12, just as required.

## Density in the periodic lift

Write $s=\sqrt6$. Every point in the periodic lift belongs to exactly one translate $w/s+s\mathbb Z^{16}$ indexed by a word $w$ in the residue set. For two different words the squared distance between any lifts is at least $D/6$, with equality when the physical coordinate differences multiplied by $s$ lie in $\{-3,-2,-1,0,1,2\}$. Different lifts of one word are at distance at least $s$. This proves the equivalence between the wrapped inequality $D\ge24$ for distinct words and separation by at least two. No other distances are excluded.

For a motif of size $N$ in this cell, let $b$ exceed the norms of its representatives. The closed unit balls centered at the motif translates whose **period vectors** lie inside radius $R-b-1$ are contained in the observation ball of radius $R$. Those meeting the observation ball have period vectors inside radius $R+b+1$. For each finite collection the occupied volume equals the number of centers times the unit ball volume. This follows by sandwiching the union between the disjoint open balls and the sum of the closed ball volumes. For either radius the count of period vectors divided by observation volume tends to $1/6^8$. Lean applies Mathlib's lattice counting theorem to $x\mapsto \|x\|^{16}$. Its unit sublevel set is the closed unit ball with boundary of volume zero. Each fixed shift $c$ in the radius contributes a factor $(1+c/R)^{16}$ tending to one. The two bounds give the actual limit $N\pi^8/(6^8\cdot8!)$, hence its limsup. The explicit attaining set proves the maximum, including existence, in the stated class.

## Verification and attribution

The `PhaseSix` namespace gives the product bounds in `product_cardinality` and `product_density`. The lattice results are `max_lattice_density` and `min_lattice_covolume`. The final theorem `framed_maximum` handles arbitrary orientation. The size assumptions matter. The pair 16 and 6562 has product greater than 104976 and dominates none of the nine excluded profiles. This comparison supplies no code of that size.

Run `python3 -IBS verify.py` from the extracted archive to check the exact arithmetic, axiom reports, negative controls and kernel replay.

Timothy McGirl used AI assistance for the proofs and exposition. Tempest supplied the product formulation, the nine sets of integer coefficients and the 6-frame construction. Codex developed the Lean proofs from separated words through the Euclidean packing and covolume statements. The project uses Mathlib. This preprint has not undergone human peer review.
