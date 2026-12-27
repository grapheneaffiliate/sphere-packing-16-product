# Product packings and lattices with a 6-frame in dimension 16

## A. Verified formal statements

The declarations use the namespace `PhaseSix`. See the [proof](PROOF.md) for the exact normalization and the derivation.

| Declaration | Hypotheses | Conclusion |
|---|---|---|
| [product_cardinality](lean/ProductMaximum.lean) | Wrapped squared distance at least 24 between distinct words. A Cartesian product of binary and ternary residues with sizes powers of two and three, respectively. | Maximum 104,976 words |
| [product_density](lean/ProductMaximum.lean) | The associated periodic lift with unit balls and separation at least two. | Maximum $\pi^8/(16\cdot 8!)$ |
| [max_lattice_density and min_lattice_covolume](lean/ProductMaximum.lean) | An additive subgroup between the two grids with the same separation. | Maximum density as above, minimum covolume 16 |
| [six_frame](lean/SixFrame.lean) | Separation at least two, sixteen mutually orthogonal vectors of squared length six in the subgroup and integral pairings with the frame. | Upper bound in the original orientation |
| [framed_maximum](lean/IntegralMaximum.lean) | Integral inner products for the full group and a 6-frame, with separation at least two. | Maximum density attained |

The ternary and binary codes may be nonlinear. The proof uses [projection](lean/ProjectCRT.lean) and [positivity](lean/SplitGram.lean) for fixed pairs in a factor. The nine [integer tables](tables) cover all larger pairs of power sizes. For each profile the proof verifies a negative upper bound for every permitted shape, including the diagonal. The upper estimate does not require a specified cutoff on the other distances.

Two restrictions enter separately. Arbitrary correlations between the residues prevent the independent selection of pairs in each factor. The power restrictions allow the nine tables to cover all larger sizes. For example, $16\cdot 6562>104976$, but the pair $(16,6562)$ dominates none of the excluded profiles. This arithmetic comparison does not produce a code.

The [equality construction](lean/SharpGrid.lean) uses a four-dimensional binary code and an eight-dimensional ternary code. [Independent enumeration](frames.py) tests all $2^4 3^8=104976$ differences from zero. Closure under subtraction reduces all distinct pairs to nonzero differences. The formal proof uses an integer congruence argument. It does not depend on the enumerator.

## B. Verification inputs

The product statement assumes the separation, the product condition and the two power restrictions. The lattice statements derive the requisite code structure from their own geometric hypotheses. No unverified optimization result enters the proofs. All certificate data are supplied in the source and their correspondence to the Lean calculations is tested. Lean rechecks the inequalities directly. The theorem uses [Mathlib and its pinned dependencies](lean/lake-manifest.json) and the Lean kernel. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The run requires each reported declaration and every expected rejection. The [manifest](SHA256SUMS) covers the remaining source files.

## C. Open questions

Neither the unrestricted packing problem nor the unrestricted lattice problem is resolved by these results. The example attains the same density as Barnes–Wall. The proof requires no isometry classification of the examples or of all maximizers.
