# Product packings and lattices with a 6-frame in dimension 16

**Timothy McGirl** · 27 December 2026 · Preprint 1.0.0 · Lean 4.37.1

[Paper (PDF)](https://zenodo.org/records/25693065/files/sphere-packing-16-product-v1.0.0.pdf?download=1) · [Source (ZIP)](https://zenodo.org/records/25693065/files/sphere-packing-16-product-v1.0.0.zip?download=1) · [Zenodo record](https://doi.org/10.5281/zenodo.25693065) · [GitHub release](https://github.com/grapheneaffiliate/sphere-packing-16-product/releases/tag/v1.0.0)

[Read the proof](PROOF.md) · [Formal statements](THEOREMS.md) · [Reproduce the result](#verification) · [Citation](CITATION.cff)

**The maximum occupied fraction is $\pi^8/(16\cdot 8!)$** for the three classes below. The proof uses the product structure of the residues. It requires no distance exclusions beyond the minimum separation.

## Theorem

Use unit balls in $\mathbb R^{16}$ with centers at distance at least two. In each class density means the upper limit of the fraction covered inside growing balls about zero.

| Class | Required structure | Exact result |
|---|---|---|
| [Product packings](lean/ProductMaximum.lean) | Centers $(A+6\mathbb Z^{16})/\sqrt6$ with the residue condition below | At most 104,976 words, attained |
| [Intermediate lattices](lean/ProductMaximum.lean) | $\sqrt6\,\mathbb Z^{16}\subseteq L\subseteq\mathbb Z^{16}/\sqrt6$ | Minimum covolume 16 |
| [Integral lattices with a 6-frame](lean/IntegralMaximum.lean) | Integral inner products and 16 orthogonal vectors of squared norm 6 | Maximum density attained in arbitrary orientation |

**Residue condition.** Reduce $A$ modulo two and three. Its image must be a full Cartesian product $U\times C$ of a binary code of size $2^i$ and a ternary code of size $3^j$. The codes may be nonlinear. Every intermediate lattice supplies such a product. A single explicit lattice attains all three bounds.

## How the bound works

Separation forces a binary projection to be injective for each sufficiently close pair of ternary words. Holding one pair fixed also gives nonnegative sums for the complementary code. Nine exact integer certificates exclude all larger pairs of power sizes.

| Step | Source |
|---|---|
| Separate the codes and prove injectivity | [WordCRT](lean/WordCRT.lean), [ProjectCRT](lean/ProjectCRT.lean) |
| Prove positivity with one factor fixed | [SplitColumn](lean/SplitColumn.lean), [SplitGram](lean/SplitGram.lean) |
| Exclude all larger exponent pairs | [Tables](tables), [ScanProduct](lean/ScanProduct.lean), [SizeCases](lean/SizeCases.lean) |
| Construct an attaining subgroup | [FrameData](lean/FrameData.lean), [CodeGroup](lean/CodeGroup.lean), [witness check](frames.py) |
| Prove the lattice and covolume bounds | [GroupCRT](lean/GroupCRT.lean), [CellVolume](lean/CellVolume.lean), [ProductMaximum](lean/ProductMaximum.lean) |
| Remove the choice of axes | [SixFrame](lean/SixFrame.lean), [IntegralMaximum](lean/IntegralMaximum.lean) |

## Verification

From a clean checkout or extracted archive run

```sh
python3 -IBS verify.py
```

The command checks all [source hashes](SHA256SUMS), runs the independent integer calculations and the equality construction, rebuilds the manuscript twice and compares the PDFs byte for byte. It creates a temporary project and a fresh home, obtains the nine pinned dependencies and the Mathlib cache, runs `lake build`, checks the declarations and tests invalid proofs. It then runs `leanchecker` on the project and `leanchecker --fresh` on the final module with its transitive imports. The inventory covers 46 local modules, 436 axiom reports and 27 invalid proof attempts. The log reports versions, runtime, hardware and the PDF digest.

Use Linux, Python 3.10 or later, Git, the [pinned Lean toolchain](lean/lean-toolchain) with Lake and `leanchecker`, Pandoc, TeX Live with pdfLaTeX, Latin Modern, `adjustbox` and the other packages in [paper.py](paper.py), and Poppler's `pdftotext`. The verifier needs network access and several gigabytes of temporary space outside the checkout. The Python code uses the standard library. To build a reading copy only, run `python3 -IBS paper.py ../product-packings.pdf`.

## Scope and citation

This theorem leaves the maximum density of arbitrary packings in dimension 16 open. It makes no uniqueness claim. The [theorem guide](THEOREMS.md) lists the hypotheses, the endpoints and the trust assumptions.

Timothy McGirl. *Product packings and lattices with a 6-frame in dimension 16*. Version 1.0.0, 2026. [doi.org/10.5281/zenodo.25693065](https://doi.org/10.5281/zenodo.25693065).

AI-assisted preprint. See [NOTICE](NOTICE) for contributions. All rights reserved in original material to the extent protected by law. See [LICENSE](LICENSE).
