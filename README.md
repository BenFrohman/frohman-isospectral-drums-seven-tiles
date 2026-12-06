# frohman-isospectral-drums-seven-tiles

[![Lean CI](https://github.com/BenFrohman/frohman-isospectral-drums-seven-tiles/actions/workflows/lean.yml/badge.svg)](https://github.com/BenFrohman/frohman-isospectral-drums-seven-tiles/actions/workflows/lean.yml)
[![Paper PDF](https://github.com/BenFrohman/frohman-isospectral-drums-seven-tiles/actions/workflows/paper.yml/badge.svg)](https://github.com/BenFrohman/frohman-isospectral-drums-seven-tiles/actions/workflows/paper.yml)

Non-Convexity of Seven-Tile Cut-and-Paste Isospectral Domains — Frohman's Theorem.
Author: Benjamin Stanley Frohman (ORCID: [0009-0006-7068-3718](https://orcid.org/0009-0006-7068-3718))

## Contents

- `frohman_isospectral_drums.tex` — the paper. CI (`paper.yml`) builds it with `latexmk` and uploads the PDF as an artifact.
- `Frohman.lean` — Lean 4 + Mathlib formalization of the geometric half. CI (`lean.yml`) builds it, scans every project `.lean` file for `sorry` / `admit` / `native_decide` / custom axioms, and requires `#print axioms` to show only `propext`, `Classical.choice`, `Quot.sound`.

## What is proved in Lean

- `Frohman.corner_lemma` (Lemma 1): an open convex `D ⊆ ℂ` cannot contain an open sector of opening `k·θ > π` at a boundary point.
- Corollary 1 in both forms (`recip_sum_ge_one_of_convex`, `exists_corner_ge_pi_div_recipSum`).
- The §4 table values `∑ 1/K = 11/12, 5/6, 3/4` (`certified_recip_sum_values`).
- `Frohman.frohman_theorem` (Theorem 1), **conditional** on the explicit hypothesis `SevenTileCertifiedFans D`: the §4 exhaustive classification (fan lengths are a permutation of `(3,3,4)`, `(3,4,4)` or `(4,4,4)`) and the §3 tile-assembly fact that a path of `k` tiles fills an open sector of opening `k·θ` at a boundary vertex. These inputs are assumed, not proved, in Lean.

Rebuild: `lake exe cache get && lake build && lake env lean scripts/Axioms.lean`

## License

- Code (Lean, scripts, workflows): Apache-2.0, see [`LICENSE`](LICENSE).
- Paper (`frohman_isospectral_drums.tex` and its PDF): CC BY 4.0, see [`LICENSE-paper`](LICENSE-paper).
- See [`NOTICE`](NOTICE).
