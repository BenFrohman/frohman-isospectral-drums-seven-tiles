# frohman-isospectral-drums-seven-tiles

[![Lean CI](https://github.com/BenFrohman/frohman-isospectral-drums-seven-tiles/actions/workflows/lean.yml/badge.svg)](https://github.com/BenFrohman/frohman-isospectral-drums-seven-tiles/actions/workflows/lean.yml)
[![Paper PDF](https://github.com/BenFrohman/frohman-isospectral-drums-seven-tiles/actions/workflows/paper.yml/badge.svg)](https://github.com/BenFrohman/frohman-isospectral-drums-seven-tiles/actions/workflows/paper.yml)

Non-Convexity of Seven-Tile Cut-and-Paste Isospectral Domains — Frohman's Theorem.
Author: Benjamin Stanley Frohman (ORCID: [0009-0006-7068-3718](https://orcid.org/0009-0006-7068-3718))

## Contents

- `frohman_isospectral_drums.tex` — the paper. CI (`paper.yml`) builds it with `latexmk` and uploads the PDF as an artifact.
- `Frohman.lean`, `Frohman/Paper.lean`, `Frohman/Semantics.lean` — Lean 4 + Mathlib formalization of the geometric half and its semantics lock. CI (`lean.yml`) builds it, scans every project `.lean` file for `sorry` / `admit` / `native_decide` / custom axioms, and requires `#print axioms` to show only `propext`, `Classical.choice`, `Quot.sound`.

## What is proved in Lean

Domains are embedded planar polygons (tiles glue without overlap); tiles and gluing are not modelled in Lean.

- `Frohman.corner_lemma` (Lemma 1): an open convex `D ⊆ ℂ` cannot contain an open sector of opening `k·θ > π` at a boundary point.
- Corollary 1: pure forms `one_le_recipSum_of_fans_le_pi`, `exists_corner_ge_pi_div_recipSum`; domain forms `recip_sum_ge_one_of_convex`, and in `Frohman/Paper.lean` `corollary_one_convex` (θ_xy ≤ π/K_xy, π ≤ πΣ, Σ ≥ 1) and `corollary_one_corner` (Σ < 1 gives a boundary sector of opening α ≥ π/Σ, α > π).
- The §4 table values `∑ 1/K = 11/12, 5/6, 3/4` (`certified_recip_sum_values`).
- `Frohman.frohman_theorem`, a **conditional** result (the paper's Proposition 1): fan data `SevenTileCertifiedFans D` implies `D` is not convex and has a boundary corner of opening ≥ 12π/11. The hypothesis packages the §4 classification and the §3 tile-assembly fact; both are assumed, not proved.

## OPEN: Theorem 1 is not kernel-proved

Theorem 1 (for non-congruent pairs of embedded domains from seven congruent triangles, neither domain is convex and each has a corner ≥ 12π/11) is **not** formalised. It needs (a) the exhaustive enumeration (1407 graphs, 7 pairs, groups of order 336; computed, not formalised, not re-verified) and (b) a Lean model of tile gluing/unfolding to an embedded planar domain. The paper labels it accordingly.

## Truth Gate

`Frohman/Semantics.lean` holds `formal_claim`, an independent transcription `paper_claim` of Lemma 1, Corollary 1 and the conditional Proposition 1, and `intended_correspondence : formal_claim ↔ paper_claim`. `truth-gate.lock.json` records hashes and the paper sha256. The transcription was approved by the author, Frohman, Benjamin Stanley (ORCID 0009-0006-7068-3718), on 2026-12-07. `bash scripts/verify-lock.sh` runs the gate (CI workflow `truth-gate`). Regenerate the lock with `python3 scripts/make-lock.py` only with the author's approval.

Rebuild: `lake exe cache get && lake build && lake env lean scripts/Axioms.lean`

## License

- Code (Lean, scripts, workflows): Apache-2.0, see [`LICENSE`](LICENSE).
- Paper (`frohman_isospectral_drums.tex` and its PDF): CC BY 4.0, see [`LICENSE-paper`](LICENSE-paper).
- See [`NOTICE`](NOTICE).
