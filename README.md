# frohman-isospectral-drums-seven-tiles

Non-Convexity of Seven-Tile Cut-and-Paste Isospectral Domains. Author: Benjamin Stanley Frohman (ORCID: 0009-0006-7068-3718). Paper: CC BY 4.0 (`frohman_isospectral_drums.tex`, PDF built from it). Lean: Apache-2.0.

## Paper vs Lean status

Domains are embedded planar polygons (tiles glue without overlap); pairs are non-congruent.

| Paper item | Lean | Status |
|---|---|---|
| Lemma 1 (corner lemma) | `Frohman.corner_lemma` | kernel-proved. Needs the vertex on the boundary (the path is a whole two-colour component with unglued ends) |
| Corollary 1 (i), (ii) | `Frohman.corollary_sum` | kernel-proved, same hypothesis |
| Proposition 1 (geometric step) | `Frohman.corner_ge_of_certified_fans` | kernel-proved, conditional on the fan data |
| Section 4 table arithmetic | `Frohman.certified_corner_bound` | kernel-proved |
| **Theorem 1** (non-congruent pairs: not convex, a corner ≥ 12π/11) | not stated | **OPEN, not kernel-proved**: needs (a) the enumeration (1407 graphs, 7 pairs, groups of order 336; computed, not formalised, not re-verified) and (b) a Lean model of tile gluing/unfolding to an embedded domain |

## Truth Gate

`Frohman/Semantics.lean` holds `formal_claim`, an independent transcription `paper_claim` of Lemma 1, Corollary 1 and Proposition 1, and `intended_correspondence : formal_claim ↔ paper_claim`. `truth-gate.lock.json` records the hashes and the paper sha256. The transcription is **pending author review**. `bash scripts/verify-lock.sh` runs the gate (also CI `truth-gate`). Regenerate the lock with `python3 scripts/make-lock.py` only with the author's approval.

No `sorry`, `admit`, `native_decide` or custom axioms. Build: `lake exe cache get && lake build`.
