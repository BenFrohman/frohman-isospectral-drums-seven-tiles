# frohman-isospectral-drums-seven-tiles

[![Lean CI](https://github.com/BenFrohman/frohman-isospectral-drums-seven-tiles/actions/workflows/lean.yml/badge.svg)](https://github.com/BenFrohman/frohman-isospectral-drums-seven-tiles/actions/workflows/lean.yml)
[![Paper PDF](https://github.com/BenFrohman/frohman-isospectral-drums-seven-tiles/actions/workflows/paper.yml/badge.svg)](https://github.com/BenFrohman/frohman-isospectral-drums-seven-tiles/actions/workflows/paper.yml)

Non-Convexity of Seven-Tile Cut-and-Paste Isospectral Domains — Frohman's Theorem.
Author: Benjamin Stanley Frohman (ORCID: [0009-0006-7068-3718](https://orcid.org/0009-0006-7068-3718))

## Contents

- `frohman_isospectral_drums.tex` — the paper. CI (`paper.yml`) builds it with `latexmk` and uploads the PDF as an artifact.
- `Frohman.lean`, `Frohman/Paper.lean`, `Frohman/Semantics.lean`, `Frohman/Drums.lean`, `Frohman/Classify/`, `Frohman/Unfold.lean`, `Frohman/Sector.lean`, `Frohman/FanWalk.lean`, `Frohman/FanCert.lean`, `Frohman/Theorem1.lean` — Lean 4 + Mathlib formalization (Lemma 1, Corollary 1, Proposition 1, Theorem 1) and its semantics lock. CI (`lean.yml`) builds it, scans every project `.lean` file for `sorry` / `admit` / `native_decide` / custom axioms, and requires `#print axioms` to show only `propext`, `Classical.choice`, `Quot.sound`.

## What is proved in Lean

- **Lemma 1, Corollary 1, Proposition 1** (proved for a general open `D ⊆ ℂ`, no tile model needed):
  - `Frohman.corner_lemma` (Lemma 1): an open convex `D ⊆ ℂ` cannot contain an open sector of opening `k·θ > π` at a boundary point.
  - Corollary 1: pure forms `one_le_recipSum_of_fans_le_pi`, `exists_corner_ge_pi_div_recipSum`; domain forms `recip_sum_ge_one_of_convex`, and in `Frohman/Paper.lean` `corollary_one_convex` (θ_xy ≤ π/K_xy, π ≤ πΣ, Σ ≥ 1) and `corollary_one_corner` (Σ < 1 gives a boundary sector of opening α ≥ π/Σ, α > π).
  - The §4 table values `∑ 1/K = 11/12, 5/6, 3/4` (`certified_recip_sum_values`).
  - `Frohman.frohman_theorem` (Proposition 1) is **conditional** for a general `D`: fan data `SevenTileCertifiedFans D` implies that `D` is not convex and has a boundary corner of opening ≥ 12π/11. It stays conditional because it is stated for an arbitrary open set; for a `D` that is not an unfolding of a seven-tile drum there is no reason for it to carry such fans.
- **Tiles and gluing are modelled in Lean**: seven-tile drums as triples of involutions (`Frohman/Drums.lean`), the kernel-checked 1,407-graph classification of connected transplantable pairs (`Frohman/Classify/`), the planar unfolding by isometries of one triangle (`Frohman/Unfold.lean`), the plane-geometry and sector lemmas (`Frohman/Sector.lean`, `Frohman/FanWalk.lean`, including `corner_of_walk`), and the fan-walk certificates for the fourteen drums (`Frohman/FanCert.lean`, `pair_walks`).

## Theorem 1 is kernel-proved (modulo the unfolding and the boundary-side hypothesis)

`Frohman.Unfold.theorem_one` (`Frohman/Theorem1.lean`): let `D`, `D'` be connected seven-tile drums that are transplantable and not relabellings of each other, unfolded in the plane with one triangle `T` (each tile an isometric copy of `T`, glued tiles mirror images across their common side, the domain the interior of the union), with every unglued side on the boundary of the domain (`Unfolding.BoundarySides`). Then neither domain is convex, and each contains, at a boundary point, an open sector of opening at least 12π/11. This is Theorem 1 of the paper (Part A).

The proof combines the classification (`Classify.classification`), the fan-walk certificates (`pair_walks`) and the sector lemma (`corner_of_walk`): `Frohman.Unfold.certifiedFans_of_unfolding` proves `SevenTileCertifiedFans` for both unfolded domains, without assuming it, and `frohman_theorem` then applies. The embeddedness (`Embedded`, non-overlap of tiles) is not needed.

Not proved in Lean: the analytic step "transplantable ⇒ isospectral" is classical (Bérard; Buser–Conway–Doyle–Semmler) and is cited, not formalised; Theorem 1 is stated for transplantable pairs. Whether the unfolding of a given pair for a given triangle satisfies the unfolding and boundary-side hypotheses is not checked. The Part B counts remain paper-only. This result does **not** answer Kac's question whether any pair of non-congruent convex planar domains can be isospectral; it closes one combinatorial route (seven-tile cut-and-paste) to a convex pair.

## Truth Gate

`Frohman/Semantics.lean` holds `formal_claim`, an independent transcription `paper_claim` of Lemma 1, Corollary 1, the conditional Proposition 1 and Theorem 1, and `intended_correspondence : formal_claim ↔ paper_claim`. `truth-gate.lock.json` records hashes and the paper sha256.

- Part A (first three conjuncts: Definitions 1–2, Lemma 1, Corollary 1, Proposition 1): approved by the author, Frohman, Benjamin Stanley (ORCID 0009-0006-7068-3718), on 2026-12-07.
- Theorem 1 (fourth conjunct): **APPROVED** by the author, Benjamin Stanley Frohman ("I approve", 2026-12-09 23:29 CT, a threaded reply to the request to approve the Theorem 1 wording).

Rebuild: `lake exe cache get && lake build && lake env lean scripts/Axioms.lean`

## License

- Code (Lean, scripts, workflows): Apache-2.0, see [`LICENSE`](LICENSE).
- Paper (`frohman_isospectral_drums.tex` and its PDF): CC BY 4.0, see [`LICENSE-paper`](LICENSE-paper).
- See [`NOTICE`](NOTICE).
