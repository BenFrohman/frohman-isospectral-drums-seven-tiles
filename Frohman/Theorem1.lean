/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Mathlib
import Frohman.FanCert
import Frohman.Classify.Main

/-!
# Stage 5: Theorem 1 without the hypothesis `SevenTileCertifiedFans`

* `pair_walks`: in each of the fourteen drums of the seven pairs, every largest two-colour
  component is traversed by a fan walk from an unglued side (kernel-checked);
* `hasFanWalk_iso`: fan walks are invariant under relabelling;
* `certifiedFans_of_unfolding`: for a connected, transplantable, non-isomorphic pair `D, D'`
  and any unfolding of `D` (seven congruent copies of a triangle `T`) whose unglued sides lie
  on the boundary of the domain, the domain satisfies `SevenTileCertifiedFans`;
* `theorem_one`: **Theorem 1.** Neither domain of such a pair is convex, and each has a
  boundary corner at which it contains an open sector of opening at least `12π/11`.

Hypotheses of Theorem 1 (the paper's setting, not derived here): the two drums are connected,
transplantable and not relabellings of each other; the domains are unfoldings of the drums
by one triangle (tile `i` is an isometric copy of the triangle, glued tiles are mirror images
across their common side, the domain is the interior of the union); every unglued side lies on
the boundary of the domain.  The analytic step "transplantable ⇒ isospectral" is not used.
-/

open Real

namespace Frohman.Unfold

open Frohman.Drums Frohman.Classify

/-- Both drums of a connected, transplantable, non-isomorphic pair have full fan walks. -/
theorem fan_walks {D D' : Drum} (hD : Connected D) (hD' : Connected D')
    (hT : Transplantable D D') (hne : ¬ Iso D D') : AllFanWalks D.σ ∧ AllFanWalks D'.σ := by
  obtain ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := classification hD hD' hT hne
  · exact ⟨allFanWalks_iso (IsoS.symm h1) (pair_walks k).1,
      allFanWalks_iso (IsoS.symm h2) (pair_walks k).2⟩
  · exact ⟨allFanWalks_iso (IsoS.symm h1) (pair_walks k).2,
      allFanWalks_iso (IsoS.symm h2) (pair_walks k).1⟩

/-- **`SevenTileCertifiedFans` is a theorem** for the unfolded domains of a connected,
transplantable, non-isomorphic seven-tile pair (both domains). -/
theorem certifiedFans_of_unfolding {D D' : Drum} (hD : Connected D) (hD' : Connected D')
    (hT : Transplantable D D') (hne : ¬ Iso D D') {T : Triangle}
    (U : Unfolding D T) (hU : U.BoundarySides) (U' : Unfolding D' T) (hU' : U'.BoundarySides) :
    Frohman.SevenTileCertifiedFans U.domain ∧ Frohman.SevenTileCertifiedFans U'.domain :=
  ⟨certifiedFans_of_walks U hU (fans_certified hD hD' hT hne).1 (fan_walks hD hD' hT hne).1,
    certifiedFans_of_walks U' hU' (fans_certified hD hD' hT hne).2 (fan_walks hD hD' hT hne).2⟩

/-- **Theorem 1.** Let `D, D'` be connected seven-tile drums that are transplantable and not
relabellings of each other, unfolded in the plane by seven congruent copies of one triangle
`T`, with unglued sides on the boundary.  Then neither domain is convex, and each has a
boundary corner at which it contains an open sector of opening at least `12π/11`. -/
theorem theorem_one {D D' : Drum} (hD : Connected D) (hD' : Connected D')
    (hT : Transplantable D D') (hne : ¬ Iso D D') {T : Triangle}
    (U : Unfolding D T) (hU : U.BoundarySides) (U' : Unfolding D' T) (hU' : U'.BoundarySides) :
    (¬ Convex ℝ U.domain ∧ ∃ p ∈ frontier U.domain, ∃ r > 0, ∃ φ₀ α : ℝ,
        12 * π / 11 ≤ α ∧ Frohman.openSector p r φ₀ α ⊆ U.domain) ∧
      (¬ Convex ℝ U'.domain ∧ ∃ p ∈ frontier U'.domain, ∃ r > 0, ∃ φ₀ α : ℝ,
        12 * π / 11 ≤ α ∧ Frohman.openSector p r φ₀ α ⊆ U'.domain) :=
  ⟨Frohman.frohman_theorem U.domain U.isOpen_domain
      (certifiedFans_of_unfolding hD hD' hT hne U hU U' hU').1,
    Frohman.frohman_theorem U'.domain U'.isOpen_domain
      (certifiedFans_of_unfolding hD hD' hT hne U hU U' hU').2⟩

end Frohman.Unfold
