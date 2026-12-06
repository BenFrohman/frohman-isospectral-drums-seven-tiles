/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Frohman

/-!
# Domain forms of Corollary 1 (ported on top of `Frohman.lean`)

`Frohman.lean` proves `corner_lemma`, the pure forms of Corollary 1 and the conditional
`frohman_theorem`.  This file adds the two statements of paper Corollary 1 in domain form
that `Frohman.lean` does not state:

* `corollary_one_convex`: for convex `D` with fan data, `θ_xy ≤ π / K_xy` for each pair,
  `π ≤ π * ∑ 1/K` and `1 ≤ ∑ 1/K`;
* `corollary_one_corner`: with no convexity assumption, if `∑ 1/K < 1` then `D` contains, at a
  boundary point, an open sector of opening `α` with `π / ∑ 1/K ≤ α` and `π < α`.

Domains are embedded planar polygons (tiles glue without overlap); tiles and gluing are not
modelled, the fan data `FanRealization D` is a hypothesis (see `Frohman.lean`).
-/

open Real

namespace Frohman

/-- **Corollary 1 (i), domain form.** -/
theorem corollary_one_convex {D : Set ℂ} (hD : IsOpen D) (hconv : Convex ℝ D)
    (F : FanRealization D) (hab : 0 < F.Kab) (hbc : 0 < F.Kbc) (hca : 0 < F.Kca) :
    F.θab ≤ π / F.Kab ∧ F.θbc ≤ π / F.Kbc ∧ F.θca ≤ π / F.Kca ∧
      π ≤ π * recipSum F.Kab F.Kbc F.Kca ∧ 1 ≤ recipSum F.Kab F.Kbc F.Kca := by
  obtain ⟨p₁, hp₁, r₁, hr₁, φ₁, hs₁⟩ := F.corner_ab
  obtain ⟨p₂, hp₂, r₂, hr₂, φ₂, hs₂⟩ := F.corner_bc
  obtain ⟨p₃, hp₃, r₃, hr₃, φ₃, hs₃⟩ := F.corner_ca
  have e₁ := corner_lemma hD hconv hp₁ hr₁ hs₁
  have e₂ := corner_lemma hD hconv hp₂ hr₂ hs₂
  have e₃ := corner_lemma hD hconv hp₃ hr₃ hs₃
  have k₁ : (0 : ℝ) < F.Kab := Nat.cast_pos.mpr hab
  have k₂ : (0 : ℝ) < F.Kbc := Nat.cast_pos.mpr hbc
  have k₃ : (0 : ℝ) < F.Kca := Nat.cast_pos.mpr hca
  have h1 := recip_sum_ge_one_of_convex hD hconv F hab hbc hca
  refine ⟨?_, ?_, ?_, ?_, h1⟩
  · rw [le_div_iff₀ k₁]; linarith
  · rw [le_div_iff₀ k₂]; linarith
  · rw [le_div_iff₀ k₃]; linarith
  · nlinarith [Real.pi_pos]

/-- **Corollary 1 (ii), domain form** (no convexity assumed). -/
theorem corollary_one_corner {D : Set ℂ} (F : FanRealization D)
    (hab : 0 < F.Kab) (hbc : 0 < F.Kbc) (hca : 0 < F.Kca)
    (hlt : recipSum F.Kab F.Kbc F.Kca < 1) :
    ∃ p ∈ frontier D, ∃ r > 0, ∃ φ₀ α : ℝ,
      π / recipSum F.Kab F.Kbc F.Kca ≤ α ∧ π < α ∧ openSector p r φ₀ α ⊆ D := by
  have k₁ : (0 : ℝ) < F.Kab := Nat.cast_pos.mpr hab
  have k₂ : (0 : ℝ) < F.Kbc := Nat.cast_pos.mpr hbc
  have k₃ : (0 : ℝ) < F.Kca := Nat.cast_pos.mpr hca
  have hS : 0 < recipSum F.Kab F.Kbc F.Kca := by unfold recipSum; positivity
  have hbig : π < π / recipSum F.Kab F.Kbc F.Kca := by
    rw [lt_div_iff₀ hS]; nlinarith [Real.pi_pos]
  rcases exists_corner_ge_pi_div_recipSum hab hbc hca F.angle_sum with h | h | h
  · obtain ⟨p, hp, r, hr, φ₀, hs⟩ := F.corner_ab
    exact ⟨p, hp, r, hr, φ₀, _, h, lt_of_lt_of_le hbig h, hs⟩
  · obtain ⟨p, hp, r, hr, φ₀, hs⟩ := F.corner_bc
    exact ⟨p, hp, r, hr, φ₀, _, h, lt_of_lt_of_le hbig h, hs⟩
  · obtain ⟨p, hp, r, hr, φ₀, hs⟩ := F.corner_ca
    exact ⟨p, hp, r, hr, φ₀, _, h, lt_of_lt_of_le hbig h, hs⟩

end Frohman
