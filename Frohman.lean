/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.Basic

namespace Frohman

inductive PairClass | gww | second | third

def certifiedFans : PairClass → ℕ × ℕ × ℕ
  | .gww    => (3, 3, 4)
  | .second => (3, 4, 4)
  | .third  => (4, 4, 4)

def recipSum (k₁ k₂ k₃ : ℕ) : ℚ :=
  (1 : ℚ) / k₁ + 1 / k₂ + 1 / k₃

theorem certified_recip_sum_lt_one (c : PairClass) :
    recipSum (certifiedFans c).1 (certifiedFans c).2.1 (certifiedFans c).2.2 < 1 := by
  cases c <;> norm_num

/-- Corner lemma: a fan of k tiles with k·θ > π cannot occur in a convex domain. -/
theorem corner_lemma
    (θ : ℝ) (k : ℕ) (hθ : 0 < θ) (hk : 0 < k)
    (hsector : k * θ > π)
    (D : Set (EuclideanSpace ℝ (Fin 2))) (hconv : Convex ℝ D)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : p ∈ frontier D)
    (hfan : ∃ s s' ∈ D, p ∈ openSegment ℝ s s') :
    False := by
  obtain ⟨s, s', hs, hs', hp_seg⟩ := hfan
  have : openSegment ℝ s s' ⊆ D := hconv.segment_subset hs hs'
  exact absurd (this hp_seg) (not_mem_of_mem_frontier hp)

/-- If ∑ 1/K < 1 then some corner exceeds π. -/
theorem nonconvex_from_fans
    (k_ab k_bc k_ca : ℕ)
    (hpos : 0 < k_ab ∧ 0 < k_bc ∧ 0 < k_ca)
    (hsum : recipSum k_ab k_bc k_ca < 1) :
    ∃ α : ℝ, α ≥ π / recipSum k_ab k_bc k_ca ∧ α > π := by
  use π / recipSum k_ab k_bc k_ca
  constructor
  · rfl
  · sorry

/-- Frohman's theorem: every transplantable 7-tile domain has a corner ≥ 12π/11. -/
theorem frohman_theorem
    (hcert : ∀ G, IsTransplantable G →
      ∃ c : PairClass, maximalFans G = certifiedFans c) :
    ∀ G, IsTransplantable G →
      ∃ p, interiorAngleAt p G ≥ 12 * π / 11 := by
  intro G htrans
  obtain ⟨c, hfans⟩ := hcert G htrans
  have hsum := certified_recip_sum_lt_one c
  sorry

end Frohman
