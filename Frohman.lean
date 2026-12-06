/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Mathlib

/-!
# Non-convexity of seven-tile cut-and-paste isospectral domains (geometric half)

Formalization of the geometric half of
`frohman_isospectral_drums.tex` (Frohman, Technical Note, 26 Nov 2026):

* §3, Lemma 1 (corner lemma) — `Frohman.corner_lemma`;
* §3, Corollary 1 — `Frohman.recip_sum_ge_one_of_convex` and
  `Frohman.exists_corner_ge_pi_div_recipSum`;
* §4, table of certified maximal fan lengths — `Frohman.certifiedTriples`,
  `Frohman.certified_recip_sum_values`;
* §4, Theorem 1 — `Frohman.frohman_theorem`, *conditional* on the explicit
  hypothesis `Frohman.SevenTileCertifiedFans D`.

## What is and is not formalized

The plane is modelled as `ℂ`.  The domain `D` is an open subset of `ℂ`
(the paper: "the domain `D` is the interior of the union").

`SevenTileCertifiedFans D` is an explicit hypothesis, not a theorem.  It packages
two inputs the paper does not prove inside the geometric argument:

1. (§3, first paragraph) a path of `k` tiles in the `xy`-subgraph has its common
   vertex `p` on the boundary of `D`, and near `p` the `k` tiles fill an open sector
   of `D` of opening `k · θ_xy`;
2. (§4) the exhaustive exact-arithmetic classification: the maximal fan lengths
   `(K_ab, K_bc, K_ca)` are, up to permutation of the side labels, one of
   `(3,3,4)`, `(3,4,4)`, `(4,4,4)`.

Everything downstream of these inputs is proved.
-/

open Real

namespace Frohman

/-- The open circular sector with apex `p`, radius `r`, starting direction `φ₀`
and opening angle `α`:
`{p + t·e^{iφ} : 0 < t < r, φ₀ < φ < φ₀ + α}`. -/
def openSector (p : ℂ) (r φ₀ α : ℝ) : Set ℂ :=
  {z | ∃ t φ : ℝ, 0 < t ∧ t < r ∧ φ₀ < φ ∧ φ < φ₀ + α ∧
    z = p + (t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)}

/-- **Lemma 1 (corner lemma).** Let `D` be an open convex planar domain and `p` a
boundary point of `D`.  If `D` contains an open sector at `p` of opening `k · θ`
(the sector filled by a path of `k` tiles with angle `θ` at `p`), then
`k · θ ≤ π`. -/
theorem corner_lemma {D : Set ℂ} (hD : IsOpen D) (hconv : Convex ℝ D)
    {p : ℂ} (hp : p ∈ frontier D) {r φ₀ θ : ℝ} {k : ℕ} (hr : 0 < r)
    (hsector : openSector p r φ₀ ((k : ℝ) * θ) ⊆ D) :
    (k : ℝ) * θ ≤ π := by
  by_contra hlt
  push_neg at hlt
  have hpi := Real.pi_pos
  -- two antipodal directions inside the sector
  obtain ⟨φ₁, hφ₁⟩ : ∃ φ₁ : ℝ, φ₁ = φ₀ + ((k : ℝ) * θ - π) / 2 := ⟨_, rfl⟩
  have hs : p + ((r / 2 : ℝ) : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I) ∈ D := by
    apply hsector
    simp only [openSector, Set.mem_setOf_eq]
    exact ⟨r / 2, φ₁, by linarith, by linarith, by linarith, by linarith, rfl⟩
  have hs' : p + ((r / 2 : ℝ) : ℂ) * Complex.exp (((φ₁ + π : ℝ) : ℂ) * Complex.I) ∈ D := by
    apply hsector
    simp only [openSector, Set.mem_setOf_eq]
    exact ⟨r / 2, φ₁ + π, by linarith, by linarith, by linarith, by linarith, rfl⟩
  have he : Complex.exp (((φ₁ + π : ℝ) : ℂ) * Complex.I)
      = -Complex.exp ((φ₁ : ℂ) * Complex.I) := by
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  have hmid := hconv hs hs' (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hpeq : (1 / 2 : ℝ) • (p + ((r / 2 : ℝ) : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I))
      + (1 / 2 : ℝ) • (p + ((r / 2 : ℝ) : ℂ) * Complex.exp (((φ₁ + π : ℝ) : ℂ) * Complex.I))
      = p := by
    rw [he, Complex.real_smul, Complex.real_smul]
    push_cast
    ring
  rw [hpeq] at hmid
  have hempty := hD.inter_frontier_eq
  have : p ∈ D ∩ frontier D := ⟨hmid, hp⟩
  rw [hempty] at this
  simp at this

/-- `∑ 1/K` for a triple of fan lengths. -/
noncomputable def recipSum (K₁ K₂ K₃ : ℕ) : ℝ :=
  1 / (K₁ : ℝ) + 1 / (K₂ : ℝ) + 1 / (K₃ : ℝ)

/-- **Corollary 1, first half (pure form).** If `θ_ab + θ_bc + θ_ca = π` and
`K_xy · θ_xy ≤ π` for each pair, then `∑ 1/K_xy ≥ 1`. -/
theorem one_le_recipSum_of_fans_le_pi {θ₁ θ₂ θ₃ : ℝ} {K₁ K₂ K₃ : ℕ}
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hK₃ : 0 < K₃) (hsum : θ₁ + θ₂ + θ₃ = π)
    (h₁ : (K₁ : ℝ) * θ₁ ≤ π) (h₂ : (K₂ : ℝ) * θ₂ ≤ π) (h₃ : (K₃ : ℝ) * θ₃ ≤ π) :
    1 ≤ recipSum K₁ K₂ K₃ := by
  have k₁ : (0 : ℝ) < K₁ := Nat.cast_pos.mpr hK₁
  have k₂ : (0 : ℝ) < K₂ := Nat.cast_pos.mpr hK₂
  have k₃ : (0 : ℝ) < K₃ := Nat.cast_pos.mpr hK₃
  have e : ∀ (K : ℝ) (θ : ℝ), 0 < K → K * θ ≤ π → θ ≤ π * (1 / K) := by
    intro K θ hK h
    calc θ = (K * θ) * (1 / K) := by
          rw [mul_comm K θ, mul_assoc, mul_one_div_cancel hK.ne', mul_one]
      _ ≤ π * (1 / K) := mul_le_mul_of_nonneg_right h (by positivity)
  have e₁ := e _ _ k₁ h₁
  have e₂ := e _ _ k₂ h₂
  have e₃ := e _ _ k₃ h₃
  have hS : π * recipSum K₁ K₂ K₃ = π * (1 / K₁) + π * (1 / K₂) + π * (1 / K₃) := by
    unfold recipSum; ring
  by_contra hlt
  push_neg at hlt
  have := mul_lt_mul_of_pos_left hlt Real.pi_pos
  rw [mul_one] at this
  linarith

/-- **Corollary 1, second half (pure form).** If `θ_ab + θ_bc + θ_ca = π` and all
`K_xy > 0`, then some `K_xy · θ_xy ≥ π / ∑ 1/K`. -/
theorem exists_corner_ge_pi_div_recipSum {θ₁ θ₂ θ₃ : ℝ} {K₁ K₂ K₃ : ℕ}
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hK₃ : 0 < K₃) (hsum : θ₁ + θ₂ + θ₃ = π) :
    π / recipSum K₁ K₂ K₃ ≤ (K₁ : ℝ) * θ₁ ∨ π / recipSum K₁ K₂ K₃ ≤ (K₂ : ℝ) * θ₂ ∨
      π / recipSum K₁ K₂ K₃ ≤ (K₃ : ℝ) * θ₃ := by
  have k₁ : (0 : ℝ) < K₁ := Nat.cast_pos.mpr hK₁
  have k₂ : (0 : ℝ) < K₂ := Nat.cast_pos.mpr hK₂
  have k₃ : (0 : ℝ) < K₃ := Nat.cast_pos.mpr hK₃
  have hSpos : 0 < recipSum K₁ K₂ K₃ := by unfold recipSum; positivity
  by_contra h
  push_neg at h
  obtain ⟨h₁, h₂, h₃⟩ := h
  set S := recipSum K₁ K₂ K₃ with hSdef
  set M := π / S with hMdef
  have e : ∀ (K : ℝ) (θ : ℝ), 0 < K → K * θ < M → θ < M * (1 / K) := by
    intro K θ hK h
    calc θ = (K * θ) * (1 / K) := by
          rw [mul_comm K θ, mul_assoc, mul_one_div_cancel hK.ne', mul_one]
      _ < M * (1 / K) := mul_lt_mul_of_pos_right h (by positivity)
  have e₁ := e _ _ k₁ h₁
  have e₂ := e _ _ k₂ h₂
  have e₃ := e _ _ k₃ h₃
  have hSne : S ≠ 0 := hSpos.ne'
  have hM : M * S = π := by rw [hMdef]; field_simp
  have hMS : M * S = M * (1 / K₁) + M * (1 / K₂) + M * (1 / K₃) := by
    rw [hSdef]; unfold recipSum; ring
  linarith

/-- Certified maximal fan lengths `(K_ab, K_bc, K_ca)` of the three seven-tile
transplantable pair classes (§4 table): Gordon–Webb–Wolpert `(3,3,4)`,
second pair `(3,4,4)`, third pair `(4,4,4)`. -/
inductive PairClass
  | gww
  | second
  | third

def certifiedFans : PairClass → ℕ × ℕ × ℕ
  | .gww => (3, 3, 4)
  | .second => (3, 4, 4)
  | .third => (4, 4, 4)

/-- The certified fan triples *up to permutation of the side labels* (§4: "The
maximal fan lengths (up to permutation of the side labels) are …"). -/
def certifiedTriples : List (ℕ × ℕ × ℕ) :=
  [(3, 3, 4), (3, 4, 3), (4, 3, 3), (3, 4, 4), (4, 3, 4), (4, 4, 3), (4, 4, 4)]

/-- The `∑ 1/K` column of the §4 table: `11/12`, `5/6`, `3/4`, all `< 1`. -/
theorem certified_recip_sum_values :
    recipSum 3 3 4 = 11 / 12 ∧ recipSum 3 4 4 = 5 / 6 ∧ recipSum 4 4 4 = 3 / 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> (unfold recipSum; norm_num)

/-- `certifiedTriples` is exactly the set of permutations of the rows of the table. -/
theorem certifiedTriples_perm (K₁ K₂ K₃ : ℕ) :
    (K₁, K₂, K₃) ∈ certifiedTriples ↔
      ∃ c : PairClass, List.Perm [K₁, K₂, K₃]
        [(certifiedFans c).1, (certifiedFans c).2.1, (certifiedFans c).2.2] := by
  constructor
  · intro h
    simp only [certifiedTriples, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff,
      or_false] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨.gww, by decide⟩
    · exact ⟨.gww, by decide⟩
    · exact ⟨.gww, by decide⟩
    · exact ⟨.second, by decide⟩
    · exact ⟨.second, by decide⟩
    · exact ⟨.second, by decide⟩
    · exact ⟨.third, by decide⟩
  · rintro ⟨c, hc⟩
    have key : ∀ x, x ∈ [K₁, K₂, K₃] → x = 3 ∨ x = 4 := by
      intro x hx
      have := hc.subset hx
      cases c <;> simp [certifiedFans] at this <;> omega
    rcases key K₁ (by simp) with rfl | rfl <;> rcases key K₂ (by simp) with rfl | rfl <;>
      rcases key K₃ (by simp) with rfl | rfl <;>
      first | decide | (exfalso; cases c <;> revert hc <;> decide)

/-- Fan data of a seven-tile cut-and-paste domain `D ⊆ ℂ` built on a triangle with
angles `θ_ab, θ_bc, θ_ca` (positive, summing to `π`), with maximal fan lengths
`K_ab, K_bc, K_ca`, together with, for each pair of side types `xy`, the boundary
corner `p` of a longest `xy`-path, near which the `K_xy` tiles fill an open sector
of `D` of opening `K_xy · θ_xy` (§3, first paragraph). -/
structure FanRealization (D : Set ℂ) where
  θab : ℝ
  θbc : ℝ
  θca : ℝ
  pos_ab : 0 < θab
  pos_bc : 0 < θbc
  pos_ca : 0 < θca
  angle_sum : θab + θbc + θca = π
  Kab : ℕ
  Kbc : ℕ
  Kca : ℕ
  corner_ab : ∃ p ∈ frontier D, ∃ r > 0, ∃ φ₀ : ℝ, openSector p r φ₀ ((Kab : ℝ) * θab) ⊆ D
  corner_bc : ∃ p ∈ frontier D, ∃ r > 0, ∃ φ₀ : ℝ, openSector p r φ₀ ((Kbc : ℝ) * θbc) ⊆ D
  corner_ca : ∃ p ∈ frontier D, ∃ r > 0, ∃ φ₀ : ℝ, openSector p r φ₀ ((Kca : ℝ) * θca) ⊆ D

/-- **Named hypothesis (not proved here).** `D` is a domain of a seven-tile
transplantable pair, in the sense that it carries a fan realization whose maximal
fan lengths are certified by the exhaustive classification of §4. This is the
combinatorial/computational half of the paper plus the tile-assembly geometry of
§3's first paragraph; it is assumed, not derived. -/
def SevenTileCertifiedFans (D : Set ℂ) : Prop :=
  ∃ F : FanRealization D, (F.Kab, F.Kbc, F.Kca) ∈ certifiedTriples

/-- **Corollary 1 (domain form).** If `D` is open and convex and carries a fan
realization with positive fan lengths, then `∑ 1/K_xy ≥ 1`. -/
theorem recip_sum_ge_one_of_convex {D : Set ℂ} (hD : IsOpen D) (hconv : Convex ℝ D)
    (F : FanRealization D) (hab : 0 < F.Kab) (hbc : 0 < F.Kbc) (hca : 0 < F.Kca) :
    1 ≤ recipSum F.Kab F.Kbc F.Kca := by
  obtain ⟨p₁, hp₁, r₁, hr₁, φ₁, hs₁⟩ := F.corner_ab
  obtain ⟨p₂, hp₂, r₂, hr₂, φ₂, hs₂⟩ := F.corner_bc
  obtain ⟨p₃, hp₃, r₃, hr₃, φ₃, hs₃⟩ := F.corner_ca
  exact one_le_recipSum_of_fans_le_pi hab hbc hca F.angle_sum
    (corner_lemma hD hconv hp₁ hr₁ hs₁) (corner_lemma hD hconv hp₂ hr₂ hs₂)
    (corner_lemma hD hconv hp₃ hr₃ hs₃)

/-- For certified fan triples, some `K_xy · θ_xy ≥ 12π/11`, whatever the triangle. -/
theorem corner_bound_of_certified {θ₁ θ₂ θ₃ : ℝ} {K₁ K₂ K₃ : ℕ}
    (hsum : θ₁ + θ₂ + θ₃ = π) (hc : (K₁, K₂, K₃) ∈ certifiedTriples) :
    12 * π / 11 ≤ (K₁ : ℝ) * θ₁ ∨ 12 * π / 11 ≤ (K₂ : ℝ) * θ₂ ∨
      12 * π / 11 ≤ (K₃ : ℝ) * θ₃ := by
  have hpi := Real.pi_pos
  simp only [certifiedTriples, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff,
    or_false] at hc
  rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals
    by_contra h
    push_neg at h
    obtain ⟨h₁, h₂, h₃⟩ := h
    push_cast at h₁ h₂ h₃
    linarith

/-- **Theorem 1 (Frohman), conditional on `SevenTileCertifiedFans D`.**
Every open domain `D` carrying certified seven-tile fan data is non-convex, and
has a boundary corner `p` at which `D` contains an open sector of opening at least
`12π/11`. -/
theorem frohman_theorem (D : Set ℂ) (hD : IsOpen D) (hfans : SevenTileCertifiedFans D) :
    ¬ Convex ℝ D ∧
      ∃ p ∈ frontier D, ∃ r > 0, ∃ φ₀ α : ℝ, 12 * π / 11 ≤ α ∧ openSector p r φ₀ α ⊆ D := by
  obtain ⟨F, hc⟩ := hfans
  have finish : ∀ (k : ℕ) (θ : ℝ), 12 * π / 11 ≤ (k : ℝ) * θ →
      (∃ p ∈ frontier D, ∃ r > 0, ∃ φ₀ : ℝ, openSector p r φ₀ ((k : ℝ) * θ) ⊆ D) →
      ¬ Convex ℝ D ∧
        ∃ p ∈ frontier D, ∃ r > 0, ∃ φ₀ α : ℝ, 12 * π / 11 ≤ α ∧
          openSector p r φ₀ α ⊆ D := by
    rintro k θ hk ⟨p, hp, r, hr, φ₀, hsub⟩
    refine ⟨fun hconv => ?_, p, hp, r, hr, φ₀, (k : ℝ) * θ, hk, hsub⟩
    have := corner_lemma hD hconv hp hr hsub
    linarith [Real.pi_pos]
  rcases corner_bound_of_certified F.angle_sum hc with h | h | h
  · exact finish _ _ h F.corner_ab
  · exact finish _ _ h F.corner_bc
  · exact finish _ _ h F.corner_ca

end Frohman
