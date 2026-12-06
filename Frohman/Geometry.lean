/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.MetricSpace.Basic

/-!
# Non-convexity of seven-tile cut-and-paste isospectral domains: geometric half

Paper: `frohman_isospectral_drums.tex` (Lemma 1 "corner lemma", Corollary 1, Theorem 1).

What this file proves (no `sorry`, standard axioms only):
* `corner_lemma`     : the geometric content of paper Lemma 1,
* `corollary_sum`    : the two statements of paper Corollary 1,
* `certified_corner_bound` and `corner_ge_of_certified_fans` : the arithmetic of
  the table in Section 4 and its use in the proof of Theorem 1.

What this file does NOT prove (stated blocker, see `README.md`):
* paper Theorem 1 (non-congruent pairs of embedded domains).  It needs (a) the exhaustive
  enumeration of the seven transplantable pairs (computational, not formalised here) and
  (b) a Lean model of tile gluing / unfolding to an embedded planar domain.  No statement
  claiming Theorem 1 appears in Lean, and it is not kernel-proved.

Planar domains are subsets of `ℂ`.  The domain `D` is the *interior* of the union
of the tiles (paper, Section 2), hence `IsOpen D`.  Domains are **embedded planar polygons**:
the tiles glue without overlap, so near a boundary vertex `p` the domain is exactly the
union of the tiles meeting at `p`.  This is what `HasFanCorner` records; the Lean development
does not model tiles or gluing, it takes the fan corner as a hypothesis.  Whether the
unfolding of a given transplantable pair for a given triangle is embedded is **not** checked
here or in the paper.
-/

open Metric

namespace Frohman

/-- The open sector with vertex `p`, starting direction `φ₀`, opening angle `α` and
radius `ε`: all points `p + r e^{iφ}` with `0 < r < ε` and `φ₀ < φ < φ₀ + α`. -/
def sector (p : ℂ) (φ₀ α ε : ℝ) : Set ℂ :=
  {z | ∃ r φ : ℝ, 0 < r ∧ r < ε ∧ φ₀ < φ ∧ φ < φ₀ + α ∧
        z = p + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)}

/-- Paper, Section 3, first paragraph: `p` is a boundary vertex of `D` at which a path of
`K` tiles of angle `θ` (the whole two-colour component, so the two extreme sides are unglued)
fills the corner, i.e. near `p` the domain `D` *is* an open sector of opening exactly
`K * θ`. -/
def HasFanCorner (D : Set ℂ) (θ : ℝ) (K : ℕ) : Prop :=
  ∃ p ∈ frontier D, ∃ φ₀ ε : ℝ, 0 < ε ∧ D ∩ ball p ε = sector p φ₀ ((K : ℝ) * θ) ε

lemma exp_pi_shift (φ : ℝ) :
    Complex.exp (((φ + Real.pi : ℝ) : ℂ) * Complex.I)
      = - Complex.exp ((φ : ℂ) * Complex.I) := by
  rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

/-- **Corner lemma** (paper Lemma 1).  Paper: "If `D` is convex, then `k·θ_xy ≤ π` for every
path of `k` tiles in any two-colour subgraph."  Transcription: `D` open and convex, `p` a
boundary point of `D` at which `k` tiles of angle `θ` fill an open sector of angle `k·θ`
(`sector ⊆ D`).  Then `k * θ ≤ π`.  The hypothesis `p ∈ frontier D` is the paper's
"the component is a path, so `p` lies on the boundary"; it is necessary (an interior vertex
of a 6-cycle of equilateral triangles in a convex hexagon has a 5-tile path of angle 5π/3). -/
theorem corner_lemma (D : Set ℂ) (hopen : IsOpen D) (hconv : Convex ℝ D)
    (p : ℂ) (hp : p ∈ frontier D) (k : ℕ) (θ φ₀ ε : ℝ) (hε : 0 < ε)
    (hfan : sector p φ₀ ((k : ℝ) * θ) ε ⊆ D) :
    (k : ℝ) * θ ≤ Real.pi := by
  by_contra h
  push_neg at h
  obtain ⟨φ₁, hφ₁⟩ : ∃ φ₁ : ℝ, φ₁ = φ₀ + ((k : ℝ) * θ - Real.pi) / 2 := ⟨_, rfl⟩
  have hr0 : 0 < ε / 2 := by linarith
  have hr1 : ε / 2 < ε := by linarith
  have hl1 : φ₀ < φ₁ := by rw [hφ₁]; linarith
  have hu1 : φ₁ < φ₀ + (k : ℝ) * θ := by rw [hφ₁]; linarith [Real.pi_pos]
  have hl2 : φ₀ < φ₁ + Real.pi := by linarith [Real.pi_pos]
  have hu2 : φ₁ + Real.pi < φ₀ + (k : ℝ) * θ := by rw [hφ₁]; linarith
  have h1 : p + ((ε / 2 : ℝ) : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I) ∈ D :=
    hfan ⟨ε / 2, φ₁, hr0, hr1, hl1, hu1, rfl⟩
  have h2 : p + ((ε / 2 : ℝ) : ℂ) * (- Complex.exp ((φ₁ : ℂ) * Complex.I)) ∈ D := by
    rw [← exp_pi_shift]
    exact hfan ⟨ε / 2, φ₁ + Real.pi, hr0, hr1, hl2, hu2, rfl⟩
  have hmid := hconv h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hpD : p ∈ D := by
    convert hmid using 1
    simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  rw [frontier, hopen.interior_eq] at hp
  exact hp.2 hpD

/-- Sum of reciprocals of fan lengths. -/
noncomputable def recipSum (K₁ K₂ K₃ : ℕ) : ℝ := 1 / (K₁ : ℝ) + 1 / (K₂ : ℝ) + 1 / (K₃ : ℝ)

lemma recipSum_pos {K₁ K₂ K₃ : ℕ} (h₁ : 0 < K₁) (h₂ : 0 < K₂) (h₃ : 0 < K₃) :
    0 < recipSum K₁ K₂ K₃ := by
  unfold recipSum
  have := (Nat.cast_pos (α := ℝ)).2 h₁
  have := (Nat.cast_pos (α := ℝ)).2 h₂
  have := (Nat.cast_pos (α := ℝ)).2 h₃
  positivity

/-- **Corollary** (paper Corollary 1), both halves, for a domain `D` with three fan corners
(one per pair of side types), triangle angles `θ_ab + θ_bc + θ_ca = π`, and longest-path
lengths `K_ab, K_bc, K_ca ≥ 1`.
(i) If `D` is convex then `θ_xy ≤ π / K_xy` for each pair, `π ≤ π · ∑ 1/K` and `∑ 1/K ≥ 1`.
(ii) If `∑ 1/K < 1` then (no convexity assumed) some corner of `D` has interior angle `α`
with `π / ∑ 1/K ≤ α` and `π < α`. -/
theorem corollary_sum (D : Set ℂ) (hopen : IsOpen D)
    (θab θbc θca : ℝ) (hab : 0 < θab) (hbc : 0 < θbc) (hca : 0 < θca)
    (hsum : θab + θbc + θca = Real.pi)
    (Kab Kbc Kca : ℕ) (hKab : 0 < Kab) (hKbc : 0 < Kbc) (hKca : 0 < Kca)
    (fab : HasFanCorner D θab Kab) (fbc : HasFanCorner D θbc Kbc)
    (fca : HasFanCorner D θca Kca) :
    (Convex ℝ D →
      θab ≤ Real.pi / Kab ∧ θbc ≤ Real.pi / Kbc ∧ θca ≤ Real.pi / Kca ∧
      Real.pi ≤ Real.pi * recipSum Kab Kbc Kca ∧ 1 ≤ recipSum Kab Kbc Kca) ∧
    (recipSum Kab Kbc Kca < 1 →
      ∃ p ∈ frontier D, ∃ α φ₀ ε : ℝ, 0 < ε ∧
        Real.pi / recipSum Kab Kbc Kca ≤ α ∧ Real.pi < α ∧
        D ∩ ball p ε = sector p φ₀ α ε) := by
  have hKab' : (0 : ℝ) < Kab := Nat.cast_pos.2 hKab
  have hKbc' : (0 : ℝ) < Kbc := Nat.cast_pos.2 hKbc
  have hKca' : (0 : ℝ) < Kca := Nat.cast_pos.2 hKca
  have hpi := Real.pi_pos
  have hS := recipSum_pos hKab hKbc hKca
  constructor
  · intro hconv
    have lem : ∀ (θ : ℝ) (K : ℕ), HasFanCorner D θ K → (K : ℝ) * θ ≤ Real.pi := by
      rintro θ K ⟨p, hp, φ₀, ε, hε, heq⟩
      exact corner_lemma D hopen hconv p hp K θ φ₀ ε hε (by rw [← heq]; exact Set.inter_subset_left)
    have e1 := lem _ _ fab
    have e2 := lem _ _ fbc
    have e3 := lem _ _ fca
    have t1 : θab ≤ Real.pi / Kab := by rw [le_div_iff₀ hKab']; linarith
    have t2 : θbc ≤ Real.pi / Kbc := by rw [le_div_iff₀ hKbc']; linarith
    have t3 : θca ≤ Real.pi / Kca := by rw [le_div_iff₀ hKca']; linarith
    have hle : Real.pi ≤ Real.pi * recipSum Kab Kbc Kca := by
      unfold recipSum
      calc Real.pi = θab + θbc + θca := hsum.symm
        _ ≤ Real.pi / Kab + Real.pi / Kbc + Real.pi / Kca := by linarith
        _ = Real.pi * (1 / (Kab : ℝ) + 1 / (Kbc : ℝ) + 1 / (Kca : ℝ)) := by ring
    refine ⟨t1, t2, t3, hle, ?_⟩
    by_contra hlt
    push_neg at hlt
    nlinarith
  · intro hlt
    obtain ⟨p1, hp1, φ1, ε1, hε1, e1⟩ := fab
    obtain ⟨p2, hp2, φ2, ε2, hε2, e2⟩ := fbc
    obtain ⟨p3, hp3, φ3, ε3, hε3, e3⟩ := fca
    set S := recipSum Kab Kbc Kca with hSdef
    have hbig : Real.pi < Real.pi / S := by
      rw [lt_div_iff₀ hS]; nlinarith
    have key : (Kab * θab) / Kab + (Kbc * θbc) / Kbc + (Kca * θca) / Kca = Real.pi := by
      field_simp; linarith
    have hor : Real.pi / S ≤ Kab * θab ∨ Real.pi / S ≤ Kbc * θbc ∨ Real.pi / S ≤ Kca * θca := by
      by_contra hn
      push_neg at hn
      obtain ⟨n1, n2, n3⟩ := hn
      have m1 : (Kab * θab) / Kab < (Real.pi / S) / Kab := by gcongr
      have m2 : (Kbc * θbc) / Kbc < (Real.pi / S) / Kbc := by gcongr
      have m3 : (Kca * θca) / Kca < (Real.pi / S) / Kca := by gcongr
      have hsumeq : (Real.pi / S) / Kab + (Real.pi / S) / Kbc + (Real.pi / S) / Kca = Real.pi := by
        have h1 : (Real.pi / S) / Kab + (Real.pi / S) / Kbc + (Real.pi / S) / Kca
            = (Real.pi / S) * S := by
          rw [hSdef]; unfold recipSum; ring
        rw [h1]; field_simp
      linarith
    rcases hor with h | h | h
    · exact ⟨p1, hp1, _, φ1, ε1, hε1, h, by linarith, e1⟩
    · exact ⟨p2, hp2, _, φ2, ε2, hε2, h, by linarith, e2⟩
    · exact ⟨p3, hp3, _, φ3, ε3, hε3, h, by linarith, e3⟩

/-- The fan-length triples of the table in paper Section 4, in every order of the side labels
(the table is stated up to permutation of the labels). -/
def certifiedTriples : Finset (ℕ × ℕ × ℕ) :=
  {(3, 3, 4), (3, 4, 3), (4, 3, 3), (3, 4, 4), (4, 3, 4), (4, 4, 3), (4, 4, 4)}

/-- Arithmetic of the table in paper Section 4: for the certified fan-length triples the
reciprocal sum is `11/12`, `5/6` or `3/4` (all `< 1`) and `π / ∑ 1/K ≥ 12π/11`. -/
theorem certified_corner_bound (K₁ K₂ K₃ : ℕ) (h : (K₁, K₂, K₃) ∈ certifiedTriples) :
    0 < recipSum K₁ K₂ K₃ ∧ recipSum K₁ K₂ K₃ ≤ 11 / 12 ∧ recipSum K₁ K₂ K₃ < 1 ∧
      12 * Real.pi / 11 ≤ Real.pi / recipSum K₁ K₂ K₃ := by
  have hle : recipSum K₁ K₂ K₃ ≤ 11 / 12 ∧ 0 < recipSum K₁ K₂ K₃ := by
    simp only [certifiedTriples, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl, rfl⟩ := h <;>
      unfold recipSum <;> norm_num
  obtain ⟨h1, h2⟩ := hle
  refine ⟨h2, h1, by linarith, ?_⟩
  have hpi := Real.pi_pos
  rw [le_div_iff₀ h2]
  nlinarith

/-- Geometric half of the proof of paper Theorem 1 (this is **not** Theorem 1): if `D` has
fan corners whose fan lengths form one of the certified triples (in any order), then `D` has a
corner of interior angle `≥ 12π/11 > π`; in particular `D` is not convex (Corollary 1(i) with
`∑ 1/K < 1`).  The hypothesis that every domain of every seven-tile transplantable pair of
non-congruent domains has such fans is the output of the paper's computational classification
and of the embeddedness of the unfolding; neither is formalised. -/
theorem corner_ge_of_certified_fans (D : Set ℂ) (hopen : IsOpen D)
    (θab θbc θca : ℝ) (hab : 0 < θab) (hbc : 0 < θbc) (hca : 0 < θca)
    (hsum : θab + θbc + θca = Real.pi)
    (Kab Kbc Kca : ℕ) (hKab : 0 < Kab) (hKbc : 0 < Kbc) (hKca : 0 < Kca)
    (hcert : (Kab, Kbc, Kca) ∈ certifiedTriples)
    (fab : HasFanCorner D θab Kab) (fbc : HasFanCorner D θbc Kbc)
    (fca : HasFanCorner D θca Kca) :
    (∃ p ∈ frontier D, ∃ α φ₀ ε : ℝ, 0 < ε ∧
        12 * Real.pi / 11 ≤ α ∧ Real.pi < α ∧ D ∩ ball p ε = sector p φ₀ α ε) ∧
    ¬ Convex ℝ D := by
  obtain ⟨_, _, hlt, hge⟩ := certified_corner_bound Kab Kbc Kca hcert
  have hcor := corollary_sum D hopen θab θbc θca hab hbc hca hsum Kab Kbc Kca hKab hKbc hKca
    fab fbc fca
  refine ⟨?_, fun hc => ?_⟩
  · obtain ⟨p, hp, α, φ₀, ε, hε, h1, h2, h3⟩ := hcor.2 hlt
    exact ⟨p, hp, α, φ₀, ε, hε, le_trans hge h1, h2, h3⟩
  · have := (hcor.1 hc).2.2.2.2
    linarith

/-! ### Non-vacuity of the corner-lemma hypotheses (the bound `π` is attained) -/

/-- The open upper half-plane is open, convex, `0` is on its frontier, and the half disc
sector of opening exactly `1 * π` lies in it: the hypotheses of `corner_lemma` are satisfiable
with `k * θ = π`. -/
example : ∃ D : Set ℂ, IsOpen D ∧ Convex ℝ D ∧ (0 : ℂ) ∈ frontier D ∧
    sector 0 0 (((1 : ℕ) : ℝ) * Real.pi) 1 ⊆ D := by
  refine ⟨{z | 0 < z.im}, isOpen_lt continuous_const Complex.continuous_im, ?_, ?_, ?_⟩
  · intro a ha b hb s t hs ht hst
    simp only [Set.mem_setOf_eq, Complex.add_im, Complex.smul_im, smul_eq_mul] at *
    rcases hs.eq_or_lt with rfl | hs'
    · have : t = 1 := by linarith
      subst this; simpa using hb
    · nlinarith
  · rw [frontier, (isOpen_lt continuous_const Complex.continuous_im).interior_eq]
    refine ⟨?_, by simp⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨((ε / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
    · simp; linarith
    · rw [dist_zero_left]; simp [abs_of_pos hε]; linarith
  · rintro z ⟨r, φ, hr, -, h0, h1, rfl⟩
    simp only [Set.mem_setOf_eq, zero_add, Nat.cast_one, one_mul] at *
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    exact mul_pos hr (Real.sin_pos_of_pos_of_lt_pi h0 h1)

end Frohman

