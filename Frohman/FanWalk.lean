/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Mathlib
import Frohman.Sector

/-!
# Stage 4 of Theorem 1: fans of tiles fill sectors

A *fan walk* in the `xy`-subgraph starts at a tile `i` whose side `y` is unglued and alternately
crosses sides `x, y, x, …`; `WalkOK σ x y i m` says that the first `m` crossings are genuine
gluings.  In an unfolding, the `m + 1` tiles of such a walk all contain the image `p` of the
vertex `vxy`, and successive tiles are mirror images across their common side, so near `p` they
fill an open sector of opening `(m + 1) θ_xy` (`walk_invariant`, `walk_cover`).

The paper's domains are embedded polygons whose boundary is made of the unglued sides
(the Dirichlet boundary of the drum); `Unfolding.BoundarySides` records the part of this used
here: every unglued side lies on the boundary of the domain.  With it, `p ∈ ∂D`.

**Sector lemma** (`corner_of_walk`): for such a walk, `D` contains an open sector at the
boundary point `p` of opening `(m + 1) θ_xy`.
-/

open Real

namespace Frohman.Unfold

open Frohman.Drums

/-- The fan walk from tile `i`: position after `n` crossings, and whether the next crossing is
along side `x` (`true`) or `y` (`false`). -/
def walk (σ : Colour → Fin 7 → Fin 7) (x y : Colour) (i : Fin 7) : ℕ → Fin 7 × Bool
  | 0 => (i, true)
  | n + 1 => if (walk σ x y i n).2 then (σ x (walk σ x y i n).1, false)
      else (σ y (walk σ x y i n).1, true)

/-- The side crossed next. -/
def cur (x y : Colour) (b : Bool) : Colour := if b then x else y

/-- Tile `i` has side `y` unglued and the first `m` crossings of its fan walk are gluings. -/
def WalkOK (σ : Colour → Fin 7 → Fin 7) (x y : Colour) (i : Fin 7) (m : ℕ) : Prop :=
  σ y i = i ∧ ∀ n < m, σ (cur x y (walk σ x y i n).2) (walk σ x y i n).1 ≠ (walk σ x y i n).1

instance (σ : Colour → Fin 7 → Fin 7) (x y : Colour) (i : Fin 7) (m : ℕ) :
    Decidable (WalkOK σ x y i m) := by
  unfold WalkOK; infer_instance

theorem walk_succ_true {σ : Colour → Fin 7 → Fin 7} {x y : Colour} {i : Fin 7} {n : ℕ}
    (h : (walk σ x y i n).2 = true) :
    walk σ x y i (n + 1) = (σ x (walk σ x y i n).1, false) := by
  rw [walk]; simp [h]

theorem walk_succ_false {σ : Colour → Fin 7 → Fin 7} {x y : Colour} {i : Fin 7} {n : ℕ}
    (h : (walk σ x y i n).2 = false) :
    walk σ x y i (n + 1) = (σ y (walk σ x y i n).1, true) := by
  rw [walk]; simp [h]

/-- Reflection in a line through `v` of direction `γ`, in polar coordinates around `v`. -/
theorem refl_frame {p q v : ℂ} {L γ : ℝ} (hL : 0 < L)
    (hpq : q - p = (L : ℂ) * Complex.exp ((γ : ℂ) * Complex.I) ∨
      q - p = -((L : ℂ) * Complex.exp ((γ : ℂ) * Complex.I)))
    (hv : refl p q v = v) (t φ : ℝ) :
    refl p q (v + (t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) =
      v + (t : ℂ) * Complex.exp (((2 * γ - φ : ℝ) : ℂ) * Complex.I) := by
  rcases hpq with h | h
  · exact refl_polar hL.ne' h hv t φ
  · exact refl_polar (neg_ne_zero.2 hL.ne') (by rw [h, Complex.ofReal_neg, neg_mul]) hv t φ

/-- Integer slots: a point of `(-mθ, θ)` lies in some `[-nθ, (1-n)θ]` with `n ≤ m`. -/
theorem exists_slot {θ l : ℝ} (hθ : 0 < θ) (m : ℕ) (h1 : -(m : ℝ) * θ < l) (h2 : l < θ) :
    ∃ n : ℕ, n ≤ m ∧ -(n : ℝ) * θ ≤ l ∧ l ≤ (1 - (n : ℝ)) * θ := by
  rcases le_or_gt 0 l with hl | hl
  · refine ⟨0, Nat.zero_le _, ?_, ?_⟩
    · simp only [Nat.cast_zero, neg_zero, zero_mul]; linarith
    · simp only [Nat.cast_zero, sub_zero, one_mul]; linarith
  · have hq0 : 0 ≤ -l / θ := div_nonneg (by linarith) hθ.le
    have hqθ : -l / θ * θ = -l := div_mul_cancel₀ _ hθ.ne'
    refine ⟨⌈-l / θ⌉₊, ?_, ?_, ?_⟩
    · apply Nat.ceil_le.2
      rw [div_le_iff₀ hθ]; linarith
    · have h3 := Nat.le_ceil (-l / θ)
      have h4 : -l / θ * θ ≤ (⌈-l / θ⌉₊ : ℝ) * θ := mul_le_mul_of_nonneg_right h3 hθ.le
      linarith
    · have h3 := Nat.ceil_lt_add_one hq0
      have h4 : (⌈-l / θ⌉₊ : ℝ) * θ < (-l / θ + 1) * θ := mul_lt_mul_of_pos_right h3 hθ
      have h5 : (-l / θ + 1) * θ = -l / θ * θ + θ := by ring
      linarith

namespace Unfolding

variable {Dr : Drum} {T : Triangle} (U : Unfolding Dr T)

/-- Every unglued side lies on the boundary of the domain (the unglued sides are the
boundary of the embedded polygon, as in the paper's conventions). -/
def BoundarySides : Prop := ∀ x i, Dr.σ x i = i → U.g i '' T.side x ⊆ frontier U.domain

/-- Along a fan walk, each tile is the first tile seen through a reflection: in polar
coordinates `v + t e^{i(β + sμ)}` around the vertex, tile number `n` is tile `i` with
`μ ↦ μ - nθ` (next crossing along `x`) or `μ ↦ -μ + (1-n)θ` (next crossing along `y`). -/
theorem walk_invariant {x y : Colour} {v : ℂ} {β s θ : ℝ}
    (hx : ∀ t μ : ℝ, T.sideRefl x (v + (t : ℂ) * Complex.exp (((β + s * μ : ℝ) : ℂ) * Complex.I)) =
      v + (t : ℂ) * Complex.exp (((β + s * -μ : ℝ) : ℂ) * Complex.I))
    (hy : ∀ t μ : ℝ, T.sideRefl y (v + (t : ℂ) * Complex.exp (((β + s * μ : ℝ) : ℂ) * Complex.I)) =
      v + (t : ℂ) * Complex.exp (((β + s * (2 * θ - μ) : ℝ) : ℂ) * Complex.I))
    (i : Fin 7) (n : ℕ)
    (hn : ∀ k < n, Dr.σ (cur x y (walk Dr.σ x y i k).2) (walk Dr.σ x y i k).1 ≠
      (walk Dr.σ x y i k).1) :
    ((walk Dr.σ x y i n).2 = true ∧ ∀ t μ : ℝ,
        U.g (walk Dr.σ x y i n).1
            (v + (t : ℂ) * Complex.exp (((β + s * μ : ℝ) : ℂ) * Complex.I)) =
          U.g i (v + (t : ℂ) *
            Complex.exp (((β + s * (μ - (n : ℝ) * θ) : ℝ) : ℂ) * Complex.I))) ∨
    ((walk Dr.σ x y i n).2 = false ∧ ∀ t μ : ℝ,
        U.g (walk Dr.σ x y i n).1
            (v + (t : ℂ) * Complex.exp (((β + s * μ : ℝ) : ℂ) * Complex.I)) =
          U.g i (v + (t : ℂ) *
            Complex.exp (((β + s * (-μ + (1 - (n : ℝ)) * θ) : ℝ) : ℂ) * Complex.I))) := by
  induction n with
  | zero =>
    left
    refine ⟨rfl, fun t μ => ?_⟩
    show U.g i _ = U.g i _
    rw [exp_arg_congr (show β + s * (μ - ((0 : ℕ) : ℝ) * θ) = β + s * μ by push_cast; ring)]
  | succ n ih =>
    have ih' := ih (fun k hk => hn k (Nat.lt_succ_of_lt hk))
    have hstep := hn n (Nat.lt_succ_self n)
    rcases ih' with ⟨hb, hf⟩ | ⟨hb, hf⟩
    · right
      have hw := walk_succ_true hb
      have hne : Dr.σ x (walk Dr.σ x y i n).1 ≠ (walk Dr.σ x y i n).1 := by
        simpa [cur, hb] using hstep
      refine ⟨by rw [hw], fun t μ => ?_⟩
      rw [hw]
      dsimp only
      rw [U.glue x _ hne, Function.comp_apply, hx, hf,
        exp_arg_congr (show β + s * (-μ - (n : ℝ) * θ) =
          β + s * (-μ + (1 - ((n + 1 : ℕ) : ℝ)) * θ) by push_cast; ring)]
    · left
      have hw := walk_succ_false hb
      have hne : Dr.σ y (walk Dr.σ x y i n).1 ≠ (walk Dr.σ x y i n).1 := by
        simpa [cur, hb] using hstep
      refine ⟨by rw [hw], fun t μ => ?_⟩
      rw [hw]
      dsimp only
      rw [U.glue y _ hne, Function.comp_apply, hy, hf,
        exp_arg_congr (show β + s * (-(2 * θ - μ) + (1 - (n : ℝ)) * θ) =
          β + s * (μ - ((n + 1 : ℕ) : ℝ) * θ) by push_cast; ring)]

/-- The tiles of a fan walk cover the sector `(-mθ, θ)` near the vertex (polar coordinates
around the vertex in the frame of tile `i`). -/
theorem walk_cover {x y : Colour} {v : ℂ} {β s θ r : ℝ}
    (hx : ∀ t μ : ℝ, T.sideRefl x (v + (t : ℂ) * Complex.exp (((β + s * μ : ℝ) : ℂ) * Complex.I)) =
      v + (t : ℂ) * Complex.exp (((β + s * -μ : ℝ) : ℂ) * Complex.I))
    (hy : ∀ t μ : ℝ, T.sideRefl y (v + (t : ℂ) * Complex.exp (((β + s * μ : ℝ) : ℂ) * Complex.I)) =
      v + (t : ℂ) * Complex.exp (((β + s * (2 * θ - μ) : ℝ) : ℂ) * Complex.I))
    (hr : ∀ t μ : ℝ, 0 < t → t < r → 0 ≤ μ → μ ≤ θ →
      v + (t : ℂ) * Complex.exp (((β + s * μ : ℝ) : ℂ) * Complex.I) ∈ T.tile)
    (hθ : 0 < θ) (i : Fin 7) (m : ℕ)
    (hm : ∀ k < m, Dr.σ (cur x y (walk Dr.σ x y i k).2) (walk Dr.σ x y i k).1 ≠
      (walk Dr.σ x y i k).1)
    (t l : ℝ) (ht : 0 < t) (htr : t < r) (hl1 : -(m : ℝ) * θ < l) (hl2 : l < θ) :
    U.g i (v + (t : ℂ) * Complex.exp (((β + s * l : ℝ) : ℂ) * Complex.I)) ∈ ⋃ j, U.tile j := by
  obtain ⟨n, hnm, h1, h2⟩ := exists_slot hθ m hl1 hl2
  rcases U.walk_invariant hx hy i n (fun k hk => hm k (lt_of_lt_of_le hk hnm))
    with ⟨-, hf⟩ | ⟨-, hf⟩
  · have e := hf t (l + (n : ℝ) * θ)
    rw [exp_arg_congr (show β + s * (l + (n : ℝ) * θ - (n : ℝ) * θ) = β + s * l by ring)] at e
    refine Set.mem_iUnion.2 ⟨(walk Dr.σ x y i n).1, ?_⟩
    rw [← e]
    exact Set.mem_image_of_mem _ (hr t _ ht htr (by linarith) (by linarith))
  · have e := hf t ((1 - (n : ℝ)) * θ - l)
    rw [exp_arg_congr (show β + s * (-((1 - (n : ℝ)) * θ - l) + (1 - (n : ℝ)) * θ) =
      β + s * l by ring)] at e
    refine Set.mem_iUnion.2 ⟨(walk Dr.σ x y i n).1, ?_⟩
    rw [← e]
    exact Set.mem_image_of_mem _ (hr t _ ht htr (by linarith) (by linarith))

/-- **Sector lemma (§3).** If tile `i` has side `y` unglued and its fan walk makes `m` gluings,
then the domain contains an open sector of opening `(m + 1) θ_xy` at the boundary point
`p = g_i(vxy)`. -/
theorem corner_of_walk (hU : U.BoundarySides) {x y : Colour} (hxy : x ≠ y) {i : Fin 7}
    {m : ℕ} (hw : WalkOK Dr.σ x y i m) :
    ∃ p ∈ frontier U.domain, ∃ r > 0, ∃ φ₀ : ℝ,
      Frohman.openSector p r φ₀ (((m + 1 : ℕ) : ℝ) * T.angle x y) ⊆ U.domain := by
  obtain ⟨β, s, L₁, L₂, hs, hL₁, hL₂, eA, eB, r, hr, hpt⟩ := T.local_sector x y hxy
  have hθ := T.angle_pos x y hxy
  set θ := T.angle x y with hθdef
  set v := T.vert x y with hv
  have hx : ∀ t μ : ℝ,
      T.sideRefl x (v + (t : ℂ) * Complex.exp (((β + s * μ : ℝ) : ℂ) * Complex.I)) =
        v + (t : ℂ) * Complex.exp (((β + s * -μ : ℝ) : ℂ) * Complex.I) := by
    intro t μ
    have hfix : refl (T.ends x).1 (T.ends x).2 v = v :=
      T.sideRefl_fix x _ (T.vert_mem_side_left hxy)
    have hpq : (T.ends x).2 - (T.ends x).1 = (L₁ : ℂ) * Complex.exp ((β : ℂ) * Complex.I) ∨
        (T.ends x).2 - (T.ends x).1 = -((L₁ : ℂ) * Complex.exp ((β : ℂ) * Complex.I)) := by
      rcases T.ends_sub x y hxy with h | h
      · left; rw [h, eA]
      · right; rw [h, eA]
    show refl (T.ends x).1 (T.ends x).2 _ = _
    rw [refl_frame hL₁ hpq hfix, exp_arg_congr (show 2 * β - (β + s * μ) = β + s * -μ by ring)]
  have hy : ∀ t μ : ℝ,
      T.sideRefl y (v + (t : ℂ) * Complex.exp (((β + s * μ : ℝ) : ℂ) * Complex.I)) =
        v + (t : ℂ) * Complex.exp (((β + s * (2 * θ - μ) : ℝ) : ℂ) * Complex.I) := by
    intro t μ
    have hfix : refl (T.ends y).1 (T.ends y).2 v = v :=
      T.sideRefl_fix y _ (T.vert_mem_side_right hxy)
    have hpq : (T.ends y).2 - (T.ends y).1 =
          (L₂ : ℂ) * Complex.exp (((β + s * θ : ℝ) : ℂ) * Complex.I) ∨
        (T.ends y).2 - (T.ends y).1 =
          -((L₂ : ℂ) * Complex.exp (((β + s * θ : ℝ) : ℂ) * Complex.I)) := by
      rcases T.ends_sub y x (Ne.symm hxy) with h | h
      · left; rw [h, T.vert_comm, eB]
      · right; rw [h, T.vert_comm, eB]
    show refl (T.ends y).1 (T.ends y).2 _ = _
    rw [refl_frame hL₂ hpq hfix,
      exp_arg_congr (show 2 * (β + s * θ) - (β + s * μ) = β + s * (2 * θ - μ) by ring)]
  have hcov := U.walk_cover hx hy hpt hθ i m hw.2
  obtain ⟨u, hu, hform⟩ := isometry_form (U.isometry i) v
  have hue : u = Complex.exp (((Complex.arg u : ℝ) : ℂ) * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I u
    rw [hu, Complex.ofReal_one, one_mul] at this
    exact this.symm
  set ω := Complex.arg u with hω
  set p := U.g i v with hp
  have hpf : p ∈ frontier U.domain :=
    hU y i hw.1 (Set.mem_image_of_mem _ (T.vert_mem_side_right hxy))
  have hsub : ∀ φ₀ : ℝ, (∀ φ : ℝ, φ₀ < φ → φ < φ₀ + ((m + 1 : ℕ) : ℝ) * θ →
      ∃ l : ℝ, -(m : ℝ) * θ < l ∧ l < θ ∧ ∀ t : ℝ,
        U.g i (v + (t : ℂ) * Complex.exp (((β + s * l : ℝ) : ℂ) * Complex.I)) =
          p + (t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) →
      Frohman.openSector p r φ₀ (((m + 1 : ℕ) : ℝ) * θ) ⊆ U.domain := by
    intro φ₀ hφ
    show _ ⊆ interior _
    apply interior_maximal _ (isOpen_openSector _ _ _ _)
    rintro z ⟨t, φ, ht, htr, h1, h2, rfl⟩
    obtain ⟨l, hl1, hl2, heq⟩ := hφ φ h1 h2
    rw [← heq t]
    exact hcov t l ht htr hl1 hl2
  rcases hform with hd | hf
  · have hpol : ∀ t ψ : ℝ, U.g i (v + (t : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)) =
        p + (t : ℂ) * Complex.exp (((ω + ψ : ℝ) : ℂ) * Complex.I) := by
      intro t ψ
      rw [hd, hue, mul_left_comm, exp_mul_I_add]
    rcases hs with rfl | rfl
    · refine ⟨p, hpf, r, hr, ω + β - (m : ℝ) * θ, hsub _ fun φ h1 h2 =>
        ⟨φ - ω - β, ?_, ?_, fun t => ?_⟩⟩
      · linarith
      · push_cast at h2; linarith
      · rw [hpol, exp_arg_congr (show ω + (β + 1 * (φ - ω - β)) = φ by ring)]
    · refine ⟨p, hpf, r, hr, ω + β - θ, hsub _ fun φ h1 h2 =>
        ⟨ω + β - φ, ?_, ?_, fun t => ?_⟩⟩
      · push_cast at h2; linarith
      · linarith
      · rw [hpol, exp_arg_congr (show ω + (β + -1 * (ω + β - φ)) = φ by ring)]
  · have hpol : ∀ t ψ : ℝ, U.g i (v + (t : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)) =
        p + (t : ℂ) * Complex.exp (((ω + -ψ : ℝ) : ℂ) * Complex.I) := by
      intro t ψ
      rw [hf, map_mul, Complex.conj_ofReal, conj_exp_mul_I, hue, mul_left_comm, exp_mul_I_add]
    rcases hs with rfl | rfl
    · refine ⟨p, hpf, r, hr, ω - β - θ, hsub _ fun φ h1 h2 =>
        ⟨ω - β - φ, ?_, ?_, fun t => ?_⟩⟩
      · push_cast at h2; linarith
      · linarith
      · rw [hpol, exp_arg_congr (show ω + -(β + 1 * (ω - β - φ)) = φ by ring)]
    · refine ⟨p, hpf, r, hr, ω - β - (m : ℝ) * θ, hsub _ fun φ h1 h2 =>
        ⟨φ - ω + β, ?_, ?_, fun t => ?_⟩⟩
      · linarith
      · push_cast at h2; linarith
      · rw [hpol, exp_arg_congr (show ω + -(β + -1 * (φ - ω + β)) = φ by ring)]

end Unfolding

end Frohman.Unfold
