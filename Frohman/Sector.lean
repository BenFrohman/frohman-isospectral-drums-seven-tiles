/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Mathlib
import Frohman.Unfold

/-!
# Stage 4 of Theorem 1: the §3 sector lemma

Plane geometry for the unfolding of `Frohman.Unfold`.

* `isometry_form`: every isometry of `ℂ` is `w ↦ g v + u w` or `w ↦ g v + u conj w` around any
  point `v`, with `‖u‖ = 1`;
* `refl_polar`: in polar coordinates `v + t e^{iφ}` around a point `v` of the mirror line of
  direction `γ`, the reflection is `φ ↦ 2γ - φ`;
* `local_sector`: near a vertex `v` the triangle contains every point `v + t e^{i(β + sμ)}` with
  `0 < t < r`, `0 ≤ μ ≤ θ`, where `θ` is the angle at `v`, `β` the direction of one side and
  `s = ±1` the orientation;
* `isOpen_openSector`: open sectors are open;
* `Triangle.angle`, `Triangle.angle_sum`: the angle `θ_xy` of the triangle at `vxy`, positive, and
  `θ_ab + θ_bc + θ_ca = π`.
-/

open Real

namespace Frohman.Unfold

open Frohman.Drums

/-! ### Complex exponentials -/

theorem exp_arg_congr {x y : ℝ} (h : x = y) :
    Complex.exp ((x : ℂ) * Complex.I) = Complex.exp ((y : ℂ) * Complex.I) := by rw [h]

theorem exp_mul_I_add (x y : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) * Complex.exp ((y : ℂ) * Complex.I) =
      Complex.exp (((x + y : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_add, Complex.ofReal_add, add_mul]

theorem conj_exp_mul_I (x : ℝ) :
    (starRingEnd ℂ) (Complex.exp ((x : ℂ) * Complex.I)) =
      Complex.exp (((-x : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  congr 1
  ring

theorem norm_exp_mul_I (x : ℝ) : ‖Complex.exp ((x : ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I x

/-! ### Reflections in polar coordinates -/

theorem refl_add (p q v w : ℂ) :
    refl p q (v + w) = refl p q v + (q - p) / (starRingEnd ℂ) (q - p) * (starRingEnd ℂ) w := by
  unfold refl
  rw [show v + w - p = (v - p) + w by ring, map_add]
  ring

theorem refl_polar {p q v : ℂ} {c γ : ℝ} (hc : c ≠ 0)
    (hqp : q - p = (c : ℂ) * Complex.exp ((γ : ℂ) * Complex.I)) (hv : refl p q v = v)
    (t φ : ℝ) :
    refl p q (v + (t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) =
      v + (t : ℂ) * Complex.exp (((2 * γ - φ : ℝ) : ℂ) * Complex.I) := by
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc
  have he : Complex.exp (((-γ : ℝ) : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have key : Complex.exp ((γ : ℂ) * Complex.I) / Complex.exp (((-γ : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((2 * γ : ℝ) : ℂ) * Complex.I) := by
    rw [div_eq_iff he, exp_mul_I_add]
    exact exp_arg_congr (by ring)
  rw [refl_add, hv, hqp]
  simp only [map_mul, Complex.conj_ofReal, conj_exp_mul_I]
  rw [mul_div_mul_left _ _ hc', key, mul_left_comm, exp_mul_I_add,
    exp_arg_congr (show 2 * γ + -φ = 2 * γ - φ by ring)]

/-! ### Isometries of the plane -/

theorem isometry_form {g : ℂ → ℂ} (hg : Isometry g) (v : ℂ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ((∀ w, g (v + w) = g v + u * w) ∨
      (∀ w, g (v + w) = g v + u * (starRingEnd ℂ) w)) := by
  obtain ⟨h, hh⟩ : ∃ h : ℂ → ℂ, ∀ w, h w = g (v + w) - g v := ⟨_, fun _ => rfl⟩
  have H2 : ∀ w z, ‖h w - h z‖ = ‖w - z‖ := by
    intro w z
    have := hg.dist_eq (v + w) (v + z)
    rw [Complex.dist_eq, Complex.dist_eq, show v + w - (v + z) = w - z by ring] at this
    rw [hh, hh, show g (v + w) - g v - (g (v + z) - g v) = g (v + w) - g (v + z) by ring]
    exact this
  have H1 : ∀ w, ‖h w‖ = ‖w‖ := by
    intro w
    have := hg.dist_eq (v + w) v
    rw [Complex.dist_eq, Complex.dist_eq, show v + w - v = w by ring] at this
    rw [hh]
    exact this
  have Hin : ∀ w z, (h w * (starRingEnd ℂ) (h z)).re = (w * (starRingEnd ℂ) z).re := by
    intro w z
    have e1 := Complex.normSq_sub (h w) (h z)
    have e2 := Complex.normSq_sub w z
    simp only [Complex.normSq_eq_norm_sq, H1, H2] at e1 e2
    linarith
  obtain ⟨u, hu1⟩ : ∃ u, h 1 = u := ⟨_, rfl⟩
  have hu : ‖u‖ = 1 := by rw [← hu1, H1, norm_one]
  have hcu : (starRingEnd ℂ) u * u = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hu]
    norm_num
  obtain ⟨k, hk⟩ : ∃ k : ℂ → ℂ, ∀ w, k w = (starRingEnd ℂ) u * h w := ⟨_, fun _ => rfl⟩
  have Hk : ∀ w z, (k w * (starRingEnd ℂ) (k z)).re = (w * (starRingEnd ℂ) z).re := by
    intro w z
    have : k w * (starRingEnd ℂ) (k z) =
        ((starRingEnd ℂ) u * u) * (h w * (starRingEnd ℂ) (h z)) := by
      rw [hk, hk, map_mul, Complex.conj_conj]
      ring
    rw [this, hcu, one_mul, Hin]
  have k1 : k 1 = 1 := by rw [hk, hu1, hcu]
  have hre : ∀ w, (k w).re = w.re := by
    intro w
    have := Hk w 1
    rwa [k1, map_one, mul_one, mul_one] at this
  have hkn : ∀ w, ‖k w‖ = ‖w‖ := by
    intro w
    rw [hk, norm_mul, Complex.norm_conj, hu, one_mul, H1]
  have hI : (k Complex.I).im * (k Complex.I).im = 1 := by
    have h2 : Complex.normSq (k Complex.I) = Complex.normSq Complex.I := by
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hkn]
    rw [Complex.normSq_apply, Complex.normSq_apply, hre, Complex.I_re, Complex.I_im] at h2
    linarith
  have hhk : ∀ w, g (v + w) = g v + u * k w := by
    intro w
    rw [hk, ← mul_assoc, mul_comm u ((starRingEnd ℂ) u), hcu, one_mul, hh]
    ring
  refine ⟨u, hu, ?_⟩
  rcases mul_self_eq_one_iff.1 hI with h1 | h1
  · left
    intro w
    rw [hhk]
    congr 2
    apply Complex.ext (hre w)
    have := Hk w Complex.I
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
      hre, h1] at this
    linarith
  · right
    intro w
    rw [hhk]
    congr 2
    apply Complex.ext
    · rw [hre, Complex.conj_re]
    · have := Hk w Complex.I
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
        hre, h1] at this
      rw [Complex.conj_im]
      linarith

/-! ### A triangle near a vertex -/

theorem trig_id (θ μ s : ℝ) (hs : s = 1 ∨ s = -1) :
    (Real.sin (θ - μ) : ℂ) + (Real.sin μ : ℂ) * Complex.exp (((s * θ : ℝ) : ℂ) * Complex.I) =
      (Real.sin θ : ℂ) * Complex.exp (((s * μ : ℝ) : ℂ) * Complex.I) := by
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    rcases hs with rfl | rfl
    · simp only [one_mul]
      rw [Real.sin_sub]
      ring
    · simp only [neg_one_mul, Real.cos_neg, Real.sin_neg]
      rw [Real.sin_sub]
      ring
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    rcases hs with rfl | rfl
    · simp only [one_mul]
      ring
    · simp only [neg_one_mul, Real.cos_neg, Real.sin_neg]
      ring

/-- Points of a triangle near a vertex, as affine combinations. -/
theorem hull_point {v A B : ℂ} {L₁ L₂ β s θ : ℝ} (hs : s = 1 ∨ s = -1) (hL₁ : 0 < L₁)
    (hL₂ : 0 < L₂) (hθ0 : 0 < θ) (hθπ : θ < π)
    (eA : A = (L₁ : ℂ) * Complex.exp ((β : ℂ) * Complex.I))
    (eB : B = (L₂ : ℂ) * Complex.exp (((β + s * θ : ℝ) : ℂ) * Complex.I)) :
    ∃ r > 0, ∀ t μ : ℝ, 0 < t → t < r → 0 ≤ μ → μ ≤ θ →
      ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 1 ∧
        v + (t : ℂ) * Complex.exp (((β + s * μ : ℝ) : ℂ) * Complex.I) =
          v + (a : ℂ) * A + (b : ℂ) * B := by
  have hS : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hm : 0 < min L₁ L₂ := lt_min hL₁ hL₂
  refine ⟨Real.sin θ * min L₁ L₂ / 2, by positivity, ?_⟩
  intro t μ ht htr hμ0 hμθ
  have hs1 : 0 ≤ Real.sin (θ - μ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hs2 : 0 ≤ Real.sin μ := Real.sin_nonneg_of_nonneg_of_le_pi hμ0 (by linarith)
  have hm1 : Real.sin θ * min L₁ L₂ ≤ Real.sin θ * L₁ :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) hS.le
  have hm2 : Real.sin θ * min L₁ L₂ ≤ Real.sin θ * L₂ :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) hS.le
  have hsin1 : t * Real.sin (θ - μ) ≤ t * 1 := mul_le_mul_of_nonneg_left (Real.sin_le_one _) ht.le
  have hsin2 : t * Real.sin μ ≤ t * 1 := mul_le_mul_of_nonneg_left (Real.sin_le_one _) ht.le
  have hp1 : 0 < Real.sin θ * L₁ := mul_pos hS hL₁
  have hp2 : 0 < Real.sin θ * L₂ := mul_pos hS hL₂
  refine ⟨t * Real.sin (θ - μ) / (Real.sin θ * L₁), t * Real.sin μ / (Real.sin θ * L₂),
    div_nonneg (mul_nonneg ht.le hs1) hp1.le, div_nonneg (mul_nonneg ht.le hs2) hp2.le, ?_, ?_⟩
  · have ha : t * Real.sin (θ - μ) / (Real.sin θ * L₁) ≤ 1 / 2 := by
      rw [div_le_iff₀ hp1]; linarith
    have hb : t * Real.sin μ / (Real.sin θ * L₂) ≤ 1 / 2 := by
      rw [div_le_iff₀ hp2]; linarith
    linarith
  · have hS' : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hS.ne'
    have hL₁' : (L₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hL₁.ne'
    have hL₂' : (L₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hL₂.ne'
    have hT := trig_id θ μ s hs
    rw [eA, eB, ← exp_mul_I_add β (s * μ), ← exp_mul_I_add β (s * θ)]
    push_cast
    have hcancel : (t : ℂ) / (Real.sin θ : ℂ) * (Real.sin θ : ℂ) = t := div_mul_cancel₀ _ hS'
    have e1 : (t : ℂ) * Real.sin (θ - μ) / (Real.sin θ * L₁) * L₁ =
        (t : ℂ) / Real.sin θ * Real.sin (θ - μ) := by
      rw [div_mul_eq_mul_div ((t : ℂ) * (Real.sin (θ - μ) : ℂ)) ((Real.sin θ : ℂ) * (L₁ : ℂ))
        (L₁ : ℂ), mul_div_mul_right _ _ hL₁']
      ring
    have e2 : (t : ℂ) * Real.sin μ / (Real.sin θ * L₂) * L₂ =
        (t : ℂ) / Real.sin θ * Real.sin μ := by
      rw [div_mul_eq_mul_div ((t : ℂ) * (Real.sin μ : ℂ)) ((Real.sin θ : ℂ) * (L₂ : ℂ))
        (L₂ : ℂ), mul_div_mul_right _ _ hL₂']
      ring
    have goal : (t : ℂ) * (Complex.exp ((β : ℂ) * Complex.I) *
          Complex.exp (((s * μ : ℝ) : ℂ) * Complex.I)) =
        ((t : ℂ) * Real.sin (θ - μ) / (Real.sin θ * L₁) * L₁) *
            Complex.exp ((β : ℂ) * Complex.I) +
          ((t : ℂ) * Real.sin μ / (Real.sin θ * L₂) * L₂) *
            (Complex.exp ((β : ℂ) * Complex.I) *
              Complex.exp (((s * θ : ℝ) : ℂ) * Complex.I)) := by
      rw [e1, e2]
      linear_combination (-(Complex.exp ((β : ℂ) * Complex.I) *
          Complex.exp (((s * μ : ℝ) : ℂ) * Complex.I))) * hcancel -
        ((t : ℂ) / Real.sin θ * Complex.exp ((β : ℂ) * Complex.I)) * hT
    push_cast at goal
    rw [goal]
    ring

/-! ### Open sectors are open -/

theorem isOpen_openSector (p : ℂ) (r φ₀ α : ℝ) : IsOpen (Frohman.openSector p r φ₀ α) := by
  rw [isOpen_iff_forall_mem_open]
  rintro z ⟨t, φ, ht, htr, hφ1, hφ2, rfl⟩
  set δ := min (min (φ - φ₀) (φ₀ + α - φ)) 1 with hδ
  have hδ0 : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδa : δ ≤ φ - φ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hδb : δ ≤ φ₀ + α - φ := (min_le_left _ _).trans (min_le_right _ _)
  set V : Set (ℝ × ℝ) := Set.Ioo 0 r ×ˢ Set.Ioo (-δ) δ with hV
  have hVo : IsOpen V := isOpen_Ioo.prod isOpen_Ioo
  have hVt : V ⊆ Complex.polarCoord.target := by
    rw [Complex.polarCoord_target]
    rintro ⟨a, b⟩ ⟨⟨ha, -⟩, hb1, hb2⟩
    refine ⟨ha, ?_, ?_⟩
    · have := Real.pi_gt_three; simp only at hb1 ⊢; linarith
    · have := Real.pi_gt_three; simp only at hb2 ⊢; linarith
  have hWo : IsOpen (Complex.polarCoord.symm '' V) :=
    Complex.polarCoord.symm.isOpen_image_of_subset_source hVo (by simpa using hVt)
  have hcont : Continuous fun w : ℂ =>
      (w - p) * Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) := by fun_prop
  have hpol : ∀ q : ℝ × ℝ, Complex.polarCoord.symm q =
      (q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I) := by
    intro q
    rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
  refine ⟨(fun w : ℂ => (w - p) * Complex.exp (((-φ : ℝ) : ℂ) * Complex.I)) ⁻¹'
      (Complex.polarCoord.symm '' V), ?_, hWo.preimage hcont, ?_⟩
  · rintro w ⟨⟨a, b⟩, ⟨⟨ha, har⟩, hb1, hb2⟩, hw⟩
    simp only [hpol] at hw
    refine ⟨a, φ + b, ha, har, ?_, ?_, ?_⟩
    · simp only at hb1; linarith
    · simp only at hb2; linarith
    · have he : Complex.exp ((φ : ℂ) * Complex.I) *
          Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) = 1 := by
        rw [exp_mul_I_add, show φ + -φ = 0 by ring, Complex.ofReal_zero, zero_mul,
          Complex.exp_zero]
      have hw' : w - p = (a : ℂ) * Complex.exp ((b : ℂ) * Complex.I) *
          Complex.exp ((φ : ℂ) * Complex.I) := by
        rw [hw]
        linear_combination -(w - p) * he
      rw [show w = p + (w - p) by ring, hw', mul_assoc, mul_comm (Complex.exp _), exp_mul_I_add]
  · refine ⟨(t, 0), ⟨⟨ht, htr⟩, by simp only; linarith, by simp only; linarith⟩, ?_⟩
    rw [hpol]
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
    rw [add_sub_cancel_left, mul_assoc, exp_mul_I_add, show φ + -φ = 0 by ring,
      Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]

/-! ### The angles of the triangle -/

namespace Triangle

variable (T : Triangle)

/-- The endpoint of side `x` other than the vertex `vxy`. -/
def other : Colour → Colour → ℂ
  | .a, .b => T.vca
  | .a, .c => T.vab
  | .b, .a => T.vbc
  | .b, .c => T.vab
  | .c, .a => T.vbc
  | .c, .b => T.vca
  | .a, .a => T.vca
  | .b, .b => T.vab
  | .c, .c => T.vbc

/-- The angle `θ_xy` of the triangle at the vertex `vxy`. -/
noncomputable def angle (x y : Colour) : ℝ :=
  EuclideanGeometry.angle (T.other x y) (T.vert x y) (T.other y x)

theorem vert_comm (x y : Colour) : T.vert y x = T.vert x y := by
  cases x <;> cases y <;> rfl

theorem angle_comm (x y : Colour) : T.angle y x = T.angle x y := by
  unfold angle
  rw [T.vert_comm, EuclideanGeometry.angle_comm]

theorem other_ne (x y : Colour) (h : x ≠ y) : T.other x y ≠ T.vert x y := by
  cases x <;> cases y <;> first
    | exact absurd rfl h
    | exact T.ne_ab_bc
    | exact T.ne_ab_bc.symm
    | exact T.ne_bc_ca
    | exact T.ne_bc_ca.symm
    | exact T.ne_ca_ab
    | exact T.ne_ca_ab.symm

/-- Side `x` runs along `other x y - vert x y`, in one direction or the other. -/
theorem ends_sub (x y : Colour) (h : x ≠ y) :
    (T.ends x).2 - (T.ends x).1 = T.other x y - T.vert x y ∨
      (T.ends x).2 - (T.ends x).1 = -(T.other x y - T.vert x y) := by
  cases x <;> cases y <;> first
    | exact absurd rfl h
    | (left; rfl)
    | (right; simp only [ends, other, vert]; ring)

theorem noncollinear : ¬ Collinear ℝ ({T.vab, T.vbc, T.vca} : Set ℂ) :=
  affineIndependent_iff_not_collinear_set.1 T.affineIndependent

theorem vertex_set (x y : Colour) (h : x ≠ y) :
    ({T.other x y, T.vert x y, T.other y x} : Set ℂ) = {T.vab, T.vbc, T.vca} := by
  cases x <;> cases y <;> first
    | exact absurd rfl h
    | rfl
    | (ext z; simp only [other, vert, Set.mem_insert_iff, Set.mem_singleton_iff] <;> tauto)

theorem angle_pos (x y : Colour) (h : x ≠ y) : 0 < T.angle x y := by
  unfold angle
  apply EuclideanGeometry.angle_pos_of_not_collinear
  rw [T.vertex_set x y h]
  exact T.noncollinear

theorem angle_lt_pi (x y : Colour) (h : x ≠ y) : T.angle x y < π := by
  unfold angle
  apply EuclideanGeometry.angle_lt_pi_of_not_collinear
  rw [T.vertex_set x y h]
  exact T.noncollinear

/-- **Angle sum.** `θ_ab + θ_bc + θ_ca = π`. -/
theorem angle_sum : T.angle .a .b + T.angle .b .c + T.angle .c .a = π :=
  EuclideanGeometry.angle_add_angle_add_angle_eq_pi T.vbc T.ne_ca_ab.symm

/-- **Local sector at a vertex.** -/
theorem local_sector (x y : Colour) (h : x ≠ y) :
    ∃ β s L₁ L₂ : ℝ, (s = 1 ∨ s = -1) ∧ 0 < L₁ ∧ 0 < L₂ ∧
      T.other x y - T.vert x y = (L₁ : ℂ) * Complex.exp ((β : ℂ) * Complex.I) ∧
      T.other y x - T.vert x y =
        (L₂ : ℂ) * Complex.exp (((β + s * T.angle x y : ℝ) : ℂ) * Complex.I) ∧
      ∃ r > 0, ∀ t μ : ℝ, 0 < t → t < r → 0 ≤ μ → μ ≤ T.angle x y →
        T.vert x y + (t : ℂ) * Complex.exp (((β + s * μ : ℝ) : ℂ) * Complex.I) ∈ T.tile := by
  set v := T.vert x y with hv
  set A := T.other x y - v with hAdef
  set B := T.other y x - v with hBdef
  have hA : A ≠ 0 := sub_ne_zero.2 (T.other_ne x y h)
  have hB : B ≠ 0 := by
    rw [hBdef, hv, ← T.vert_comm]
    exact sub_ne_zero.2 (T.other_ne y x (Ne.symm h))
  have hθ : T.angle x y = |Complex.arg (B / A)| := by
    unfold angle
    rw [EuclideanGeometry.angle, InnerProductGeometry.angle_comm, vsub_eq_sub, vsub_eq_sub,
      Complex.angle_eq_abs_arg hB hA]
  obtain ⟨s, hs, hsθ⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ s * T.angle x y = Complex.arg (B / A) := by
    rcases le_or_gt 0 (Complex.arg (B / A)) with h0 | h0
    · exact ⟨1, Or.inl rfl, by rw [hθ, abs_of_nonneg h0, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [hθ, abs_of_neg h0]; ring⟩
  have eA : A = ((‖A‖ : ℝ) : ℂ) * Complex.exp (((Complex.arg A : ℝ) : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I A).symm
  have hn : ‖B‖ = ‖B / A‖ * ‖A‖ := by
    rw [norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hA)]
  have eB : B = ((‖B‖ : ℝ) : ℂ) *
      Complex.exp (((Complex.arg A + s * T.angle x y : ℝ) : ℂ) * Complex.I) := by
    calc B = (B / A) * A := (div_mul_cancel₀ B hA).symm
      _ = (((‖B / A‖ : ℝ) : ℂ) * Complex.exp (((Complex.arg (B / A) : ℝ) : ℂ) * Complex.I)) *
            (((‖A‖ : ℝ) : ℂ) * Complex.exp (((Complex.arg A : ℝ) : ℂ) * Complex.I)) := by
          rw [Complex.norm_mul_exp_arg_mul_I, Complex.norm_mul_exp_arg_mul_I]
      _ = (((‖B / A‖ * ‖A‖ : ℝ)) : ℂ) *
            (Complex.exp (((Complex.arg A : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((Complex.arg (B / A) : ℝ) : ℂ) * Complex.I)) := by
          push_cast; ring
      _ = _ := by rw [← hn, exp_mul_I_add, hsθ]
  obtain ⟨r, hr, hpt⟩ := hull_point (v := v) hs (norm_pos_iff.2 hA) (norm_pos_iff.2 hB)
    (T.angle_pos x y h) (T.angle_lt_pi x y h) eA eB
  refine ⟨Complex.arg A, s, ‖A‖, ‖B‖, hs, norm_pos_iff.2 hA, norm_pos_iff.2 hB, eA, eB, r, hr, ?_⟩
  intro t μ ht htr hμ0 hμθ
  obtain ⟨a, b, ha, hb, hab, heq⟩ := hpt t μ ht htr hμ0 hμθ
  rw [heq]
  have hmem : ∀ z ∈ ({T.vab, T.vbc, T.vca} : Set ℂ), z ∈ T.tile :=
    fun z hz => subset_convexHull ℝ _ hz
  have hv' : v ∈ T.tile := T.vert_mem_tile x y
  have h1 : T.other x y ∈ T.tile := hmem _ (by
    rw [← T.vertex_set x y h]; exact Set.mem_insert _ _)
  have h2 : T.other y x ∈ T.tile := hmem _ (by
    rw [← T.vertex_set x y h]
    exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  have hc : Convex ℝ T.tile := convex_convexHull ℝ _
  have := hc.sum_mem (t := Finset.univ) (w := ![1 - a - b, a, b])
    (z := ![v, T.other x y, T.other y x])
    (by intro i _; fin_cases i <;> simp <;> linarith)
    (by simp [Fin.sum_univ_three]; ring)
    (by intro i _; fin_cases i <;> simpa)
  convert this using 1
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Complex.real_smul, hAdef, hBdef]
  push_cast
  ring

end Triangle

end Frohman.Unfold
