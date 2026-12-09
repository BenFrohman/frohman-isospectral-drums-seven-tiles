/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Mathlib

/-!
# Stage 1 of Theorem 1: the tile and gluing model

Setup section of `frohman_isospectral_drums.tex`: a cut-and-paste drum on seven tiles is a
graph on seven vertices whose three colour classes `a, b, c` are matchings, encoded by
involutions `σ_x` of `Fin 7`.  Its reflection matrices `A_x` have off-diagonal entry `1` when
tiles `i ≠ j` are glued along side `x`, and diagonal entry `-1` when side `x` of tile `i` is
on the Dirichlet boundary (a fixed point of `σ_x`).  Two drums form a transplantable pair if
some invertible `T` satisfies `T A_x = B_x T` for `x = a, b, c`.

Proved here:
* `Transplantable.similar`: transplantability makes the two triples of reflection operators
  simultaneously similar;
* `charpoly_conj`, `Transplantable.charpoly_eq`, `Transplantable.charpoly_lincomb`,
  `Transplantable.paper_filter`: equal characteristic polynomials of every `A_x` and of every
  linear combination, in particular of the three combinations used by the paper's filter;
* `pair0_transplantable` … `pair6_transplantable`: seven explicit transplantable pairs,
  each with an explicit integer intertwiner checked by the kernel.

Not proved here (later stages): that these seven are all the transplantable pairs among
the connected drums (classification), the planar unfolding, and the analytic statement that
transplantability gives equal Dirichlet spectra (cited, Bérard; Buser–Conway–Doyle–Semmler).
-/

namespace Frohman.Drums

/-- The three side types of the triangle. -/
inductive Colour
  | a
  | b
  | c
  deriving DecidableEq, Fintype, Repr

/-- A drum on seven tiles: for each side type an involution of the tiles (`σ x i = j ≠ i`:
tiles `i, j` glued along side `x`; `σ x i = i`: side `x` of tile `i` is boundary). -/
structure Drum where
  σ : Colour → Fin 7 → Fin 7
  invol : ∀ x i, σ x (σ x i) = i

/-- The reflection matrix `A_x` of a drum (integer form). -/
def Drum.mat (D : Drum) (x : Colour) : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of fun i j => if D.σ x i = j then (if j = i then -1 else 1) else 0

/-- The reflection matrix `A_x` over `ℚ`. -/
def Drum.matQ (D : Drum) (x : Colour) : Matrix (Fin 7) (Fin 7) ℚ :=
  (D.mat x).map (Int.castRingHom ℚ)

/-- Transplantable pair: an invertible `T` with `T A_x = B_x T` for `x = a, b, c`. -/
def Transplantable (D D' : Drum) : Prop :=
  ∃ T : Matrix (Fin 7) (Fin 7) ℚ, IsUnit T ∧ ∀ x, T * D.matQ x = D'.matQ x * T

/-- The linear combination `α A_a + β A_b + γ A_c`. -/
def Drum.lincomb (D : Drum) (α β γ : ℚ) : Matrix (Fin 7) (Fin 7) ℚ :=
  α • D.matQ .a + β • D.matQ .b + γ • D.matQ .c

/-- Conjugation by an invertible matrix preserves the characteristic polynomial. -/
theorem charpoly_conj (T : Matrix (Fin 7) (Fin 7) ℚ) (hT : IsUnit T)
    (A : Matrix (Fin 7) (Fin 7) ℚ) : (T * A * T⁻¹).charpoly = A.charpoly := by
  have h1 : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T ((Matrix.isUnit_iff_isUnit_det T).mp hT)
  let φ : Matrix (Fin 7) (Fin 7) ℚ →+* Matrix (Fin 7) (Fin 7) (Polynomial ℚ) :=
    (Polynomial.C : ℚ →+* Polynomial ℚ).mapMatrix
  have hcm : ∀ M : Matrix (Fin 7) (Fin 7) ℚ,
      M.charmatrix = Matrix.scalar (Fin 7) (Polynomial.X : Polynomial ℚ) - φ M := fun _ => rfl
  have hφ : φ T * φ T⁻¹ = 1 := by rw [← map_mul, h1, map_one]
  have hs : Matrix.scalar (Fin 7) (Polynomial.X : Polynomial ℚ) * φ T
      = φ T * Matrix.scalar (Fin 7) (Polynomial.X : Polynomial ℚ) :=
    (Matrix.scalar_commute _ (fun _ => Commute.all _ _) _).eq
  have hX : φ T * Matrix.scalar (Fin 7) (Polynomial.X : Polynomial ℚ) * φ T⁻¹
      = Matrix.scalar (Fin 7) (Polynomial.X : Polynomial ℚ) := by
    rw [← hs, mul_assoc, hφ, mul_one]
  have hc : (T * A * T⁻¹).charmatrix = φ T * A.charmatrix * φ T⁻¹ := by
    rw [hcm, hcm, map_mul, map_mul, mul_sub, sub_mul, hX]
  have hd : (φ T).det * (φ T⁻¹).det = 1 := by
    rw [← Matrix.det_mul, hφ, Matrix.det_one]
  unfold Matrix.charpoly
  rw [hc, Matrix.det_mul, Matrix.det_mul, mul_right_comm, hd, one_mul]

/-- Transplantability makes the reflection operators simultaneously similar. -/
theorem Transplantable.similar {D D' : Drum} (h : Transplantable D D') :
    ∃ T : Matrix (Fin 7) (Fin 7) ℚ, IsUnit T ∧ ∀ x, D'.matQ x = T * D.matQ x * T⁻¹ := by
  obtain ⟨T, hT, hx⟩ := h
  have h1 : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T ((Matrix.isUnit_iff_isUnit_det T).mp hT)
  refine ⟨T, hT, fun x => ?_⟩
  rw [hx x, Matrix.mul_assoc, h1, Matrix.mul_one]

/-- Transplantable drums have reflection matrices with equal characteristic polynomials. -/
theorem Transplantable.charpoly_eq {D D' : Drum} (h : Transplantable D D') (x : Colour) :
    (D.matQ x).charpoly = (D'.matQ x).charpoly := by
  obtain ⟨T, hT, hs⟩ := h.similar
  rw [hs x, charpoly_conj T hT]

/-- Transplantable drums: every linear combination `α A_a + β A_b + γ A_c` has the same
characteristic polynomial as `α B_a + β B_b + γ B_c`. -/
theorem Transplantable.charpoly_lincomb {D D' : Drum} (h : Transplantable D D')
    (α β γ : ℚ) : (D.lincomb α β γ).charpoly = (D'.lincomb α β γ).charpoly := by
  obtain ⟨T, hT, hs⟩ := h.similar
  have e : D'.lincomb α β γ = T * D.lincomb α β γ * T⁻¹ := by
    simp only [Drum.lincomb, hs, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul]
  rw [e, charpoly_conj T hT]

/-- The paper's necessary condition: `A_a + 2A_b + 5A_c`, `3A_a + A_b + 7A_c` and
`A_a + A_b + A_c` have the same characteristic polynomials as their counterparts. -/
theorem Transplantable.paper_filter {D D' : Drum} (h : Transplantable D D') :
    (D.lincomb 1 2 5).charpoly = (D'.lincomb 1 2 5).charpoly ∧
      (D.lincomb 3 1 7).charpoly = (D'.lincomb 3 1 7).charpoly ∧
      (D.lincomb 1 1 1).charpoly = (D'.lincomb 1 1 1).charpoly :=
  ⟨h.charpoly_lincomb 1 2 5, h.charpoly_lincomb 3 1 7, h.charpoly_lincomb 1 1 1⟩

/-- An integer intertwiner `T` with `T * U = c • 1`, `c ≠ 0`, gives a transplantable pair. -/
theorem transplantable_of_int {D D' : Drum} (T U : Matrix (Fin 7) (Fin 7) ℤ) (c : ℤ)
    (hc : c ≠ 0) (hTU : T * U = c • (1 : Matrix (Fin 7) (Fin 7) ℤ))
    (ha : T * D.mat .a = D'.mat .a * T) (hb : T * D.mat .b = D'.mat .b * T)
    (hcc : T * D.mat .c = D'.mat .c * T) : Transplantable D D' := by
  refine ⟨T.map (Int.castRingHom ℚ), ?_, ?_⟩
  · have hdet : T.det * U.det = c ^ 7 := by
      rw [← Matrix.det_mul, hTU, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
    have hT : T.det ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hdet
      exact pow_ne_zero 7 hc hdet.symm
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    have e : (T.map (Int.castRingHom ℚ)).det = Int.castRingHom ℚ T.det :=
      ((Int.castRingHom ℚ).map_det T).symm
    rw [e]
    simpa using hT
  · intro x
    cases x <;> unfold Drum.matQ <;> rw [← Matrix.map_mul, ← Matrix.map_mul]
    · rw [ha]
    · rw [hb]
    · rw [hcc]

/-- Transplantable pair 0: first drum. -/
def P0A : Drum := ⟨fun | .a => ![0, 1, 2, 4, 3, 6, 5] | .b => ![0, 2, 1, 3, 5, 4, 6] | .c => ![3, 1, 4, 0, 2, 5, 6], by decide +kernel⟩
/-- Transplantable pair 0: second drum. -/
def P0B : Drum := ⟨fun | .a => ![0, 1, 2, 4, 3, 6, 5] | .b => ![0, 3, 4, 1, 2, 5, 6] | .c => ![1, 0, 2, 5, 4, 3, 6], by decide +kernel⟩
/-- Intertwiner for pair 0 (integer form). -/
def P0T : Matrix (Fin 7) (Fin 7) ℤ :=
  !![-1, -1, 1, -1, 1, -1, 1; -1, 1, 1, -1, 1, 1, -1; 1, -1, -1, -1, 1, 1, -1; 1, 1, 1, 1, 1, 1, 1; -1, -1, -1, 1, 1, 1, 1; 1, -1, 1, 1, 1, -1, -1; -1, 1, -1, 1, 1, -1, -1]
/-- `P0T * P0U = (512) • 1` (`P0U` is the adjugate). -/
def P0U : Matrix (Fin 7) (Fin 7) ℤ :=
  !![0, -128, 128, 128, -128, 0, 0; 0, 0, 0, 128, -128, -128, 128; 0, 128, -128, 0, 0, 128, -128; -128, 0, -128, 0, 128, 128, 0; 128, 0, 128, 128, 0, 0, 128; -128, 128, 0, 0, 128, 0, -128; 128, -128, 0, 128, 0, -128, 0]
theorem pair0_transplantable : Transplantable P0A P0B :=
  transplantable_of_int P0T P0U (512) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Transplantable pair 1: first drum. -/
def P1A : Drum := ⟨fun | .a => ![0, 1, 2, 4, 3, 6, 5] | .b => ![0, 2, 1, 3, 5, 4, 6] | .c => ![3, 1, 5, 0, 4, 2, 6], by decide +kernel⟩
/-- Transplantable pair 1: second drum. -/
def P1B : Drum := ⟨fun | .a => ![0, 1, 2, 4, 3, 6, 5] | .b => ![0, 3, 4, 1, 2, 5, 6] | .c => ![3, 5, 2, 0, 4, 1, 6], by decide +kernel⟩
/-- Intertwiner for pair 1 (integer form). -/
def P1T : Matrix (Fin 7) (Fin 7) ℤ :=
  !![-1, 1, -1, -1, 1, -1, 1; 1, -1, -1, 1, -1, -1, 1; -1, 1, 1, 1, -1, -1, 1; -1, -1, -1, -1, -1, -1, -1; 1, 1, 1, -1, -1, -1, -1; 1, 1, -1, 1, 1, -1, -1; -1, -1, 1, 1, 1, -1, -1]
/-- `P1T * P1U = (-512) • 1` (`P1U` is the adjugate). -/
def P1U : Matrix (Fin 7) (Fin 7) ℤ :=
  !![0, -128, 128, 128, -128, 0, 0; 0, 128, -128, 0, 0, -128, 128; 0, 0, 0, 128, -128, 128, -128; 128, 0, -128, 0, 128, -128, 0; -128, 0, 128, 128, 0, 0, -128; 128, 128, 0, 0, 128, 0, 128; -128, -128, 0, 128, 0, 128, 0]
theorem pair1_transplantable : Transplantable P1A P1B :=
  transplantable_of_int P1T P1U (-512) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Transplantable pair 2: first drum. -/
def P2A : Drum := ⟨fun | .a => ![0, 1, 2, 4, 3, 6, 5] | .b => ![0, 2, 1, 3, 5, 4, 6] | .c => ![4, 1, 3, 2, 0, 5, 6], by decide +kernel⟩
/-- Transplantable pair 2: second drum. -/
def P2B : Drum := ⟨fun | .a => ![0, 1, 2, 4, 3, 6, 5] | .b => ![0, 3, 4, 1, 2, 5, 6] | .c => ![1, 0, 2, 3, 5, 4, 6], by decide +kernel⟩
/-- Intertwiner for pair 2 (integer form). -/
def P2T : Matrix (Fin 7) (Fin 7) ℤ :=
  !![1, 1, -1, -1, 1, -1, 1; 1, -1, -1, -1, 1, 1, -1; -1, 1, 1, -1, 1, 1, -1; -1, -1, -1, 1, 1, 1, 1; 1, 1, 1, 1, 1, 1, 1; 1, -1, 1, 1, 1, -1, -1; -1, 1, -1, 1, 1, -1, -1]
/-- `P2T * P2U = (512) • 1` (`P2U` is the adjugate). -/
def P2U : Matrix (Fin 7) (Fin 7) ℤ :=
  !![0, 128, -128, -128, 128, 0, 0; 0, 0, 0, -128, 128, -128, 128; 0, -128, 128, 0, 0, 128, -128; -128, 0, -128, 0, 128, 0, 128; 128, 0, 128, 128, 0, 128, 0; -128, 128, 0, 0, 128, -128, 0; 128, -128, 0, 128, 0, 0, -128]
theorem pair2_transplantable : Transplantable P2A P2B :=
  transplantable_of_int P2T P2U (512) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Transplantable pair 3: first drum. -/
def P3A : Drum := ⟨fun | .a => ![0, 1, 2, 4, 3, 6, 5] | .b => ![0, 2, 1, 3, 5, 4, 6] | .c => ![4, 1, 6, 3, 0, 5, 2], by decide +kernel⟩
/-- Transplantable pair 3: second drum. -/
def P3B : Drum := ⟨fun | .a => ![0, 1, 2, 4, 3, 6, 5] | .b => ![0, 3, 4, 1, 2, 5, 6] | .c => ![3, 1, 5, 0, 4, 2, 6], by decide +kernel⟩
/-- Intertwiner for pair 3 (integer form). -/
def P3T : Matrix (Fin 7) (Fin 7) ℤ :=
  !![1, -1, 1, -1, 1, -1, 1; -1, 1, 1, -1, 1, 1, -1; 1, -1, -1, -1, 1, 1, -1; 1, 1, 1, 1, 1, 1, 1; -1, -1, -1, 1, 1, 1, 1; 1, 1, -1, 1, 1, -1, -1; -1, -1, 1, 1, 1, -1, -1]
/-- `P3T * P3U = (-512) • 1` (`P3U` is the adjugate). -/
def P3U : Matrix (Fin 7) (Fin 7) ℤ :=
  !![0, 128, -128, -128, 128, 0, 0; 0, -128, 128, 0, 0, -128, 128; 0, 0, 0, -128, 128, 128, -128; 128, 128, 0, -128, 0, 0, -128; -128, -128, 0, 0, -128, -128, 0; 128, 0, -128, -128, 0, 128, 0; -128, 0, 128, 0, -128, 0, 128]
theorem pair3_transplantable : Transplantable P3A P3B :=
  transplantable_of_int P3T P3U (-512) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Transplantable pair 4: first drum. -/
def P4A : Drum := ⟨fun | .a => ![0, 1, 2, 4, 3, 6, 5] | .b => ![0, 3, 5, 1, 4, 2, 6] | .c => ![1, 0, 2, 3, 5, 4, 6], by decide +kernel⟩
/-- Transplantable pair 4: second drum. -/
def P4B : Drum := ⟨fun | .a => ![0, 1, 2, 4, 3, 6, 5] | .b => ![0, 3, 5, 1, 4, 2, 6] | .c => ![3, 1, 4, 0, 2, 5, 6], by decide +kernel⟩
/-- Intertwiner for pair 4 (integer form). -/
def P4T : Matrix (Fin 7) (Fin 7) ℤ :=
  !![-1, -1, 1, 1, -1, -1, 1; 1, -1, -1, -1, 1, -1, 1; 1, 1, -1, 1, -1, -1, 1; -1, -1, -1, -1, -1, -1, -1; 1, 1, 1, -1, -1, -1, -1; -1, 1, -1, 1, 1, -1, -1; 1, -1, 1, 1, 1, -1, -1]
/-- `P4T * P4U = (-512) • 1` (`P4U` is the adjugate). -/
def P4U : Matrix (Fin 7) (Fin 7) ℤ :=
  !![128, 0, -128, 0, 0, 128, -128; 0, 0, 0, 128, -128, -128, 128; -128, 0, 128, 128, -128, 0, 0; 0, 128, -128, 0, 128, 0, -128; 0, -128, 128, 128, 0, -128, 0; 128, 128, 0, 0, 128, 128, 0; -128, -128, 0, 128, 0, 0, 128]
theorem pair4_transplantable : Transplantable P4A P4B :=
  transplantable_of_int P4T P4U (-512) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Transplantable pair 5: first drum. -/
def P5A : Drum := ⟨fun | .a => ![0, 1, 2, 4, 3, 6, 5] | .b => ![0, 3, 5, 1, 4, 2, 6] | .c => ![1, 0, 2, 6, 4, 5, 3], by decide +kernel⟩
/-- Transplantable pair 5: second drum. -/
def P5B : Drum := ⟨fun | .a => ![0, 1, 2, 4, 3, 6, 5] | .b => ![0, 3, 5, 1, 4, 2, 6] | .c => ![4, 1, 3, 2, 0, 5, 6], by decide +kernel⟩
/-- Intertwiner for pair 5 (integer form). -/
def P5T : Matrix (Fin 7) (Fin 7) ℤ :=
  !![-1, -1, 1, 1, -1, -1, 1; -1, 1, 1, 1, -1, 1, -1; 1, 1, -1, 1, -1, -1, 1; 1, 1, 1, 1, 1, 1, 1; -1, -1, -1, 1, 1, 1, 1; -1, 1, -1, 1, 1, -1, -1; 1, -1, 1, 1, 1, -1, -1]
/-- `P5T * P5U = (512) • 1` (`P5U` is the adjugate). -/
def P5U : Matrix (Fin 7) (Fin 7) ℤ :=
  !![-128, 0, 128, 0, 0, -128, 128; 0, 0, 0, 128, -128, 128, -128; 128, 0, -128, 128, -128, 0, 0; 0, 128, 128, 0, 128, 0, 128; 0, -128, -128, 128, 0, 128, 0; -128, 128, 0, 0, 128, -128, 0; 128, -128, 0, 128, 0, 0, -128]
theorem pair5_transplantable : Transplantable P5A P5B :=
  transplantable_of_int P5T P5U (512) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Transplantable pair 6: first drum. -/
def P6A : Drum := ⟨fun | .a => ![0, 1, 2, 4, 3, 6, 5] | .b => ![0, 3, 5, 1, 4, 2, 6] | .c => ![3, 6, 2, 0, 4, 5, 1], by decide +kernel⟩
/-- Transplantable pair 6: second drum. -/
def P6B : Drum := ⟨fun | .a => ![0, 1, 2, 4, 3, 6, 5] | .b => ![0, 3, 5, 1, 4, 2, 6] | .c => ![4, 5, 2, 3, 0, 1, 6], by decide +kernel⟩
/-- Intertwiner for pair 6 (integer form). -/
def P6T : Matrix (Fin 7) (Fin 7) ℤ :=
  !![-1, 1, 1, -1, 1, -1, 1; -1, -1, 1, -1, 1, 1, -1; 1, -1, -1, -1, 1, -1, 1; 1, -1, 1, -1, -1, 1, 1; -1, 1, -1, -1, -1, 1, 1; -1, -1, -1, -1, -1, -1, -1; 1, 1, 1, -1, -1, -1, -1]
/-- `P6T * P6U = (-512) • 1` (`P6U` is the adjugate). -/
def P6U : Matrix (Fin 7) (Fin 7) ℤ :=
  !![128, 0, -128, 0, 0, 128, -128; 0, 0, 0, 128, -128, 128, -128; -128, 0, 128, -128, 128, 0, 0; 0, 128, 128, 0, 128, 0, 128; 0, -128, -128, 128, 0, 128, 0; 128, -128, 0, 0, -128, 128, 0; -128, 128, 0, -128, 0, 0, 128]
theorem pair6_transplantable : Transplantable P6A P6B :=
  transplantable_of_int P6T P6U (-512) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The seven transplantable pairs on seven tiles, each with a kernel-checked intertwiner. -/
theorem seven_pairs_transplantable :
    Transplantable P0A P0B ∧ Transplantable P1A P1B ∧ Transplantable P2A P2B ∧
      Transplantable P3A P3B ∧ Transplantable P4A P4B ∧ Transplantable P5A P5B ∧
      Transplantable P6A P6B :=
  ⟨pair0_transplantable, pair1_transplantable, pair2_transplantable, pair3_transplantable,
    pair4_transplantable, pair5_transplantable, pair6_transplantable⟩

end Frohman.Drums
