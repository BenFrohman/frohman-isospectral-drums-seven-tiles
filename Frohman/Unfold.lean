/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Mathlib
import Frohman.Drums

/-!
# Stage 3 of Theorem 1: planar unfolding of a seven-tile drum

The plane is `ℂ`.  A tile is a copy of a reference triangle `T` with vertices `vab, vbc, vca`
(`vxy` is the vertex where side `x` meets side `y`).  Side `a` joins `vca` and `vab`, side `b`
joins `vab` and `vbc`, side `c` joins `vbc` and `vca`.

An *unfolding* of a drum places tile `i` as `g i '' T.tile` for an isometry `g i` of the plane,
so that whenever tiles `i ≠ j = σ_x i` are glued along side `x`, tile `j` is the mirror image of
tile `i` across their common side: `g j = g i ∘ ρ_x`, with `ρ_x` the reflection of the plane in
the line through side `x` of `T`.  The domain is the interior of the union of the seven tiles,
as in the paper's conventions, and the unfolding is *embedded* when distinct tiles have
disjoint interiors (the tiles are glued without overlap).

Proved here:
* `refl`, the reflection in the line through two distinct points, is an involutive isometry
  that fixes that line pointwise (`refl_refl`, `refl_dist`, `refl_isometry`, `refl_line`,
  `refl_fix_segment`);
* `Unfolding.glued_side`: glued tiles share the gluing side (as a set in the plane).
-/

namespace Frohman.Unfold

open Frohman.Drums

/-- Reflection of the plane in the line through `p` and `q`:
`z ↦ p + ((q - p) / conj (q - p)) · conj (z - p)`. -/
noncomputable def refl (p q z : ℂ) : ℂ :=
  p + (q - p) / (starRingEnd ℂ) (q - p) * (starRingEnd ℂ) (z - p)

theorem refl_line (p q : ℂ) (h : p ≠ q) (t : ℝ) :
    refl p q (p + t * (q - p)) = p + t * (q - p) := by
  have h2 : (starRingEnd ℂ) (q - p) ≠ 0 := (map_ne_zero _).2 (sub_ne_zero.2 h.symm)
  simp only [refl, add_sub_cancel_left, map_mul, Complex.conj_ofReal]
  field_simp
  ring

theorem refl_refl (p q : ℂ) (h : p ≠ q) (z : ℂ) : refl p q (refl p q z) = z := by
  have h1 : q - p ≠ 0 := sub_ne_zero.2 h.symm
  have h2 : (starRingEnd ℂ) (q - p) ≠ 0 := (map_ne_zero _).2 h1
  simp only [refl, add_sub_cancel_left, map_mul, map_div₀, Complex.conj_conj]
  field_simp
  ring

theorem refl_dist (p q : ℂ) (h : p ≠ q) (z w : ℂ) :
    dist (refl p q z) (refl p q w) = dist z w := by
  have h1 : q - p ≠ 0 := sub_ne_zero.2 h.symm
  have hu : ‖(q - p) / (starRingEnd ℂ) (q - p)‖ = 1 := by
    rw [norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.2 h1)]
  have e : refl p q z - refl p q w =
      (q - p) / (starRingEnd ℂ) (q - p) * (starRingEnd ℂ) (z - w) := by
    simp only [refl, map_sub]
    ring
  rw [dist_eq_norm, dist_eq_norm, e, norm_mul, hu, one_mul, Complex.norm_conj]

theorem refl_isometry (p q : ℂ) (h : p ≠ q) : Isometry (refl p q) :=
  Isometry.of_dist_eq (refl_dist p q h)

theorem refl_fix_segment (p q : ℂ) (h : p ≠ q) : ∀ z ∈ segment ℝ p q, refl p q z = z := by
  intro z hz
  rw [segment_eq_image'] at hz
  obtain ⟨t, -, rfl⟩ := hz
  simp only [Complex.real_smul]
  exact refl_line p q h t

/-- The reference triangle: vertices `vab, vbc, vca`, not collinear. -/
structure Triangle where
  vab : ℂ
  vbc : ℂ
  vca : ℂ
  ne_ab_bc : vab ≠ vbc
  ne_bc_ca : vbc ≠ vca
  ne_ca_ab : vca ≠ vab
  affineIndependent : AffineIndependent ℝ ![vab, vbc, vca]

namespace Triangle

variable (T : Triangle)

/-- The two endpoints of side `x`. -/
def ends : Colour → ℂ × ℂ
  | .a => (T.vca, T.vab)
  | .b => (T.vab, T.vbc)
  | .c => (T.vbc, T.vca)

theorem ends_ne (x : Colour) : (T.ends x).1 ≠ (T.ends x).2 := by
  cases x
  · exact T.ne_ca_ab
  · exact T.ne_ab_bc
  · exact T.ne_bc_ca

/-- Side `x` of the triangle, a closed segment. -/
def side (x : Colour) : Set ℂ := segment ℝ (T.ends x).1 (T.ends x).2

/-- The closed triangle. -/
def tile : Set ℂ := convexHull ℝ {T.vab, T.vbc, T.vca}

/-- Reflection in the line through side `x`. -/
noncomputable def sideRefl (x : Colour) : ℂ → ℂ := refl (T.ends x).1 (T.ends x).2

theorem sideRefl_sideRefl (x : Colour) (z : ℂ) : T.sideRefl x (T.sideRefl x z) = z :=
  refl_refl _ _ (T.ends_ne x) z

theorem sideRefl_isometry (x : Colour) : Isometry (T.sideRefl x) :=
  refl_isometry _ _ (T.ends_ne x)

theorem sideRefl_fix (x : Colour) : ∀ z ∈ T.side x, T.sideRefl x z = z :=
  refl_fix_segment _ _ (T.ends_ne x)

theorem sideRefl_image_side (x : Colour) : T.sideRefl x '' T.side x = T.side x :=
  (Set.EqOn.image_eq (f₂ := id) (T.sideRefl_fix x)).trans (Set.image_id _)

end Triangle

/-- A planar unfolding of the drum `Dr` with tile `T`: tile `i` is `g i '' T.tile`, each `g i`
an isometry, and tiles glued along side `x` are mirror images across that side. -/
structure Unfolding (Dr : Drum) (T : Triangle) where
  g : Fin 7 → ℂ → ℂ
  isometry : ∀ i, Isometry (g i)
  glue : ∀ x i, Dr.σ x i ≠ i → g (Dr.σ x i) = g i ∘ T.sideRefl x

namespace Unfolding

variable {Dr : Drum} {T : Triangle} (U : Unfolding Dr T)

/-- Tile `i` placed in the plane. -/
def tile (i : Fin 7) : Set ℂ := U.g i '' T.tile

/-- The domain: the interior of the union of the seven tiles. -/
def domain : Set ℂ := interior (⋃ i, U.tile i)

theorem isOpen_domain : IsOpen U.domain := isOpen_interior

/-- The unfolding is embedded: distinct tiles have disjoint interiors. -/
def Embedded : Prop := ∀ i j, i ≠ j → interior (U.tile i) ∩ interior (U.tile j) = ∅

/-- Glued tiles share the gluing side. -/
theorem glued_side {x : Colour} {i : Fin 7} (h : Dr.σ x i ≠ i) :
    U.g (Dr.σ x i) '' T.side x = U.g i '' T.side x := by
  rw [U.glue x i h, Set.image_comp, T.sideRefl_image_side x]

end Unfolding

end Frohman.Unfold
