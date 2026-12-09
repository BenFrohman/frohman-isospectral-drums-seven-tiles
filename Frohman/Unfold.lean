/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Mathlib
import Frohman.Drums
import Frohman.Classify.Defs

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
* `Unfolding.glued_side`: glued tiles share the gluing side (as a set in the plane);
* `Unfolding.isClosed_union`, `Unfolding.frontier_domain_subset`: the tiles are compact, their
  union is closed, and the boundary of the domain lies in it;
* `Unfolding.glue_point`: glued tiles agree pointwise on the gluing side;
* `Unfolding.unique`: for a connected drum the unfolding is determined by one tile;
* `Unfolding.comp_vertex`, `Unfolding.vertex_mem_tile`: all tiles of an `xy`-component carry
  the image of the vertex `vxy` at one common point of the plane.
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
  unfold refl
  rw [add_sub_cancel_left, map_mul, Complex.conj_ofReal, mul_comm (t : ℂ) ((starRingEnd ℂ) (q - p)),
    ← mul_assoc, div_mul_cancel₀ _ h2, mul_comm]

theorem refl_refl (p q : ℂ) (h : p ≠ q) (z : ℂ) : refl p q (refl p q z) = z := by
  have h1 : q - p ≠ 0 := sub_ne_zero.2 h.symm
  have h2 : (starRingEnd ℂ) (q - p) ≠ 0 := (map_ne_zero _).2 h1
  have key : (q - p) / (starRingEnd ℂ) (q - p) *
      (starRingEnd ℂ) ((q - p) / (starRingEnd ℂ) (q - p)) = 1 := by
    rw [map_div₀, Complex.conj_conj, div_mul_div_comm,
      mul_comm ((starRingEnd ℂ) (q - p)) (q - p), div_self (mul_ne_zero h1 h2)]
  unfold refl
  rw [add_sub_cancel_left, map_mul, Complex.conj_conj, ← mul_assoc, key, one_mul]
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

/-- The vertex where sides `x` and `y` meet (`x ≠ y`; the diagonal values are unused). -/
def vert : Colour → Colour → ℂ
  | .a, .b => T.vab
  | .b, .a => T.vab
  | .b, .c => T.vbc
  | .c, .b => T.vbc
  | .c, .a => T.vca
  | .a, .c => T.vca
  | .a, .a => T.vab
  | .b, .b => T.vbc
  | .c, .c => T.vca

theorem vert_mem_side_left {x y : Colour} (h : x ≠ y) : T.vert x y ∈ T.side x := by
  cases x <;> cases y <;> simp only [side, ends, vert] <;>
    first
    | exact absurd rfl h
    | exact left_mem_segment ℝ _ _
    | exact right_mem_segment ℝ _ _

theorem vert_mem_side_right {x y : Colour} (h : x ≠ y) : T.vert x y ∈ T.side y := by
  cases x <;> cases y <;> simp only [side, ends, vert] <;>
    first
    | exact absurd rfl h
    | exact left_mem_segment ℝ _ _
    | exact right_mem_segment ℝ _ _

theorem isCompact_tile : IsCompact T.tile :=
  (((Set.finite_singleton T.vca).insert T.vbc).insert T.vab).isCompact_convexHull

theorem vert_mem_tile (x y : Colour) : T.vert x y ∈ T.tile := by
  apply subset_convexHull
  cases x <;> cases y <;> simp [vert]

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

theorem isCompact_tile (i : Fin 7) : IsCompact (U.tile i) :=
  T.isCompact_tile.image (U.isometry i).continuous

/-- The union of the seven tiles is closed. -/
theorem isClosed_union : IsClosed (⋃ i, U.tile i) :=
  isClosed_iUnion_of_finite fun i => (U.isCompact_tile i).isClosed

theorem domain_subset_union : U.domain ⊆ ⋃ i, U.tile i := interior_subset

/-- The closure, hence the boundary, of the domain lies in the union of the tiles. -/
theorem closure_domain_subset : closure U.domain ⊆ ⋃ i, U.tile i :=
  closure_minimal U.domain_subset_union U.isClosed_union

theorem frontier_domain_subset : frontier U.domain ⊆ ⋃ i, U.tile i :=
  frontier_subset_closure.trans U.closure_domain_subset

/-- The unfolding is embedded: distinct tiles have disjoint interiors. -/
def Embedded : Prop := ∀ i j, i ≠ j → interior (U.tile i) ∩ interior (U.tile j) = ∅

/-- Glued tiles share the gluing side. -/
theorem glued_side {x : Colour} {i : Fin 7} (h : Dr.σ x i ≠ i) :
    U.g (Dr.σ x i) '' T.side x = U.g i '' T.side x := by
  rw [U.glue x i h, Set.image_comp, T.sideRefl_image_side x]

/-- Glued tiles agree pointwise on the gluing side (also for a boundary side, trivially). -/
theorem glue_point (x : Colour) (i : Fin 7) {z : ℂ} (hz : z ∈ T.side x) :
    U.g (Dr.σ x i) z = U.g i z := by
  by_cases h : Dr.σ x i = i
  · rw [h]
  · rw [U.glue x i h, Function.comp_apply, T.sideRefl_fix x z hz]

/-- For a connected drum, an unfolding is determined by the placement of one tile. -/
theorem unique (hc : Frohman.Classify.Connected Dr) (V : Unfolding Dr T) (i₀ : Fin 7)
    (h : U.g i₀ = V.g i₀) : U.g = V.g := by
  classical
  have hS : (Finset.univ.filter fun i => U.g i = V.g i) = Finset.univ := by
    apply hc
    · exact ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
    · intro x i hi
      have hi' : U.g i = V.g i := (Finset.mem_filter.1 hi).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      by_cases hx : Dr.σ x i = i
      · rw [hx]; exact hi'
      · rw [U.glue x i hx, V.glue x i hx, hi']
  funext i
  have hi : i ∈ Finset.univ.filter fun i => U.g i = V.g i := by
    rw [hS]; exact Finset.mem_univ i
  exact (Finset.mem_filter.1 hi).2

theorem iter_vertex {x y : Colour} (hxy : x ≠ y) (i : Fin 7) (n : ℕ) :
    ∀ j ∈ (Frohman.Classify.fstep Dr.σ x y)^[n] {i},
      U.g j (T.vert x y) = U.g i (T.vert x y) := by
  induction n with
  | zero =>
    intro j hj
    rw [Function.iterate_zero_apply, Finset.mem_singleton] at hj
    rw [hj]
  | succ n ih =>
    intro j hj
    rw [Function.iterate_succ_apply'] at hj
    simp only [Frohman.Classify.fstep, Finset.mem_union, Finset.mem_image] at hj
    rcases hj with (hj | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩
    · exact ih j hj
    · rw [U.glue_point x k (T.vert_mem_side_left hxy)]
      exact ih k hk
    · rw [U.glue_point y k (T.vert_mem_side_right hxy)]
      exact ih k hk

/-- All tiles of the `xy`-component of tile `i` send the vertex `vxy` to the same point. -/
theorem comp_vertex {x y : Colour} (hxy : x ≠ y) (i : Fin 7) :
    ∀ j ∈ Frohman.Classify.comp Dr.σ x y i, U.g j (T.vert x y) = U.g i (T.vert x y) :=
  U.iter_vertex hxy i 6

/-- Hence that common point lies in every tile of the component. -/
theorem vertex_mem_tile {x y : Colour} (hxy : x ≠ y) (i : Fin 7) :
    ∀ j ∈ Frohman.Classify.comp Dr.σ x y i, U.g i (T.vert x y) ∈ U.tile j := by
  intro j hj
  rw [← U.comp_vertex hxy i j hj]
  exact Set.mem_image_of_mem _ (T.vert_mem_tile x y)

end Unfolding

end Frohman.Unfold
