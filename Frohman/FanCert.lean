/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Mathlib
import Frohman.FanWalk
import Frohman.Classify.Defs

/-!
# Stage 5: fan certificates for the fourteen drums

* `pair_walks`: in each of the fourteen drums of the seven pairs, every largest two-colour
  component is traversed by a fan walk from an unglued side (kernel-checked);
* `hasFanWalk_iso`, `allFanWalks_iso`: fan walks are invariant under relabelling;
* `certifiedFans_of_walks`: an unfolded drum with certified fan triple and full fan walks, whose
  unglued sides lie on the boundary, satisfies `SevenTileCertifiedFans`.
-/

open Real

namespace Frohman.Unfold

open Frohman.Drums Frohman.Classify

/-- The largest `xy`-components of `σ` are traversed by a fan walk from an unglued side. -/
def HasFanWalk (σ : Sig) (x y : Colour) : Prop :=
  ∃ i : Fin 7, WalkOK σ x y i (fanLen σ x y - 1) ∨ WalkOK σ y x i (fanLen σ x y - 1)

instance (σ : Sig) (x y : Colour) : Decidable (HasFanWalk σ x y) := by
  unfold HasFanWalk; infer_instance

/-- Fan walks for the three pairs of side types. -/
def AllFanWalks (σ : Sig) : Prop :=
  HasFanWalk σ .a .b ∧ HasFanWalk σ .b .c ∧ HasFanWalk σ .c .a

instance (σ : Sig) : Decidable (AllFanWalks σ) := by
  unfold AllFanWalks; infer_instance

/-- The fourteen drums of the seven pairs have fan walks of full length (kernel-checked). -/
theorem pair_walks : ∀ k : Fin 7, AllFanWalks (pairA k).σ ∧ AllFanWalks (pairB k).σ := by
  decide +kernel

section iso

variable {σ τ : Sig} {p : Equiv.Perm (Fin 7)} (hp : ∀ x i, τ x (p i) = p (σ x i))
include hp

theorem walk_iso (x y : Colour) (i : Fin 7) (n : ℕ) :
    walk τ x y (p i) n = (p (walk σ x y i n).1, (walk σ x y i n).2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases hb : (walk σ x y i n).2
    · have hb' : (walk τ x y (p i) n).2 = false := by rw [ih]; exact hb
      rw [walk_succ_false hb, walk_succ_false hb', ih]
      simp [hp]
    · have hb' : (walk τ x y (p i) n).2 = true := by rw [ih]; exact hb
      rw [walk_succ_true hb, walk_succ_true hb', ih]
      simp [hp]

theorem walkOK_iso {x y : Colour} {i : Fin 7} {m : ℕ} (h : WalkOK σ x y i m) :
    WalkOK τ x y (p i) m := by
  refine ⟨by rw [hp, h.1], fun n hn => ?_⟩
  rw [walk_iso hp]
  dsimp only
  rw [hp]
  exact fun e => h.2 n hn (p.injective e)

theorem hasFanWalk_iso {x y : Colour} (h : HasFanWalk σ x y) : HasFanWalk τ x y := by
  obtain ⟨i, hi | hi⟩ := h
  · exact ⟨p i, Or.inl (by rw [fanLen_iso hp]; exact walkOK_iso hp hi)⟩
  · exact ⟨p i, Or.inr (by rw [fanLen_iso hp]; exact walkOK_iso hp hi)⟩

end iso

theorem allFanWalks_iso {σ τ : Sig} (h : IsoS σ τ) (hw : AllFanWalks σ) : AllFanWalks τ := by
  obtain ⟨p, hp⟩ := h
  exact ⟨hasFanWalk_iso hp hw.1, hasFanWalk_iso hp hw.2.1, hasFanWalk_iso hp hw.2.2⟩

theorem corner_of_hasFanWalk {Dr : Drum} {T : Triangle} (U : Unfolding Dr T)
    (hU : U.BoundarySides) {x y : Colour} (hxy : x ≠ y) (h : HasFanWalk Dr.σ x y)
    (hK : 1 ≤ fanLen Dr.σ x y) :
    ∃ p ∈ frontier U.domain, ∃ r > 0, ∃ φ₀ : ℝ,
      Frohman.openSector p r φ₀ ((fanLen Dr.σ x y : ℝ) * T.angle x y) ⊆ U.domain := by
  obtain ⟨i, hi | hi⟩ := h
  · have := U.corner_of_walk hU hxy hi
    rwa [Nat.sub_add_cancel hK] at this
  · have := U.corner_of_walk hU (Ne.symm hxy) hi
    rwa [Nat.sub_add_cancel hK, T.angle_comm] at this

/-- The fan data of an unfolded drum with certified fan triple and full fan walks. -/
theorem certifiedFans_of_walks {Dr : Drum} {T : Triangle} (U : Unfolding Dr T)
    (hU : U.BoundarySides) (hc : fanTriple Dr.σ ∈ Frohman.certifiedTriples)
    (hw : AllFanWalks Dr.σ) : Frohman.SevenTileCertifiedFans U.domain := by
  have hK : 1 ≤ fanLen Dr.σ .a .b ∧ 1 ≤ fanLen Dr.σ .b .c ∧ 1 ≤ fanLen Dr.σ .c .a := by
    unfold fanTriple at hc
    simp only [Frohman.certifiedTriples, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff,
      or_false] at hc
    omega
  exact ⟨⟨T.angle .a .b, T.angle .b .c, T.angle .c .a, T.angle_pos _ _ (by decide),
    T.angle_pos _ _ (by decide), T.angle_pos _ _ (by decide), T.angle_sum,
    fanLen Dr.σ .a .b, fanLen Dr.σ .b .c, fanLen Dr.σ .c .a,
    corner_of_hasFanWalk U hU (by decide) hw.1 hK.1,
    corner_of_hasFanWalk U hU (by decide) hw.2.1 hK.2.1,
    corner_of_hasFanWalk U hU (by decide) hw.2.2 hK.2.2⟩, hc⟩

end Frohman.Unfold
