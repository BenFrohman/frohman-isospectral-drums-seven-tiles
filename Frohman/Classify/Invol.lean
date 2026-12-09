/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Frohman.Classify.Defs

/-! Every involution of `Fin 7` is in `involList` (kernel-checked case split). -/

namespace Frohman.Classify

theorem inv_1 : ∀ a2 a3 a4 a5 a6 : Fin 7,
    (∀ i, (![1, 0, a2, a3, a4, a5, a6] : Fin 7 → Fin 7) ((![1, 0, a2, a3, a4, a5, a6] : Fin 7 → Fin 7) i) = i) →
      (![1, 0, a2, a3, a4, a5, a6] : Fin 7 → Fin 7) ∈ involList := by
  decide +kernel

theorem inv_2 : ∀ a1 a3 a4 a5 a6 : Fin 7,
    (∀ i, (![2, a1, 0, a3, a4, a5, a6] : Fin 7 → Fin 7) ((![2, a1, 0, a3, a4, a5, a6] : Fin 7 → Fin 7) i) = i) →
      (![2, a1, 0, a3, a4, a5, a6] : Fin 7 → Fin 7) ∈ involList := by
  decide +kernel

theorem inv_3 : ∀ a1 a2 a4 a5 a6 : Fin 7,
    (∀ i, (![3, a1, a2, 0, a4, a5, a6] : Fin 7 → Fin 7) ((![3, a1, a2, 0, a4, a5, a6] : Fin 7 → Fin 7) i) = i) →
      (![3, a1, a2, 0, a4, a5, a6] : Fin 7 → Fin 7) ∈ involList := by
  decide +kernel

theorem inv_4 : ∀ a1 a2 a3 a5 a6 : Fin 7,
    (∀ i, (![4, a1, a2, a3, 0, a5, a6] : Fin 7 → Fin 7) ((![4, a1, a2, a3, 0, a5, a6] : Fin 7 → Fin 7) i) = i) →
      (![4, a1, a2, a3, 0, a5, a6] : Fin 7 → Fin 7) ∈ involList := by
  decide +kernel

theorem inv_5 : ∀ a1 a2 a3 a4 a6 : Fin 7,
    (∀ i, (![5, a1, a2, a3, a4, 0, a6] : Fin 7 → Fin 7) ((![5, a1, a2, a3, a4, 0, a6] : Fin 7 → Fin 7) i) = i) →
      (![5, a1, a2, a3, a4, 0, a6] : Fin 7 → Fin 7) ∈ involList := by
  decide +kernel

theorem inv_6 : ∀ a1 a2 a3 a4 a5 : Fin 7,
    (∀ i, (![6, a1, a2, a3, a4, a5, 0] : Fin 7 → Fin 7) ((![6, a1, a2, a3, a4, a5, 0] : Fin 7 → Fin 7) i) = i) →
      (![6, a1, a2, a3, a4, a5, 0] : Fin 7 → Fin 7) ∈ involList := by
  decide +kernel

theorem inv_0_1 : ∀ a2 a3 a4 a5 a6 : Fin 7,
    (∀ i, (![0, 1, a2, a3, a4, a5, a6] : Fin 7 → Fin 7) ((![0, 1, a2, a3, a4, a5, a6] : Fin 7 → Fin 7) i) = i) →
      (![0, 1, a2, a3, a4, a5, a6] : Fin 7 → Fin 7) ∈ involList := by
  decide +kernel

theorem inv_0_2 : ∀ a3 a4 a5 a6 : Fin 7,
    (∀ i, (![0, 2, 1, a3, a4, a5, a6] : Fin 7 → Fin 7) ((![0, 2, 1, a3, a4, a5, a6] : Fin 7 → Fin 7) i) = i) →
      (![0, 2, 1, a3, a4, a5, a6] : Fin 7 → Fin 7) ∈ involList := by
  decide +kernel

theorem inv_0_3 : ∀ a2 a4 a5 a6 : Fin 7,
    (∀ i, (![0, 3, a2, 1, a4, a5, a6] : Fin 7 → Fin 7) ((![0, 3, a2, 1, a4, a5, a6] : Fin 7 → Fin 7) i) = i) →
      (![0, 3, a2, 1, a4, a5, a6] : Fin 7 → Fin 7) ∈ involList := by
  decide +kernel

theorem inv_0_4 : ∀ a2 a3 a5 a6 : Fin 7,
    (∀ i, (![0, 4, a2, a3, 1, a5, a6] : Fin 7 → Fin 7) ((![0, 4, a2, a3, 1, a5, a6] : Fin 7 → Fin 7) i) = i) →
      (![0, 4, a2, a3, 1, a5, a6] : Fin 7 → Fin 7) ∈ involList := by
  decide +kernel

theorem inv_0_5 : ∀ a2 a3 a4 a6 : Fin 7,
    (∀ i, (![0, 5, a2, a3, a4, 1, a6] : Fin 7 → Fin 7) ((![0, 5, a2, a3, a4, 1, a6] : Fin 7 → Fin 7) i) = i) →
      (![0, 5, a2, a3, a4, 1, a6] : Fin 7 → Fin 7) ∈ involList := by
  decide +kernel

theorem inv_0_6 : ∀ a2 a3 a4 a5 : Fin 7,
    (∀ i, (![0, 6, a2, a3, a4, a5, 1] : Fin 7 → Fin 7) ((![0, 6, a2, a3, a4, a5, 1] : Fin 7 → Fin 7) i) = i) →
      (![0, 6, a2, a3, a4, a5, 1] : Fin 7 → Fin 7) ∈ involList := by
  decide +kernel

theorem fin7_cases : ∀ x : Fin 7, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by
  decide

theorem invol_mem (f : Fin 7 → Fin 7) (hf : IsInvol f) : f ∈ involList := by
  have hs : ∀ i j, f i = j → f j = i := fun i j h => by rw [← h]; exact hf i
  rcases fin7_cases (f 0) with h0|h0|h0|h0|h0|h0|h0
  · rcases fin7_cases (f 1) with h1|h1|h1|h1|h1|h1|h1
    · exact absurd (hs 1 0 h1) (by rw [h0]; decide)
    · have e : f = ![0, 1, f 2, f 3, f 4, f 5, f 6] := by
        funext i; fin_cases i <;> first | rfl | assumption
      rw [e]; exact inv_0_1 (f 2) (f 3) (f 4) (f 5) (f 6) (by rw [← e]; exact hf)
    · have hm := hs 1 2 h1
      have e : f = ![0, 2, 1, f 3, f 4, f 5, f 6] := by
        funext i; fin_cases i <;> first | rfl | assumption
      rw [e]; exact inv_0_2 (f 3) (f 4) (f 5) (f 6) (by rw [← e]; exact hf)
    · have hm := hs 1 3 h1
      have e : f = ![0, 3, f 2, 1, f 4, f 5, f 6] := by
        funext i; fin_cases i <;> first | rfl | assumption
      rw [e]; exact inv_0_3 (f 2) (f 4) (f 5) (f 6) (by rw [← e]; exact hf)
    · have hm := hs 1 4 h1
      have e : f = ![0, 4, f 2, f 3, 1, f 5, f 6] := by
        funext i; fin_cases i <;> first | rfl | assumption
      rw [e]; exact inv_0_4 (f 2) (f 3) (f 5) (f 6) (by rw [← e]; exact hf)
    · have hm := hs 1 5 h1
      have e : f = ![0, 5, f 2, f 3, f 4, 1, f 6] := by
        funext i; fin_cases i <;> first | rfl | assumption
      rw [e]; exact inv_0_5 (f 2) (f 3) (f 4) (f 6) (by rw [← e]; exact hf)
    · have hm := hs 1 6 h1
      have e : f = ![0, 6, f 2, f 3, f 4, f 5, 1] := by
        funext i; fin_cases i <;> first | rfl | assumption
      rw [e]; exact inv_0_6 (f 2) (f 3) (f 4) (f 5) (by rw [← e]; exact hf)
  · have hk := hs 0 1 h0
    have e : f = ![1, 0, f 2, f 3, f 4, f 5, f 6] := by
      funext i; fin_cases i <;> first | rfl | assumption
    rw [e]; exact inv_1 (f 2) (f 3) (f 4) (f 5) (f 6) (by rw [← e]; exact hf)
  · have hk := hs 0 2 h0
    have e : f = ![2, f 1, 0, f 3, f 4, f 5, f 6] := by
      funext i; fin_cases i <;> first | rfl | assumption
    rw [e]; exact inv_2 (f 1) (f 3) (f 4) (f 5) (f 6) (by rw [← e]; exact hf)
  · have hk := hs 0 3 h0
    have e : f = ![3, f 1, f 2, 0, f 4, f 5, f 6] := by
      funext i; fin_cases i <;> first | rfl | assumption
    rw [e]; exact inv_3 (f 1) (f 2) (f 4) (f 5) (f 6) (by rw [← e]; exact hf)
  · have hk := hs 0 4 h0
    have e : f = ![4, f 1, f 2, f 3, 0, f 5, f 6] := by
      funext i; fin_cases i <;> first | rfl | assumption
    rw [e]; exact inv_4 (f 1) (f 2) (f 3) (f 5) (f 6) (by rw [← e]; exact hf)
  · have hk := hs 0 5 h0
    have e : f = ![5, f 1, f 2, f 3, f 4, 0, f 6] := by
      funext i; fin_cases i <;> first | rfl | assumption
    rw [e]; exact inv_5 (f 1) (f 2) (f 3) (f 4) (f 6) (by rw [← e]; exact hf)
  · have hk := hs 0 6 h0
    have e : f = ![6, f 1, f 2, f 3, f 4, f 5, 0] := by
      funext i; fin_cases i <;> first | rfl | assumption
    rw [e]; exact inv_6 (f 1) (f 2) (f 3) (f 4) (f 5) (by rw [← e]; exact hf)

end Frohman.Classify
