/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Frohman.Classify.UniqChunks.U0
import Frohman.Classify.UniqChunks.U1
import Frohman.Classify.UniqChunks.U2
import Frohman.Classify.UniqChunks.U3
import Frohman.Classify.UniqChunks.U4
import Frohman.Classify.UniqChunks.U5
import Frohman.Classify.UniqChunks.U6
import Frohman.Classify.UniqChunks.U7
import Frohman.Classify.UniqChunks.U8
import Frohman.Classify.UniqChunks.U9
import Frohman.Classify.UniqChunks.U10
import Frohman.Classify.UniqChunks.U11
import Frohman.Classify.UniqChunks.U12
import Frohman.Classify.UniqChunks.U13
import Frohman.Classify.UniqChunks.U14
import Frohman.Classify.UniqChunks.U15
import Frohman.Classify.UniqChunks.U16
import Frohman.Classify.UniqChunks.U17
import Frohman.Classify.UniqChunks.U18
import Frohman.Classify.UniqChunks.U19
import Frohman.Classify.UniqChunks.U20
import Frohman.Classify.UniqChunks.U21
import Frohman.Classify.UniqChunks.U22
import Frohman.Classify.UniqChunks.U23
import Frohman.Classify.UniqChunks.U24
import Frohman.Classify.UniqChunks.U25
import Frohman.Classify.UniqChunks.U26
import Frohman.Classify.UniqChunks.U27
import Frohman.Classify.UniqChunks.U28

namespace Frohman.Classify

/-- The `n`-th entry of `R` lies in the contiguous 50-record slice containing index `n`. -/
theorem get_mem_chunk (n : ℕ) (hn : n < R.length) :
    R[n] ∈ (R.drop ((n / 50) * 50)).take 50 := by
  have eq : (n / 50) * 50 + n % 50 = n := Nat.div_add_mod n 50
  have hmod : n % 50 < 50 := Nat.mod_lt n (by decide)
  have hsum : (n / 50) * 50 + n % 50 < R.length := by rwa [eq]
  have hget :
      R[n] = (R.drop ((n / 50) * 50))[n % 50]'(List.lt_length_drop hsum) := by
    have h := List.getElem_drop' (xs := R) (i := (n / 50) * 50) (j := n % 50) hsum
    rw [eq] at h
    exact h.symm
  rw [hget, List.mem_take_iff_getElem]
  refine ⟨n % 50, by
    have hlt : n % 50 < (R.drop ((n / 50) * 50)).length := List.lt_length_drop hsum
    omega, rfl⟩

theorem keys_unique : KeysUnique R := by
  intro e he e' he' hk
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp he
  have hlen : R.length = 1407 := R_length
  have hn' : n < 1407 := by rwa [hlen] at hn
  have hi : n / 50 < 29 := by
    have : n < 29 * 50 := Nat.lt_of_lt_of_le hn' (by decide)
    exact Nat.div_lt_of_lt_mul this
  have hel := get_mem_chunk n hn
  let i : Fin 29 := ⟨n / 50, hi⟩
  change R[n] ∈ (R.drop (i.val * 50)).take 50 at hel
  fin_cases i
  · exact keys_unique_0 _ hel e' he' hk
  · exact keys_unique_1 _ hel e' he' hk
  · exact keys_unique_2 _ hel e' he' hk
  · exact keys_unique_3 _ hel e' he' hk
  · exact keys_unique_4 _ hel e' he' hk
  · exact keys_unique_5 _ hel e' he' hk
  · exact keys_unique_6 _ hel e' he' hk
  · exact keys_unique_7 _ hel e' he' hk
  · exact keys_unique_8 _ hel e' he' hk
  · exact keys_unique_9 _ hel e' he' hk
  · exact keys_unique_10 _ hel e' he' hk
  · exact keys_unique_11 _ hel e' he' hk
  · exact keys_unique_12 _ hel e' he' hk
  · exact keys_unique_13 _ hel e' he' hk
  · exact keys_unique_14 _ hel e' he' hk
  · exact keys_unique_15 _ hel e' he' hk
  · exact keys_unique_16 _ hel e' he' hk
  · exact keys_unique_17 _ hel e' he' hk
  · exact keys_unique_18 _ hel e' he' hk
  · exact keys_unique_19 _ hel e' he' hk
  · exact keys_unique_20 _ hel e' he' hk
  · exact keys_unique_21 _ hel e' he' hk
  · exact keys_unique_22 _ hel e' he' hk
  · exact keys_unique_23 _ hel e' he' hk
  · exact keys_unique_24 _ hel e' he' hk
  · exact keys_unique_25 _ hel e' he' hk
  · exact keys_unique_26 _ hel e' he' hk
  · exact keys_unique_27 _ hel e' he' hk
  · exact keys_unique_28 _ hel e' he' hk

end Frohman.Classify
