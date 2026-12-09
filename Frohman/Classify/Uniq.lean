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
  have hj : n % 50 < 50 := Nat.mod_lt n (by decide)
  have eq : (n / 50) * 50 + n % 50 = n := by
    simpa [Nat.mul_comm] using Nat.div_add_mod n 50
  have hsum : (n / 50) * 50 + n % 50 < R.length := by rwa [eq]
  have hidx : n % 50 < (R.drop ((n / 50) * 50)).length := List.lt_length_drop hsum
  have hdrop :
      (R.drop ((n / 50) * 50))[n % 50]'hidx =
        R[(n / 50) * 50 + n % 50]'hsum :=
    (List.getElem_drop' (xs := R) (i := (n / 50) * 50) (j := n % 50) hsum).symm
  -- Index equality under proof-irrelevant length bounds (avoid `cases` on an eq that
  -- mentions `n` on both sides).
  have hRn : R[(n / 50) * 50 + n % 50]'hsum = R[n] :=
    congrArg (fun t : { x // x < R.length } => R[t.1]'t.2)
      (Subtype.ext (p := (· < R.length)) (a := ⟨_, hsum⟩) (b := ⟨n, hn⟩) eq)
  have hget : (R.drop ((n / 50) * 50))[n % 50]'hidx = R[n] :=
    hdrop.trans hRn
  refine (List.mem_take_iff_getElem (l := R.drop ((n / 50) * 50)) (i := 50)).2
    ⟨n % 50, ?_, hget⟩
  omega

theorem keys_unique_of_chunk (i : Fin 29) (e : RepRec)
    (he : e ∈ (R.drop (i.val * 50)).take 50) (e' : RepRec) (he' : e' ∈ R)
    (hk : e.key = e'.key) :
    recSig e = recSig e' ∨ tieRelo e.tie e'.tie := by
  fin_cases i
  · exact keys_unique_0 e he e' he' hk
  · exact keys_unique_1 e he e' he' hk
  · exact keys_unique_2 e he e' he' hk
  · exact keys_unique_3 e he e' he' hk
  · exact keys_unique_4 e he e' he' hk
  · exact keys_unique_5 e he e' he' hk
  · exact keys_unique_6 e he e' he' hk
  · exact keys_unique_7 e he e' he' hk
  · exact keys_unique_8 e he e' he' hk
  · exact keys_unique_9 e he e' he' hk
  · exact keys_unique_10 e he e' he' hk
  · exact keys_unique_11 e he e' he' hk
  · exact keys_unique_12 e he e' he' hk
  · exact keys_unique_13 e he e' he' hk
  · exact keys_unique_14 e he e' he' hk
  · exact keys_unique_15 e he e' he' hk
  · exact keys_unique_16 e he e' he' hk
  · exact keys_unique_17 e he e' he' hk
  · exact keys_unique_18 e he e' he' hk
  · exact keys_unique_19 e he e' he' hk
  · exact keys_unique_20 e he e' he' hk
  · exact keys_unique_21 e he e' he' hk
  · exact keys_unique_22 e he e' he' hk
  · exact keys_unique_23 e he e' he' hk
  · exact keys_unique_24 e he e' he' hk
  · exact keys_unique_25 e he e' he' hk
  · exact keys_unique_26 e he e' he' hk
  · exact keys_unique_27 e he e' he' hk
  · exact keys_unique_28 e he e' he' hk

theorem keys_unique : KeysUnique R := by
  intro e he e' he' hk
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp he
  have hlen : R.length = 1407 := R_length
  have hn' : n < 1407 := by rwa [hlen] at hn
  have hi : n / 50 < 29 := by
    have : n < 50 * 29 := Nat.lt_of_lt_of_le hn' (by decide)
    exact Nat.div_lt_of_lt_mul this
  exact keys_unique_of_chunk ⟨n / 50, hi⟩ _ (get_mem_chunk n hn) e' he' hk

end Frohman.Classify
