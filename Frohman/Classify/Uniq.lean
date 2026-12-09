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

theorem R_eq_chunks :
    R = List.flatten (List.ofFn fun i : Fin 29 => (R.drop (i.val * 50)).take 50) := by
  decide +kernel

theorem keys_unique : KeysUnique R := by
  intro e he e' he' hk
  have hflat : e ∈ List.flatten (List.ofFn fun i : Fin 29 =>
      (R.drop (i.val * 50)).take 50) := by rwa [← R_eq_chunks]
  obtain ⟨l, hl, hel⟩ := List.mem_flatten.1 hflat
  obtain ⟨⟨i, hi⟩, rfl⟩ := (List.mem_ofFn
      (f := fun i : Fin 29 => (R.drop (i.val * 50)).take 50)).1 hl
  fin_cases i
  · exact keys_unique_0 e hel e' he' hk
  · exact keys_unique_1 e hel e' he' hk
  · exact keys_unique_2 e hel e' he' hk
  · exact keys_unique_3 e hel e' he' hk
  · exact keys_unique_4 e hel e' he' hk
  · exact keys_unique_5 e hel e' he' hk
  · exact keys_unique_6 e hel e' he' hk
  · exact keys_unique_7 e hel e' he' hk
  · exact keys_unique_8 e hel e' he' hk
  · exact keys_unique_9 e hel e' he' hk
  · exact keys_unique_10 e hel e' he' hk
  · exact keys_unique_11 e hel e' he' hk
  · exact keys_unique_12 e hel e' he' hk
  · exact keys_unique_13 e hel e' he' hk
  · exact keys_unique_14 e hel e' he' hk
  · exact keys_unique_15 e hel e' he' hk
  · exact keys_unique_16 e hel e' he' hk
  · exact keys_unique_17 e hel e' he' hk
  · exact keys_unique_18 e hel e' he' hk
  · exact keys_unique_19 e hel e' he' hk
  · exact keys_unique_20 e hel e' he' hk
  · exact keys_unique_21 e hel e' he' hk
  · exact keys_unique_22 e hel e' he' hk
  · exact keys_unique_23 e hel e' he' hk
  · exact keys_unique_24 e hel e' he' hk
  · exact keys_unique_25 e hel e' he' hk
  · exact keys_unique_26 e hel e' he' hk
  · exact keys_unique_27 e hel e' he' hk
  · exact keys_unique_28 e hel e' he' hk

end Frohman.Classify
