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

/-! With `DecidableEq RepRec` (from `Defs`), membership in slices of `R` is decidable.
`mem_some_chunk` is the single covering fact; each `keys_unique_i` handles one slice. -/

theorem mem_some_chunk : ∀ e ∈ R,
    e ∈ (R.drop (0 * 50)).take 50 ∨
    e ∈ (R.drop (1 * 50)).take 50 ∨
    e ∈ (R.drop (2 * 50)).take 50 ∨
    e ∈ (R.drop (3 * 50)).take 50 ∨
    e ∈ (R.drop (4 * 50)).take 50 ∨
    e ∈ (R.drop (5 * 50)).take 50 ∨
    e ∈ (R.drop (6 * 50)).take 50 ∨
    e ∈ (R.drop (7 * 50)).take 50 ∨
    e ∈ (R.drop (8 * 50)).take 50 ∨
    e ∈ (R.drop (9 * 50)).take 50 ∨
    e ∈ (R.drop (10 * 50)).take 50 ∨
    e ∈ (R.drop (11 * 50)).take 50 ∨
    e ∈ (R.drop (12 * 50)).take 50 ∨
    e ∈ (R.drop (13 * 50)).take 50 ∨
    e ∈ (R.drop (14 * 50)).take 50 ∨
    e ∈ (R.drop (15 * 50)).take 50 ∨
    e ∈ (R.drop (16 * 50)).take 50 ∨
    e ∈ (R.drop (17 * 50)).take 50 ∨
    e ∈ (R.drop (18 * 50)).take 50 ∨
    e ∈ (R.drop (19 * 50)).take 50 ∨
    e ∈ (R.drop (20 * 50)).take 50 ∨
    e ∈ (R.drop (21 * 50)).take 50 ∨
    e ∈ (R.drop (22 * 50)).take 50 ∨
    e ∈ (R.drop (23 * 50)).take 50 ∨
    e ∈ (R.drop (24 * 50)).take 50 ∨
    e ∈ (R.drop (25 * 50)).take 50 ∨
    e ∈ (R.drop (26 * 50)).take 50 ∨
    e ∈ (R.drop (27 * 50)).take 50 ∨
    e ∈ (R.drop (28 * 50)).take 50 := by
  decide +kernel

theorem keys_unique : KeysUnique R := by
  intro e he e' he' hk
  have h := mem_some_chunk e he
  rcases h with h | h
  · exact keys_unique_0 e h e' he' hk
  rcases h with h | h
  · exact keys_unique_1 e h e' he' hk
  rcases h with h | h
  · exact keys_unique_2 e h e' he' hk
  rcases h with h | h
  · exact keys_unique_3 e h e' he' hk
  rcases h with h | h
  · exact keys_unique_4 e h e' he' hk
  rcases h with h | h
  · exact keys_unique_5 e h e' he' hk
  rcases h with h | h
  · exact keys_unique_6 e h e' he' hk
  rcases h with h | h
  · exact keys_unique_7 e h e' he' hk
  rcases h with h | h
  · exact keys_unique_8 e h e' he' hk
  rcases h with h | h
  · exact keys_unique_9 e h e' he' hk
  rcases h with h | h
  · exact keys_unique_10 e h e' he' hk
  rcases h with h | h
  · exact keys_unique_11 e h e' he' hk
  rcases h with h | h
  · exact keys_unique_12 e h e' he' hk
  rcases h with h | h
  · exact keys_unique_13 e h e' he' hk
  rcases h with h | h
  · exact keys_unique_14 e h e' he' hk
  rcases h with h | h
  · exact keys_unique_15 e h e' he' hk
  rcases h with h | h
  · exact keys_unique_16 e h e' he' hk
  rcases h with h | h
  · exact keys_unique_17 e h e' he' hk
  rcases h with h | h
  · exact keys_unique_18 e h e' he' hk
  rcases h with h | h
  · exact keys_unique_19 e h e' he' hk
  rcases h with h | h
  · exact keys_unique_20 e h e' he' hk
  rcases h with h | h
  · exact keys_unique_21 e h e' he' hk
  rcases h with h | h
  · exact keys_unique_22 e h e' he' hk
  rcases h with h | h
  · exact keys_unique_23 e h e' he' hk
  rcases h with h | h
  · exact keys_unique_24 e h e' he' hk
  rcases h with h | h
  · exact keys_unique_25 e h e' he' hk
  rcases h with h | h
  · exact keys_unique_26 e h e' he' hk
  rcases h with h | h
  · exact keys_unique_27 e h e' he' hk
  exact keys_unique_28 e h e' he' hk

end Frohman.Classify
