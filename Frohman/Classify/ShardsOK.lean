/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Frohman.Classify.Reps
import Frohman.Classify.Check.S0
import Frohman.Classify.Check.S1
import Frohman.Classify.Check.S2
import Frohman.Classify.Check.S3
import Frohman.Classify.Check.S4
import Frohman.Classify.Check.S5
import Frohman.Classify.Check.S6
import Frohman.Classify.Check.S7
import Frohman.Classify.Check.S8
import Frohman.Classify.Check.S9
import Frohman.Classify.Check.S10
import Frohman.Classify.Check.S11
import Frohman.Classify.Check.S12
import Frohman.Classify.Check.S13
import Frohman.Classify.Check.S14
import Frohman.Classify.Check.S15
import Frohman.Classify.Check.S16
import Frohman.Classify.Check.S17
import Frohman.Classify.Check.S18
import Frohman.Classify.Check.S19
import Frohman.Classify.Check.S20
import Frohman.Classify.Check.S21
import Frohman.Classify.Check.S22
import Frohman.Classify.Check.S23
import Frohman.Classify.Check.S24
import Frohman.Classify.Check.S25
import Frohman.Classify.Check.S26
import Frohman.Classify.Check.S27
import Frohman.Classify.Check.S28
import Frohman.Classify.Check.S29
import Frohman.Classify.Check.S30
import Frohman.Classify.Check.S31
import Frohman.Classify.Check.S32
import Frohman.Classify.Check.S33
import Frohman.Classify.Check.S34
import Frohman.Classify.Check.S35
import Frohman.Classify.Check.S36
import Frohman.Classify.Check.S37
import Frohman.Classify.Check.S38
import Frohman.Classify.Check.S39
import Frohman.Classify.Check.S40
import Frohman.Classify.Check.S41
import Frohman.Classify.Check.S42
import Frohman.Classify.Check.S43
import Frohman.Classify.Check.S44
import Frohman.Classify.Check.S45
import Frohman.Classify.Check.S46
import Frohman.Classify.Check.S47
import Frohman.Classify.Check.S48
import Frohman.Classify.Check.S49
import Frohman.Classify.Check.S50
import Frohman.Classify.Check.S51
import Frohman.Classify.Check.S52
import Frohman.Classify.Check.S53

namespace Frohman.Classify

theorem shards_ok : ∀ s ∈ shards, ShardOK s := by
  intro s hs
  simp only [shards, List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9, ok10, ok11, ok12, ok13, ok14, ok15, ok16, ok17, ok18, ok19, ok20, ok21, ok22, ok23, ok24, ok25, ok26, ok27, ok28, ok29, ok30, ok31, ok32, ok33, ok34, ok35, ok36, ok37, ok38, ok39, ok40, ok41, ok42, ok43, ok44, ok45, ok46, ok47, ok48, ok49, ok50, ok51, ok52, ok53]

end Frohman.Classify
