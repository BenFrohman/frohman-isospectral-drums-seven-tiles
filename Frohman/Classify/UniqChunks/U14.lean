/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Frohman.Classify.Reps

namespace Frohman.Classify

theorem keys_unique_14 :
    ∀ e ∈ (R.drop (14 * 50)).take 50, ∀ e' ∈ R, e.key = e'.key →
      recSig e = recSig e' ∨ tieRelo e.tie e'.tie := by
  decide +kernel

end Frohman.Classify
