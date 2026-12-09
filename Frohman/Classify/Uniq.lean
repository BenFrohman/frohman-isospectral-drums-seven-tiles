/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Frohman.Classify.Reps

namespace Frohman.Classify

/-- Equal keys mean the same representative or one of the seven tie pairs. Checked once,
globally, by the kernel. -/
theorem keys_unique : KeysUnique R := by decide +kernel

end Frohman.Classify
