/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Frohman.Classify.Data.G0
import Frohman.Classify.Data.G1
import Frohman.Classify.Data.G2
import Frohman.Classify.Data.G3
import Frohman.Classify.Data.G4
import Frohman.Classify.Data.G5
import Frohman.Classify.Data.G6
import Frohman.Classify.Data.G7
import Frohman.Classify.Data.G8

namespace Frohman.Classify

def shards : List Shard := [sh0, sh1, sh2, sh3, sh4, sh5, sh6, sh7, sh8, sh9, sh10, sh11, sh12, sh13, sh14, sh15, sh16, sh17, sh18, sh19, sh20, sh21, sh22, sh23, sh24, sh25, sh26, sh27, sh28, sh29, sh30, sh31, sh32, sh33, sh34, sh35, sh36, sh37, sh38, sh39, sh40, sh41, sh42, sh43, sh44, sh45, sh46, sh47, sh48, sh49, sh50, sh51, sh52, sh53]

/-- The 1407 representatives. -/
def R : List RepRec := allReps shards

theorem R_length : R.length = 1407 := by decide +kernel

theorem shards_cover : ∀ n : Fin 54, ∃ s ∈ shards, s.a = abA n ∧ s.b = abB n := by decide +kernel

end Frohman.Classify
