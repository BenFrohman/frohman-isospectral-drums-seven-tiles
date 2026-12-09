/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Frohman.Classify.Invol
import Frohman.Classify.ACerts
import Frohman.Classify.BCerts
import Frohman.Classify.ShardsOK

/-!
# Stage 2 of Theorem 1: the classification of connected seven-tile gluings

* `cover`: every connected gluing (three involutions of the seven tiles) is a relabelling of
  one of the 1407 representatives in `R` (`R_length`).
* `classification`: two connected, transplantable, non-isomorphic drums are, up to
  relabelling, one of the seven pairs of `Frohman.Drums` (in one order or the other).
* `fans_certified`: both drums then have maximal fan triple in `Frohman.certifiedTriples`.

All certificate data is generated outside Lean; every check is `decide +kernel`.
-/

namespace Frohman.Classify

open Frohman.Drums

theorem cLookup (n : Fin 54) (h : Fin 7 → Fin 7) (hh : h ∈ involList) :
    (∃ m, DiscOK (sig3 (abA n) (abB n) h) m) ∨
      ∃ e ∈ R, ∃ S : PD, S.Valid ∧
        ∀ x i, recSig e x (S.f i) = S.f (sig3 (abA n) (abB n) h x i) := by
  obtain ⟨s, hs, ha, hb⟩ := shards_cover n
  obtain ⟨hfst, hC, hR⟩ := shards_ok s hs
  rw [← ha, ← hb]
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (show h ∈ s.C.map CCert.h by rw [hfst]; exact hh)
  rcases c with ⟨h, m⟩ | ⟨h, c', S⟩
  · exact Or.inl ⟨m, hC _ hc⟩
  · obtain ⟨hm, hS, hiso⟩ := hC _ hc
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
    obtain ⟨hea, heb, -⟩ := hR e he
    refine Or.inr ⟨e, (mem_allReps_iff shards).2 ⟨s, hs, he⟩, S, hS, ?_⟩
    unfold recSig
    rw [hea, heb]
    exact hiso

/-- Every connected gluing is a relabelling of a representative. -/
theorem cover (σ : Sig) (hinv : ∀ x, IsInvol (σ x)) (hconn : ConnectedS σ) :
    ∃ e ∈ R, IsoS σ (recSig e) := by
  obtain ⟨ca, hca, hPv, hPa⟩ := aLookup (σ .a) (invol_mem _ (hinv .a))
  have i1 : IsoS σ (relabelS σ ca.P) := iso_relabel hPv
  have h1a : relabelS σ ca.P .a = aReps ca.r := funext fun i => by
    show ca.P.f (σ .a (ca.P.g i)) = aReps ca.r i
    rw [← hca, ← hPa, (hPv i).2]
  have hg : IsInvol (relabelS σ ca.P .b) := relabel_invol hPv (hinv .b)
  obtain ⟨cb, hcb, hQv, hab, hQc, hQb⟩ := bLookup ca.r _ (invol_mem _ hg)
  have i2 : IsoS (relabelS σ ca.P) (relabelS (relabelS σ ca.P) cb.Q) := iso_relabel hQv
  have h2a : relabelS (relabelS σ ca.P) cb.Q .a = abA cb.n := funext fun i => by
    show cb.Q.f (relabelS σ ca.P .a (cb.Q.g i)) = abA cb.n i
    rw [h1a, ← hQc, (hQv i).2, hab]
  have h2b : relabelS (relabelS σ ca.P) cb.Q .b = abB cb.n := funext fun i => by
    show cb.Q.f (relabelS σ ca.P .b (cb.Q.g i)) = abB cb.n i
    rw [← hcb, ← hQb, (hQv i).2]
  have hh : IsInvol (relabelS (relabelS σ ca.P) cb.Q .c) :=
    relabel_invol hQv (relabel_invol hPv (hinv .c))
  have hσ2 : relabelS (relabelS σ ca.P) cb.Q =
      sig3 (abA cb.n) (abB cb.n) (relabelS (relabelS σ ca.P) cb.Q .c) := by
    funext x
    cases x
    · exact h2a
    · exact h2b
    · rfl
  have i12 := i1.trans i2
  rcases cLookup cb.n _ (invol_mem _ hh) with ⟨m, hm⟩ | ⟨e, he, S, hS, hiso⟩
  · have hc2 := i12.connected hconn
    rw [hσ2] at hc2
    exact absurd hc2 (not_connected_of_disc hm)
  · refine ⟨e, he, i12.trans ?_⟩
    rw [hσ2]
    exact ⟨S.toPerm hS, hiso⟩

theorem rec_ok {e : RepRec} (he : e ∈ R) :
    keyN (recSig e) = e.key ∧ TieOKo e e.tie ∧ UniqOK R e := by
  obtain ⟨s, hs, hes⟩ := (mem_allReps_iff shards).1 he
  obtain ⟨-, -, hR⟩ := shards_ok s hs
  obtain ⟨-, -, h1, h2, h3⟩ := hR e hes
  exact ⟨h1, h2, h3⟩

theorem tie_iso {e : RepRec} (he : e ∈ R) {k : Fin 7} {b : Bool} {P : PD}
    (ht : e.tie = some (k, b, P)) : IsoS (recSig e) (pairSig k b) := by
  have h := (rec_ok he).2.1
  rw [ht] at h
  obtain ⟨hv, hiso⟩ := h
  exact ⟨P.toPerm hv, hiso⟩

/-- **Classification (stage 2 of Theorem 1).** Two connected seven-tile drums that are
transplantable but not isomorphic are, up to relabelling, one of the seven pairs. -/
theorem classification {D D' : Drum} (hD : Connected D) (hD' : Connected D')
    (hT : Transplantable D D') (hne : ¬ Iso D D') :
    ∃ k : Fin 7, (Iso D (pairA k) ∧ Iso D' (pairB k)) ∨ (Iso D (pairB k) ∧ Iso D' (pairA k)) := by
  obtain ⟨e, he, hi⟩ := cover D.σ (fun x => D.invol x) hD
  obtain ⟨e', he', hi'⟩ := cover D'.σ (fun x => D'.invol x) hD'
  have hk : e.key = e'.key := by
    rw [← (rec_ok he).1, ← (rec_ok he').1, keyN_iso hi, keyN_iso hi', Transplantable.keyN_eq hT]
  rcases (rec_ok he).2.2 e' he' hk with ⟨ha, hb, hc⟩ | htie
  · exfalso
    apply hne
    have hs : recSig e = recSig e' := by
      unfold recSig
      rw [ha, hb, hc]
    rw [hs] at hi
    exact hi.trans hi'.symm
  · rcases ht : e.tie with _ | ⟨k, b, P⟩ <;> rcases ht' : e'.tie with _ | ⟨k', b', P'⟩
    · rw [ht, ht'] at htie; exact False.elim htie
    · rw [ht, ht'] at htie; exact False.elim htie
    · rw [ht, ht'] at htie; exact False.elim htie
    rw [ht, ht'] at htie
    obtain ⟨rfl, hbb⟩ := htie
    have t1 := hi.trans (tie_iso he ht)
    have t2 := hi'.trans (tie_iso he' ht')
    refine ⟨k, ?_⟩
    cases b <;> cases b'
    · exact absurd rfl hbb
    · exact Or.inr ⟨t1, t2⟩
    · exact Or.inl ⟨t1, t2⟩
    · exact absurd rfl hbb

/-- The fourteen drums of the seven pairs have certified maximal fan triples. -/
theorem pair_fans : ∀ k : Fin 7, fanTriple (pairA k).σ ∈ Frohman.certifiedTriples ∧
    fanTriple (pairB k).σ ∈ Frohman.certifiedTriples := by
  decide +kernel

/-- **Fan lengths (stage 2).** Both drums of a connected, transplantable, non-isomorphic pair
have maximal two-colour fan triple in the certified table. -/
theorem fans_certified {D D' : Drum} (hD : Connected D) (hD' : Connected D')
    (hT : Transplantable D D') (hne : ¬ Iso D D') :
    fanTriple D.σ ∈ Frohman.certifiedTriples ∧ fanTriple D'.σ ∈ Frohman.certifiedTriples := by
  obtain ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := classification hD hD' hT hne
  · rw [← fanTriple_iso h1, ← fanTriple_iso h2]
    exact ⟨(pair_fans k).1, (pair_fans k).2⟩
  · rw [← fanTriple_iso h1, ← fanTriple_iso h2]
    exact ⟨(pair_fans k).2, (pair_fans k).1⟩

end Frohman.Classify
