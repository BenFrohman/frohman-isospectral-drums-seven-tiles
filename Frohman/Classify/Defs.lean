/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Frohman
import Frohman.Drums
import Frohman.Classify.Tables

/-!
# Stage 2 of Theorem 1: definitions and general lemmas for the classification

* `IsoS`: relabelling of tiles (the paper's "up to relabelling of the vertices"); colours fixed.
* `ConnectedS`: the gluing graph is connected (every nonempty set of tiles closed under
  all three gluings is everything).
* `walkTrace σ w`: trace of the product of reflection matrices along the word `w`,
  computed as a signed closed-walk count; `trace_wordMat` proves it equals the matrix trace.
* `Transplantable.walkTrace_eq`: transplantable drums have equal word traces.
* `walkTrace_iso`: word traces are invariant under relabelling.
* `fanLen`: the size of the largest two-colour component; invariant under relabelling.
* Certificate formats (`ACert`, `BCert`, `CCert`, `RepRec`, `Shard`) and their checks; all
  certificate data is generated outside Lean and every check is decided by the kernel.
-/

namespace Frohman.Classify

open Frohman.Drums

/-- Gluing data of a drum: one map of the tiles per side type. -/
abbrev Sig := Colour → Fin 7 → Fin 7

/-- An involution of the tiles. -/
def IsInvol (f : Fin 7 → Fin 7) : Prop := ∀ i, f (f i) = i

/-- Relabelling: `p` carries the gluings of `σ` to those of `τ`. -/
def IsoS (σ τ : Sig) : Prop := ∃ p : Equiv.Perm (Fin 7), ∀ x i, τ x (p i) = p (σ x i)

/-- Two drums are isomorphic (equal up to relabelling the tiles). -/
def Iso (D E : Drum) : Prop := IsoS D.σ E.σ

theorem IsoS.refl (σ : Sig) : IsoS σ σ := ⟨Equiv.refl _, fun _ _ => rfl⟩

theorem IsoS.symm {σ τ : Sig} (h : IsoS σ τ) : IsoS τ σ := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p.symm, fun x i => ?_⟩
  have := hp x (p.symm i)
  rw [Equiv.apply_symm_apply] at this
  rw [this, Equiv.symm_apply_apply]

theorem IsoS.trans {σ τ υ : Sig} (h₁ : IsoS σ τ) (h₂ : IsoS τ υ) : IsoS σ υ := by
  obtain ⟨p, hp⟩ := h₁
  obtain ⟨q, hq⟩ := h₂
  refine ⟨p.trans q, fun x i => ?_⟩
  simp only [Equiv.trans_apply]
  rw [hq, hp]

/-- The gluing graph is connected. -/
def ConnectedS (σ : Sig) : Prop :=
  ∀ S : Finset (Fin 7), S.Nonempty → (∀ x, ∀ i ∈ S, σ x i ∈ S) → S = Finset.univ

/-- A drum is connected. -/
def Connected (D : Drum) : Prop := ConnectedS D.σ

theorem IsoS.connected {σ τ : Sig} (h : IsoS σ τ) (hσ : ConnectedS σ) : ConnectedS τ := by
  obtain ⟨p, hp⟩ := h
  intro S hne hcl
  have hS' : ∀ i, i ∈ Finset.univ.filter (fun i => p i ∈ S) ↔ p i ∈ S := fun i => by simp
  have h1 : Finset.univ.filter (fun i => p i ∈ S) = Finset.univ := by
    apply hσ
    · obtain ⟨s, hs⟩ := hne
      exact ⟨p.symm s, (hS' _).2 (by simpa using hs)⟩
    · intro x i hi
      rw [hS'] at hi ⊢
      rw [← hp]
      exact hcl x _ hi
  ext j
  simp only [Finset.mem_univ, iff_true]
  have := (hS' (p.symm j)).1 (by rw [h1]; exact Finset.mem_univ _)
  simpa using this

/-- Disconnection witness: a nonempty proper set of tiles (given by a mask) closed under
all gluings. -/
abbrev DiscOK (σ : Sig) (m : Fin 7 → Bool) : Prop :=
  (∃ i, m i = true) ∧ (∃ i, m i = false) ∧ ∀ x i, m i = true → m (σ x i) = true

theorem not_connected_of_disc {σ : Sig} {m : Fin 7 → Bool} (h : DiscOK σ m) :
    ¬ ConnectedS σ := by
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, hc⟩ := h
  intro hσ
  have := hσ (Finset.univ.filter fun k => m k = true) ⟨i, by simp [hi]⟩
    (fun x k hk => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hc x k hk)
  have hj' : j ∈ Finset.univ.filter fun k => m k = true := by
    rw [this]; exact Finset.mem_univ _
  simp [hj] at hj'

/-- A permutation given by its two tables. -/
structure PD where
  f : Fin 7 → Fin 7
  g : Fin 7 → Fin 7
  deriving DecidableEq

/-- The two tables are mutually inverse. -/
def PD.Valid (P : PD) : Prop := ∀ i, P.g (P.f i) = i ∧ P.f (P.g i) = i

instance (P : PD) : Decidable P.Valid :=
  inferInstanceAs (Decidable (∀ i, P.g (P.f i) = i ∧ P.f (P.g i) = i))

/-- The permutation of a valid table pair. -/
def PD.toPerm (P : PD) (h : P.Valid) : Equiv.Perm (Fin 7) :=
  ⟨P.f, P.g, fun i => (h i).1, fun i => (h i).2⟩

/-- Relabel gluing data by a table pair. -/
def relabelS (σ : Sig) (P : PD) : Sig := fun x i => P.f (σ x (P.g i))

theorem iso_relabel {σ : Sig} {P : PD} (h : P.Valid) : IsoS σ (relabelS σ P) :=
  ⟨P.toPerm h, fun x i => by
    show P.f (σ x (P.g (P.f i))) = P.f (σ x i)
    rw [(h i).1]⟩

theorem relabel_invol {f : Fin 7 → Fin 7} {P : PD} (h : P.Valid) (hf : IsInvol f) :
    IsInvol (fun i => P.f (f (P.g i))) := by
  intro i
  show P.f (f (P.g (P.f (f (P.g i))))) = i
  rw [(h _).1, hf, (h i).2]

/-- Gluing data from three maps. -/
def sig3 (a b c : Fin 7 → Fin 7) : Sig
  | .a => a
  | .b => b
  | .c => c

/-! ## Word traces -/

/-- Diagonal sign of `A_x` at tile `i` (`-1` on a boundary side). -/
def sgn (σ : Sig) (x : Colour) (i : Fin 7) : ℤ := if σ x i = i then -1 else 1

/-- Sign accumulated along the word `w` starting at tile `i`. -/
def wsign (σ : Sig) : List Colour → Fin 7 → ℤ
  | [], _ => 1
  | x :: w, i => sgn σ x i * wsign σ w (σ x i)

/-- End tile of the walk along `w` starting at `i`. -/
def wend (σ : Sig) : List Colour → Fin 7 → Fin 7
  | [], i => i
  | x :: w, i => wend σ w (σ x i)

/-- Signed count of closed walks along `w`. -/
def walkTrace (σ : Sig) (w : List Colour) : ℤ :=
  ∑ i : Fin 7, if wend σ w i = i then wsign σ w i else 0

/-- Product of reflection matrices along a word. -/
def wordMat (D : Drum) (w : List Colour) : Matrix (Fin 7) (Fin 7) ℚ := (w.map D.matQ).prod

theorem matQ_apply (D : Drum) (x : Colour) (i j : Fin 7) :
    D.matQ x i j = if D.σ x i = j then (if j = i then -1 else 1) else 0 := by
  simp only [Drum.matQ, Matrix.map_apply, Drum.mat, Matrix.of_apply]
  split_ifs <;> simp

theorem matQ_mul_apply (D : Drum) (x : Colour) (M : Matrix (Fin 7) (Fin 7) ℚ) (i j : Fin 7) :
    (D.matQ x * M) i j = (sgn D.σ x i : ℚ) * M (D.σ x i) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (D.σ x i)]
  · rw [matQ_apply, if_pos rfl]
    unfold sgn
    split_ifs <;> simp
  · intro k _ hk
    rw [matQ_apply, if_neg (Ne.symm hk), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem wordMat_cons (D : Drum) (x : Colour) (w : List Colour) :
    wordMat D (x :: w) = D.matQ x * wordMat D w := by
  simp [wordMat]

theorem wordMat_apply (D : Drum) (w : List Colour) (i j : Fin 7) :
    wordMat D w i j = (wsign D.σ w i : ℚ) * (if wend D.σ w i = j then 1 else 0) := by
  induction w generalizing i with
  | nil => simp [wordMat, wsign, wend, Matrix.one_apply]
  | cons x w ih =>
    rw [wordMat_cons, matQ_mul_apply, ih]
    simp only [wsign, wend]
    push_cast
    ring

theorem trace_wordMat (D : Drum) (w : List Colour) :
    (wordMat D w).trace = (walkTrace D.σ w : ℚ) := by
  simp only [Matrix.trace, Matrix.diag, wordMat_apply, walkTrace]
  push_cast
  refine Finset.sum_congr rfl (fun i _ => ?_)
  split_ifs <;> simp

/-- Transplantable drums have equal word traces. -/
theorem Transplantable.walkTrace_eq {D D' : Drum} (h : Transplantable D D') (w : List Colour) :
    walkTrace D.σ w = walkTrace D'.σ w := by
  obtain ⟨T, hT, hs⟩ := h.similar
  have hdet := (Matrix.isUnit_iff_isUnit_det T).mp hT
  have h1 : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T hdet
  have h2 : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T hdet
  have hw : ∀ w, wordMat D' w = T * wordMat D w * T⁻¹ := by
    intro w
    induction w with
    | nil => simp [wordMat, h1]
    | cons x w ih =>
      rw [wordMat_cons, wordMat_cons, ih, hs x]
      calc T * D.matQ x * T⁻¹ * (T * wordMat D w * T⁻¹)
          = T * D.matQ x * (T⁻¹ * T) * wordMat D w * T⁻¹ := by
            simp only [Matrix.mul_assoc]
        _ = T * (D.matQ x * wordMat D w) * T⁻¹ := by
            rw [h2, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
  have htr : (wordMat D' w).trace = (wordMat D w).trace := by
    rw [hw, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h2, Matrix.one_mul]
  rw [trace_wordMat, trace_wordMat] at htr
  exact_mod_cast htr.symm

section iso
variable {σ τ : Sig} {p : Equiv.Perm (Fin 7)} (hp : ∀ x i, τ x (p i) = p (σ x i))
include hp

theorem wend_iso : ∀ (w : List Colour) (i : Fin 7), wend τ w (p i) = p (wend σ w i)
  | [], _ => rfl
  | x :: w, i => by
    simp only [wend]
    rw [hp, wend_iso w]

theorem sgn_iso (x : Colour) (i : Fin 7) : sgn τ x (p i) = sgn σ x i := by
  simp only [sgn, hp, Equiv.apply_eq_iff_eq]

theorem wsign_iso : ∀ (w : List Colour) (i : Fin 7), wsign τ w (p i) = wsign σ w i
  | [], _ => rfl
  | x :: w, i => by
    simp only [wsign]
    rw [sgn_iso hp, hp, wsign_iso w]

theorem walkTrace_iso (w : List Colour) : walkTrace τ w = walkTrace σ w := by
  unfold walkTrace
  rw [← Equiv.sum_comp p]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [wend_iso hp, wsign_iso hp, Equiv.apply_eq_iff_eq]

end iso

/-- The classification key: the selected word traces, packed in base 16. -/
def keyN (σ : Sig) : ℕ :=
  words.foldr (fun w acc => acc * 16 + (walkTrace σ w + 8).toNat) 0

theorem keyN_iso {σ τ : Sig} (h : IsoS σ τ) : keyN τ = keyN σ := by
  obtain ⟨p, hp⟩ := h
  unfold keyN
  rw [show walkTrace τ = walkTrace σ from funext (walkTrace_iso hp)]

theorem Transplantable.keyN_eq {D D' : Drum} (h : Transplantable D D') :
    keyN D.σ = keyN D'.σ := by
  unfold keyN
  rw [show walkTrace D.σ = walkTrace D'.σ from funext (Transplantable.walkTrace_eq h)]

/-! ## Fan lengths -/

/-- One closure step inside the `xy`-subgraph. -/
def fstep (σ : Sig) (x y : Colour) (S : Finset (Fin 7)) : Finset (Fin 7) :=
  S ∪ S.image (σ x) ∪ S.image (σ y)

/-- The `xy`-component of tile `i` (six closure steps suffice on seven tiles). -/
def comp (σ : Sig) (x y : Colour) (i : Fin 7) : Finset (Fin 7) := (fstep σ x y)^[6] {i}

/-- `K_xy`: the number of tiles in a largest `xy`-component. -/
def fanLen (σ : Sig) (x y : Colour) : ℕ := Finset.univ.sup fun i => (comp σ x y i).card

/-- `(K_ab, K_bc, K_ca)`. -/
def fanTriple (σ : Sig) : ℕ × ℕ × ℕ := (fanLen σ .a .b, fanLen σ .b .c, fanLen σ .c .a)

section fan
variable {σ τ : Sig} {p : Equiv.Perm (Fin 7)} (hp : ∀ x i, τ x (p i) = p (σ x i))
include hp

theorem fstep_image (x y : Colour) (S : Finset (Fin 7)) :
    fstep τ x y (S.image p) = (fstep σ x y S).image p := by
  have hx : τ x ∘ p = p ∘ σ x := funext (hp x)
  have hy : τ y ∘ p = p ∘ σ y := funext (hp y)
  simp only [fstep, Finset.image_union, Finset.image_image, hx, hy]

theorem iter_image (x y : Colour) (n : ℕ) (S : Finset (Fin 7)) :
    (fstep τ x y)^[n] (S.image p) = ((fstep σ x y)^[n] S).image p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, fstep_image hp]

theorem comp_iso (x y : Colour) (i : Fin 7) : comp τ x y (p i) = (comp σ x y i).image p := by
  unfold comp
  rw [← iter_image hp, Finset.image_singleton]

theorem fanLen_iso (x y : Colour) : fanLen τ x y = fanLen σ x y := by
  unfold fanLen
  apply le_antisymm
  · apply Finset.sup_le
    intro j _
    rw [show j = p (p.symm j) by simp, comp_iso hp, Finset.card_image_of_injective _ p.injective]
    exact Finset.le_sup (f := fun i => (comp σ x y i).card) (Finset.mem_univ _)
  · apply Finset.sup_le
    intro i _
    rw [← Finset.card_image_of_injective (comp σ x y i) p.injective, ← comp_iso hp]
    exact Finset.le_sup (f := fun j => (comp τ x y j).card) (Finset.mem_univ _)

end fan

theorem fanTriple_iso {σ τ : Sig} (h : IsoS σ τ) : fanTriple τ = fanTriple σ := by
  obtain ⟨p, hp⟩ := h
  simp only [fanTriple, fanLen_iso hp]

/-! ## Certificate formats and checks -/

/-- Colour-`a` certificate: `P` conjugates `f` to the representative `aReps r`. -/
structure ACert where
  f : Fin 7 → Fin 7
  r : Fin 4
  P : PD

abbrev ACheck (c : ACert) : Prop :=
  c.P.Valid ∧ ∀ i, aReps c.r (c.P.f i) = c.P.f (c.f i)

/-- Colour-`b` certificate: `Q` commutes with `aReps r` and conjugates `g` to `abB n`. -/
structure BCert where
  g : Fin 7 → Fin 7
  n : Fin 54
  Q : PD

abbrev BCheck (r : Fin 4) (c : BCert) : Prop :=
  c.Q.Valid ∧ abA c.n = aReps r ∧ (∀ i, aReps r (c.Q.f i) = c.Q.f (aReps r i)) ∧
    ∀ i, abB c.n (c.Q.f i) = c.Q.f (c.g i)

structure BShard where
  r : Fin 4
  C : List BCert

abbrev BShardOK (s : BShard) : Prop :=
  s.C.map BCert.g = involList ∧ ∀ c ∈ s.C, BCheck s.r c

/-- Representative record: gluing data `(a, b, c)`, its key, and (for the fourteen drums of
the seven transplantable pairs) the pair index, side, and a relabelling onto the stage-1 drum. -/
structure RepRec where
  a : Fin 7 → Fin 7
  b : Fin 7 → Fin 7
  c : Fin 7 → Fin 7
  key : ℕ
  tie : Option (Fin 7 × Bool × PD)
  deriving DecidableEq

def recSig (e : RepRec) : Sig := sig3 e.a e.b e.c

/-- Colour-`c` certificate: disconnected (mask), or relabelled onto a representative. -/
inductive CCert
  | disc (h : Fin 7 → Fin 7) (m : Fin 7 → Bool)
  | iso (h : Fin 7 → Fin 7) (c : Fin 7 → Fin 7) (S : PD)

def CCert.h : CCert → (Fin 7 → Fin 7)
  | .disc h _ => h
  | .iso h _ _ => h

def CCheck (a b : Fin 7 → Fin 7) (Rn : List RepRec) : CCert → Prop
  | .disc h m => DiscOK (sig3 a b h) m
  | .iso h c S => c ∈ Rn.map RepRec.c ∧ S.Valid ∧
      ∀ x i, sig3 a b c x (S.f i) = S.f (sig3 a b h x i)

instance : ∀ a b Rn c, Decidable (CCheck a b Rn c)
  | a, b, _, .disc h m => inferInstanceAs (Decidable (DiscOK (sig3 a b h) m))
  | a, b, Rn, .iso h c S => inferInstanceAs (Decidable (c ∈ Rn.map RepRec.c ∧ S.Valid ∧
      ∀ x i, sig3 a b c x (S.f i) = S.f (sig3 a b h x i)))

/-- The fourteen drums of the seven pairs of `Frohman.Drums`. -/
def pairA : Fin 7 → Drum := ![P0A, P1A, P2A, P3A, P4A, P5A, P6A]
def pairB : Fin 7 → Drum := ![P0B, P1B, P2B, P3B, P4B, P5B, P6B]

def pairSig (k : Fin 7) : Bool → Sig
  | true => (pairA k).σ
  | false => (pairB k).σ

def TieOKo (e : RepRec) : Option (Fin 7 × Bool × PD) → Prop
  | none => True
  | some (k, b, P) => P.Valid ∧ ∀ x i, pairSig k b x (P.f i) = P.f (recSig e x i)

instance : ∀ e o, Decidable (TieOKo e o)
  | _, none => instDecidableTrue
  | e, some (k, b, P) => inferInstanceAs (Decidable (P.Valid ∧
      ∀ x i, pairSig k b x (P.f i) = P.f (recSig e x i)))

def tieRelo : Option (Fin 7 × Bool × PD) → Option (Fin 7 × Bool × PD) → Prop
  | some (k, b, _), some (k', b', _) => k = k' ∧ b ≠ b'
  | _, _ => False

instance : ∀ o o', Decidable (tieRelo o o')
  | some (k, b, _), some (k', b', _) => inferInstanceAs (Decidable (k = k' ∧ b ≠ b'))
  | none, _ => instDecidableFalse
  | some _, none => instDecidableFalse

abbrev RecOK (a b : Fin 7 → Fin 7) (e : RepRec) : Prop :=
  e.a = a ∧ e.b = b ∧ keyN (recSig e) = e.key ∧ TieOKo e e.tie

/-- Global key-uniqueness: equal keys mean the same representative, or a tie pair
(one of the seven transplantable, non-isomorphic pairs). -/
abbrev KeysUnique (R : List RepRec) : Prop :=
  ∀ e ∈ R, ∀ e' ∈ R, e.key = e'.key →
    recSig e = recSig e' ∨ tieRelo e.tie e'.tie

structure Shard where
  a : Fin 7 → Fin 7
  b : Fin 7 → Fin 7
  R : List RepRec
  C : List CCert

abbrev ShardOK (s : Shard) : Prop :=
  s.C.map CCert.h = involList ∧ (∀ c ∈ s.C, CCheck s.a s.b s.R c) ∧ ∀ e ∈ s.R, RecOK s.a s.b e

/-- All representatives of a list of shards. -/
def allReps : List Shard → List RepRec
  | [] => []
  | s :: L => s.R ++ allReps L

theorem mem_allReps_iff {e : RepRec} : ∀ L : List Shard, e ∈ allReps L ↔ ∃ s ∈ L, e ∈ s.R
  | [] => by simp [allReps]
  | s :: L => by simp [allReps, mem_allReps_iff L]

end Frohman.Classify
