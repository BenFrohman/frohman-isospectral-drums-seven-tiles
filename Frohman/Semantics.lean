/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Frohman
import Frohman.Paper
import Frohman.Theorem1

/-!
# Semantics lock (Truth Gate)

`formal_claim` is what the Lean development proves (`Frohman.lean`, `Frohman/Paper.lean`, and
`Frohman/Theorem1.lean` for Theorem 1).
`paper_claim` is an independent, literal transcription of the reworded statements of the
paper (Lemma 1, Corollary 1 (i) and (ii), conditional Proposition 1, Theorem 1).  It uses its
own definitions (`PaperSector`, a polar description of sectors; `closure D \ D` for the
boundary of an open set; raw angle and fan-length data instead of `FanRealization`; an explicit
disjunction of the seven fan triples instead of `certifiedTriples`; for Theorem 1 raw
involutions `Fin 3 → Fin 7 → Fin 7`, explicit reflection matrices, a `Set`-based connectivity,
an explicit mirror formula and the interior of the union of the placed triangles) and does not
mention `formal_claim` or any declaration of the Lean development.

Paper file: `frohman_isospectral_drums.tex`, sha256 `7f9ff5764ea186c5b9a7fc5fe38b4fd8f920f43528e37adb6f2be45003419e20`
(also recorded in `truth-gate.lock.json` and checked by `scripts/verify-lock.sh`).
Sections: Part A (Definitions 1-2, Lemma 1, Corollary 1, Proposition 1, Theorem 1).
Verbatim quotes of the LaTeX source:
  > Let \(D\subset\mathbb{C}\) be open and convex, let \(p\in\partial D\), let \(k\) be a natural number, \(\theta,\varphi_0\in\mathbb{R}\) and \(\varepsilon>0\). If \(S(p,\varphi_0,k\theta,\varepsilon)\subseteq D\), then \(k\theta\le\pi\).
  > Let \(D\subset\mathbb{C}\) be open. Let \(\theta_{ab},\theta_{bc},\theta_{ca}>0\) with \(\theta_{ab}+\theta_{bc}+\theta_{ca}=\pi\), let \(K_{ab},K_{bc},K_{ca}\ge1\) be integers, and suppose \(D\) has a \(K_{xy}\)-fan corner of angle \(\theta_{xy}\) for each of \(xy=ab,bc,ca\). Put \(\Sigma=\frac1{K_{ab}}+\frac1{K_{bc}}+\frac1{K_{ca}}\).
  > \item[(i)] If \(D\) is convex, then \(\theta_{xy}\le\pi/K_{xy}\) for each pair, \(\pi\le\pi\Sigma\), and \(\Sigma\ge1\).
  > \item[(ii)] (No convexity assumed.) If \(\Sigma<1\), then there are \(p\in\partial D\), \(\varphi_0\in\mathbb{R}\), \(\varepsilon>0\) and \(\alpha\in\mathbb{R}\) with \(S(p,\varphi_0,\alpha,\varepsilon)\subseteq D\), \(\alpha\ge\pi/\Sigma\) and \(\alpha>\pi\).
  > In the setting of Corollary~\ref{cor:sum} (open \(D\), angles \(\theta_{xy}>0\) summing to \(\pi\), and a \(K_{xy}\)-fan corner of angle \(\theta_{xy}\) for each pair), suppose \((K_{ab},K_{bc},K_{ca})\) is one of \((3,3,4),(3,4,3),(4,3,3),(3,4,4),(4,3,4),(4,4,3),(4,4,4)\). Then \(D\) is not convex, and there are \(p\in\partial D\), \(\varphi_0\), \(\varepsilon>0\) and \(\alpha\ge12\pi/11\) with \(S(p,\varphi_0,\alpha,\varepsilon)\subseteq D\).
  > Let \(D\subset\mathbb{C}\) be open, \(\theta>0\) and \(K\ge1\) an integer. \(D\) has a \emph{\(K\)-fan corner of angle \(\theta\)} if there are a boundary point \(p\in\partial D\), a direction \(\varphi_0\in\mathbb{R}\) and \(\varepsilon>0\) such that
  > Let \(\sigma,\tau\) be connected seven-tile drums (involutions \(\sigma_x,\tau_x\) of the seven tiles for \(x=a,b,c\)) that form a transplantable pair and whose graphs are not relabellings of each other. Let \(v_{ab},v_{bc},v_{ca}\in\mathbb{C}\) be non-collinear, \(v_{xy}\) being the common vertex of the sides \(x\) and \(y\), and let \(D\) and \(D'\) be unfoldings of \(\sigma\) and \(\tau\) with this triangle: tile \(i\) is the image of the triangle under an isometry \(g_i\) of the plane, tiles glued along a side are mirror images across that side, the domain is the interior of the union of the seven tiles, and every unglued side lies on the boundary of the domain. Then neither \(D\) nor \(D'\) is convex, and each of them contains a sector \(S(p,\varphi_0,\alpha,\varepsilon)\) with \(p\) on its boundary, \(\varepsilon>0\) and \(\alpha\ge12\pi/11\).

Proposition 1 is a conditional implication (fan data with a certified triple implies
non-convexity and a corner of opening at least 12π/11), as in `Frohman.frohman_theorem`.
Theorem 1 (fourth conjunct) is unconditional: the classification of the seven-tile pairs and
the fan data are proved in Lean; its hypotheses are the paper's setting (connected,
transplantable drums that are not relabellings of each other, an unfolding by one
non-degenerate triangle, unglued sides on the boundary).

STATUS: the transcription of Part A without Theorem 1 (Definitions 1-2, Lemma 1, Corollary 1,
Proposition 1) was APPROVED by the author, Frohman, Benjamin Stanley
(ORCID 0009-0006-7068-3718), on 2026-12-07 (messages t473u 'go ahead!', t475u 'merge it green').
The Theorem 1 transcription (the fourth conjunct of `paper_claim` and the definitions
`PaperReflMatrix` through `PaperNonconvexCorner`) was APPROVED by the author,
Benjamin Stanley Frohman, in his own typed words, "I approve", on 2026-12-09 at 23:29 CT
(a threaded reply to the request to approve the Theorem 1 wording).
-/

namespace Frohman.Semantics

-- BEGIN PAPER TRANSCRIPTION
/-- Definition 1 (open sector), polar form: `0 < |z - p| < ε` and `z - p = |z - p| e^{iφ}`
with `φ₀ < φ < φ₀ + α`. -/
def PaperSector (p : ℂ) (φ₀ α ε : ℝ) : Set ℂ :=
  {z | 0 < ‖z - p‖ ∧ ‖z - p‖ < ε ∧
    ∃ φ : ℝ, φ₀ < φ ∧ φ < φ₀ + α ∧
      z - p = ((‖z - p‖ : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)}

/-- §1: the reflection matrix of side type `j` (`0, 1, 2` for `a, b, c`) of a gluing
`σ : Fin 3 → Fin 7 → Fin 7`: entry `(r, c)` is `1` if tile `r` is glued to tile `c ≠ r` along
side `j`, `-1` if `c = r` and side `j` of tile `r` is free, and `0` otherwise. -/
def PaperReflMatrix (σ : Fin 3 → Fin 7 → Fin 7) (j : Fin 3) : Matrix (Fin 7) (Fin 7) ℚ :=
  Matrix.of fun r c => if σ j r = c then (if c = r then -1 else 1) else 0

/-- §1: transplantable: an invertible `T` with `T A_j = B_j T` for the three side types. -/
def PaperTransplantable (σ τ : Fin 3 → Fin 7 → Fin 7) : Prop :=
  ∃ T : Matrix (Fin 7) (Fin 7) ℚ, T.det ≠ 0 ∧ ∀ j, T * PaperReflMatrix σ j = PaperReflMatrix τ j * T

/-- Connected gluing: the only nonempty set of tiles closed under all gluings is everything. -/
def PaperConnected (σ : Fin 3 → Fin 7 → Fin 7) : Prop :=
  ∀ S : Set (Fin 7), S.Nonempty → (∀ j i, i ∈ S → σ j i ∈ S) → S = Set.univ

/-- `τ` is a relabelling of the tiles of `σ`. -/
def PaperRelabelling (σ τ : Fin 3 → Fin 7 → Fin 7) : Prop :=
  ∃ e : Fin 7 ≃ Fin 7, ∀ j i, τ j (e i) = e (σ j i)

/-- Endpoints of side `j` of the triangle with vertices `Vab, Vbc, Vca`: side `a` (`j = 0`)
joins `Vca, Vab`, side `b` (`j = 1`) joins `Vab, Vbc`, side `c` (`j = 2`) joins `Vbc, Vca`. -/
def PaperSideEnds (Vab Vbc Vca : ℂ) (j : Fin 3) : ℂ × ℂ := ![(Vca, Vab), (Vab, Vbc), (Vbc, Vca)] j

/-- The mirror reflection of the plane in the line through `P ≠ Q`. -/
noncomputable def PaperMirror (P Q z : ℂ) : ℂ := P + (Q - P) * (starRingEnd ℂ) ((z - P) / (Q - P))

/-- The domain: the interior of the union of the seven placed tiles `G i (triangle)`. -/
def PaperDomain (Vab Vbc Vca : ℂ) (G : Fin 7 → ℂ → ℂ) : Set ℂ :=
  interior (⋃ i, G i '' convexHull ℝ {Vab, Vbc, Vca})

/-- Tile `i` is the image of the triangle under the isometry `G i`; tiles glued along side `j`
are mirror images across that side; every unglued side lies on the boundary of the domain. -/
def PaperPlaced (σ : Fin 3 → Fin 7 → Fin 7) (Vab Vbc Vca : ℂ) (G : Fin 7 → ℂ → ℂ) : Prop :=
  (∀ i, Isometry (G i)) ∧
  (∀ j i, σ j i ≠ i →
    G (σ j i) = G i ∘ PaperMirror (PaperSideEnds Vab Vbc Vca j).1 (PaperSideEnds Vab Vbc Vca j).2) ∧
  (∀ j i, σ j i = i →
    G i '' segment ℝ (PaperSideEnds Vab Vbc Vca j).1 (PaperSideEnds Vab Vbc Vca j).2 ⊆
      closure (PaperDomain Vab Vbc Vca G) \ PaperDomain Vab Vbc Vca G)

/-- Conclusion of Theorem 1 for one domain. -/
def PaperNonconvexCorner (D : Set ℂ) : Prop :=
  ¬ Convex ℝ D ∧ ∃ p ∈ closure D \ D, ∃ ε > 0, ∃ φ₀ α : ℝ, 12 * Real.pi / 11 ≤ α ∧
    PaperSector p φ₀ α ε ⊆ D

/-- Paper statements: Lemma 1, Corollary 1 (i) and (ii), Proposition 1 (conditional),
Theorem 1 (seven-tile pairs: side types `0, 1, 2` are `a, b, c`; a drum is a triple of
involutions of the seven tiles).
A `K`-fan corner of angle `θ` (Definition 2) is written out: a boundary point
`p ∈ ∂D = closure D \ D`, `ε > 0`, `φ₀` with `PaperSector p φ₀ (K θ) ε ⊆ D`. -/
def paper_claim : Prop :=
  (∀ D : Set ℂ, IsOpen D → Convex ℝ D → ∀ p ∈ closure D \ D, ∀ (k : ℕ) (θ φ₀ ε : ℝ),
      0 < ε → PaperSector p φ₀ ((k : ℝ) * θ) ε ⊆ D → (k : ℝ) * θ ≤ Real.pi) ∧
  (∀ D : Set ℂ, IsOpen D → ∀ θab θbc θca : ℝ, 0 < θab → 0 < θbc → 0 < θca →
      θab + θbc + θca = Real.pi → ∀ Kab Kbc Kca : ℕ, 0 < Kab → 0 < Kbc → 0 < Kca →
      (∃ p ∈ closure D \ D, ∃ ε > 0, ∃ φ₀ : ℝ, PaperSector p φ₀ ((Kab : ℝ) * θab) ε ⊆ D) →
      (∃ p ∈ closure D \ D, ∃ ε > 0, ∃ φ₀ : ℝ, PaperSector p φ₀ ((Kbc : ℝ) * θbc) ε ⊆ D) →
      (∃ p ∈ closure D \ D, ∃ ε > 0, ∃ φ₀ : ℝ, PaperSector p φ₀ ((Kca : ℝ) * θca) ε ⊆ D) →
      (Convex ℝ D →
        θab ≤ Real.pi / Kab ∧ θbc ≤ Real.pi / Kbc ∧ θca ≤ Real.pi / Kca ∧
        Real.pi ≤ Real.pi * (1 / (Kab : ℝ) + 1 / (Kbc : ℝ) + 1 / (Kca : ℝ)) ∧
        1 ≤ 1 / (Kab : ℝ) + 1 / (Kbc : ℝ) + 1 / (Kca : ℝ)) ∧
      (1 / (Kab : ℝ) + 1 / (Kbc : ℝ) + 1 / (Kca : ℝ) < 1 →
        ∃ p ∈ closure D \ D, ∃ ε > 0, ∃ φ₀ α : ℝ,
          Real.pi / (1 / (Kab : ℝ) + 1 / (Kbc : ℝ) + 1 / (Kca : ℝ)) ≤ α ∧ Real.pi < α ∧
          PaperSector p φ₀ α ε ⊆ D)) ∧
  (∀ D : Set ℂ, IsOpen D → ∀ θab θbc θca : ℝ, 0 < θab → 0 < θbc → 0 < θca →
      θab + θbc + θca = Real.pi → ∀ Kab Kbc Kca : ℕ,
      ((Kab, Kbc, Kca) = (3, 3, 4) ∨ (Kab, Kbc, Kca) = (3, 4, 3) ∨ (Kab, Kbc, Kca) = (4, 3, 3) ∨
        (Kab, Kbc, Kca) = (3, 4, 4) ∨ (Kab, Kbc, Kca) = (4, 3, 4) ∨
        (Kab, Kbc, Kca) = (4, 4, 3) ∨ (Kab, Kbc, Kca) = (4, 4, 4)) →
      (∃ p ∈ closure D \ D, ∃ ε > 0, ∃ φ₀ : ℝ, PaperSector p φ₀ ((Kab : ℝ) * θab) ε ⊆ D) →
      (∃ p ∈ closure D \ D, ∃ ε > 0, ∃ φ₀ : ℝ, PaperSector p φ₀ ((Kbc : ℝ) * θbc) ε ⊆ D) →
      (∃ p ∈ closure D \ D, ∃ ε > 0, ∃ φ₀ : ℝ, PaperSector p φ₀ ((Kca : ℝ) * θca) ε ⊆ D) →
      ¬ Convex ℝ D ∧
        ∃ p ∈ closure D \ D, ∃ ε > 0, ∃ φ₀ α : ℝ, 12 * Real.pi / 11 ≤ α ∧
          PaperSector p φ₀ α ε ⊆ D) ∧
  (∀ σ τ : Fin 3 → Fin 7 → Fin 7, (∀ j i, σ j (σ j i) = i) → (∀ j i, τ j (τ j i) = i) →
    PaperConnected σ → PaperConnected τ → PaperTransplantable σ τ → ¬ PaperRelabelling σ τ →
    ∀ Vab Vbc Vca : ℂ, ¬ Collinear ℝ ({Vab, Vbc, Vca} : Set ℂ) →
    ∀ G G' : Fin 7 → ℂ → ℂ, PaperPlaced σ Vab Vbc Vca G → PaperPlaced τ Vab Vbc Vca G' →
    PaperNonconvexCorner (PaperDomain Vab Vbc Vca G) ∧
      PaperNonconvexCorner (PaperDomain Vab Vbc Vca G'))
-- END PAPER TRANSCRIPTION

open Frohman Frohman.Drums Frohman.Classify Frohman.Unfold

/-- What the Lean development proves, stated with its own definitions (`openSector`,
`frontier`, `recipSum`, `FanRealization`, `certifiedTriples`, and for Theorem 1 the drums,
`Unfolding` and `BoundarySides` of `Frohman/Unfold.lean`, `Frohman/FanWalk.lean`). -/
def formal_claim : Prop :=
  (∀ D : Set ℂ, IsOpen D → Convex ℝ D → ∀ p ∈ frontier D, ∀ (k : ℕ) (θ φ₀ r : ℝ),
      0 < r → openSector p r φ₀ ((k : ℝ) * θ) ⊆ D → (k : ℝ) * θ ≤ Real.pi) ∧
  (∀ D : Set ℂ, IsOpen D → ∀ F : FanRealization D, 0 < F.Kab → 0 < F.Kbc → 0 < F.Kca →
      (Convex ℝ D →
        F.θab ≤ Real.pi / F.Kab ∧ F.θbc ≤ Real.pi / F.Kbc ∧ F.θca ≤ Real.pi / F.Kca ∧
        Real.pi ≤ Real.pi * recipSum F.Kab F.Kbc F.Kca ∧ 1 ≤ recipSum F.Kab F.Kbc F.Kca) ∧
      (recipSum F.Kab F.Kbc F.Kca < 1 →
        ∃ p ∈ frontier D, ∃ r > 0, ∃ φ₀ α : ℝ,
          Real.pi / recipSum F.Kab F.Kbc F.Kca ≤ α ∧ Real.pi < α ∧ openSector p r φ₀ α ⊆ D)) ∧
  (∀ D : Set ℂ, IsOpen D → SevenTileCertifiedFans D →
      ¬ Convex ℝ D ∧
        ∃ p ∈ frontier D, ∃ r > 0, ∃ φ₀ α : ℝ, 12 * Real.pi / 11 ≤ α ∧ openSector p r φ₀ α ⊆ D) ∧
  (∀ D D' : Drum, Connected D → Connected D' → Transplantable D D' → ¬ Iso D D' →
    ∀ (T : Triangle) (U : Unfolding D T), U.BoundarySides →
    ∀ U' : Unfolding D' T, U'.BoundarySides →
    (¬ Convex ℝ U.domain ∧ ∃ p ∈ frontier U.domain, ∃ r > 0, ∃ φ₀ α : ℝ,
        12 * Real.pi / 11 ≤ α ∧ openSector p r φ₀ α ⊆ U.domain) ∧
      (¬ Convex ℝ U'.domain ∧ ∃ p ∈ frontier U'.domain, ∃ r > 0, ∃ φ₀ α : ℝ,
        12 * Real.pi / 11 ≤ α ∧ openSector p r φ₀ α ⊆ U'.domain))

/-- The Lean development inhabits `formal_claim`. -/
theorem formal_claim_holds : formal_claim :=
  ⟨fun _ ho hc _ hp _ _ _ _ hr hs => corner_lemma ho hc hp hr hs,
   fun _ ho F hab hbc hca =>
     ⟨fun hc => corollary_one_convex ho hc F hab hbc hca,
      fun hlt => corollary_one_corner F hab hbc hca hlt⟩,
   fun D ho hF => frohman_theorem D ho hF,
   fun _ _ hD hD' hT hne _ U hU U' hU' => theorem_one hD hD' hT hne U hU U' hU'⟩

/-- Polar and parametric descriptions of an open sector agree. -/
theorem sector_eq (p : ℂ) (r φ₀ α : ℝ) : openSector p r φ₀ α = PaperSector p φ₀ α r := by
  ext z
  constructor
  · rintro ⟨t, φ, ht, htr, h1, h2, rfl⟩
    have hn : ‖(p + (t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) - p‖ = t := by
      rw [add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg ht.le]
    refine ⟨?_, ?_, φ, h1, h2, ?_⟩ <;> rw [hn]
    · exact ht
    · exact htr
    · simp
  · rintro ⟨h0, hε, φ, h1, h2, h3⟩
    exact ⟨‖z - p‖, φ, h0, hε, h1, h2, by rw [← h3]; ring⟩

/-! ### Bridge between the two descriptions -/

/-- Side types `0, 1, 2` of the paper are the colours `a, b, c`. -/
def colOf : Fin 3 → Colour := ![.a, .b, .c]

/-- The index of a colour. -/
def finOf : Colour → Fin 3
  | .a => 0
  | .b => 1
  | .c => 2

theorem colOf_finOf (x : Colour) : colOf (finOf x) = x := by cases x <;> rfl

theorem finOf_colOf (j : Fin 3) : finOf (colOf j) = j := by fin_cases j <;> rfl

section rel

variable {D D' : Drum} {σ τ : Fin 3 → Fin 7 → Fin 7}

theorem matQ_eq (h : ∀ x, D.σ x = σ (finOf x)) (x : Colour) :
    D.matQ x = PaperReflMatrix σ (finOf x) := by
  ext r c
  simp only [Drum.matQ, Drum.mat, Matrix.map_apply, Matrix.of_apply, PaperReflMatrix, h]
  split_ifs <;> simp

theorem connected_iff (h : ∀ x, D.σ x = σ (finOf x)) : Connected D ↔ PaperConnected σ := by
  constructor
  · intro hD S hS hcl
    classical
    have hF := hD (Finset.univ.filter (· ∈ S))
      (by obtain ⟨i, hi⟩ := hS; exact ⟨i, by simpa using hi⟩)
      (fun x i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rw [h]; exact hcl _ _ hi)
    ext i
    simp only [Set.mem_univ, iff_true]
    have : i ∈ Finset.univ.filter (· ∈ S) := by rw [hF]; exact Finset.mem_univ i
    simpa using this
  · intro hP S hS hcl
    have := hP (↑S) (Finset.coe_nonempty.2 hS) (fun j i hi => by
      have := hcl (colOf j) i hi
      rwa [h, finOf_colOf] at this)
    exact Finset.coe_eq_univ.1 this

theorem transplantable_iff (h : ∀ x, D.σ x = σ (finOf x)) (h' : ∀ x, D'.σ x = τ (finOf x)) :
    Transplantable D D' ↔ PaperTransplantable σ τ := by
  constructor
  · rintro ⟨T, hu, hT⟩
    refine ⟨T, ((Matrix.isUnit_iff_isUnit_det T).1 hu).ne_zero, fun j => ?_⟩
    have := hT (colOf j)
    rwa [matQ_eq h, matQ_eq h', finOf_colOf] at this
  · rintro ⟨T, hd, hT⟩
    refine ⟨T, (Matrix.isUnit_iff_isUnit_det T).2 (isUnit_iff_ne_zero.2 hd), fun x => ?_⟩
    rw [matQ_eq h, matQ_eq h']
    exact hT _

theorem iso_iff (h : ∀ x, D.σ x = σ (finOf x)) (h' : ∀ x, D'.σ x = τ (finOf x)) :
    Iso D D' ↔ PaperRelabelling σ τ := by
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨p, fun j i => ?_⟩
    have := hp (colOf j) i
    rwa [h, h', finOf_colOf] at this
  · rintro ⟨e, he⟩
    exact ⟨e, fun x i => by rw [h, h']; exact he _ _⟩

end rel

theorem ends_eq (T : Triangle) (x : Colour) :
    T.ends x = PaperSideEnds T.vab T.vbc T.vca (finOf x) := by
  cases x <;> rfl

theorem sideRefl_eq (T : Triangle) (x : Colour) :
    T.sideRefl x = PaperMirror (PaperSideEnds T.vab T.vbc T.vca (finOf x)).1
      (PaperSideEnds T.vab T.vbc T.vca (finOf x)).2 := by
  rw [← ends_eq T x]
  funext z
  simp only [Triangle.sideRefl, Frohman.Unfold.refl, PaperMirror, map_div₀]
  ring

theorem side_eq (T : Triangle) (x : Colour) :
    T.side x = segment ℝ (PaperSideEnds T.vab T.vbc T.vca (finOf x)).1
      (PaperSideEnds T.vab T.vbc T.vca (finOf x)).2 := by
  rw [Triangle.side, ends_eq]

theorem domain_eq {Dr : Drum} {T : Triangle} (U : Unfolding Dr T) :
    U.domain = PaperDomain T.vab T.vbc T.vca U.g := rfl

theorem concl_iff {E : Set ℂ} (hE : IsOpen E) :
    (¬ Convex ℝ E ∧ ∃ p ∈ frontier E, ∃ r > 0, ∃ φ₀ α : ℝ,
        12 * Real.pi / 11 ≤ α ∧ openSector p r φ₀ α ⊆ E) ↔ PaperNonconvexCorner E := by
  simp only [PaperNonconvexCorner, hE.frontier_eq, sector_eq]

/-- An unfolding with free sides on the boundary is a placement of the paper. -/
theorem placed_of_unfolding {Dr : Drum} {σ : Fin 3 → Fin 7 → Fin 7}
    (h : ∀ x, Dr.σ x = σ (finOf x)) {T : Triangle} (U : Unfolding Dr T) (hU : U.BoundarySides) :
    PaperPlaced σ T.vab T.vbc T.vca U.g := by
  refine ⟨U.isometry, fun j i hne => ?_, fun j i hfix => ?_⟩
  · have := U.glue (colOf j) i (by rwa [h, finOf_colOf])
    rwa [sideRefl_eq, h, finOf_colOf] at this
  · have := hU (colOf j) i (by rwa [h, finOf_colOf])
    rwa [side_eq, finOf_colOf, U.isOpen_domain.frontier_eq] at this

/-- A placement of the paper is an unfolding with free sides on the boundary. -/
theorem unfolding_of_placed {Dr : Drum} {σ : Fin 3 → Fin 7 → Fin 7}
    (h : ∀ x, Dr.σ x = σ (finOf x)) {T : Triangle} {G : Fin 7 → ℂ → ℂ}
    (hP : PaperPlaced σ T.vab T.vbc T.vca G) :
    ∃ U : Unfolding Dr T, U.g = G ∧ U.BoundarySides := by
  refine ⟨⟨G, hP.1, fun x i hne => ?_⟩, rfl, fun x i hfix => ?_⟩
  · rw [sideRefl_eq, h]
    rw [h] at hne
    exact hP.2.1 _ i hne
  · rw [h] at hfix
    have := hP.2.2 _ i hfix
    have hO : IsOpen (PaperDomain T.vab T.vbc T.vca G) := isOpen_interior
    show G i '' T.side x ⊆ frontier (PaperDomain T.vab T.vbc T.vca G)
    rw [side_eq, hO.frontier_eq]
    exact this

theorem ne_of_noncollinear {p q r : ℂ} (h : ¬ Collinear ℝ ({p, q, r} : Set ℂ)) :
    p ≠ q ∧ q ≠ r ∧ r ≠ p := by
  refine ⟨fun e => h ?_, fun e => h ?_, fun e => h ?_⟩
  · rw [e]
    exact (collinear_pair ℝ q r).subset (by
      intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto)
  · rw [e]
    exact (collinear_pair ℝ p r).subset (by
      intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto)
  · rw [e]
    exact (collinear_pair ℝ p q).subset (by
      intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto)

/-- The triangle with given non-collinear vertices. -/
def triOf {p q r : ℂ} (h : ¬ Collinear ℝ ({p, q, r} : Set ℂ)) : Triangle where
  vab := p
  vbc := q
  vca := r
  ne_ab_bc := (ne_of_noncollinear h).1
  ne_bc_ca := (ne_of_noncollinear h).2.1
  ne_ca_ab := (ne_of_noncollinear h).2.2
  affineIndependent := affineIndependent_iff_not_collinear_set.2 h

/-- The drum of a paper gluing. -/
def drumOf (σ : Fin 3 → Fin 7 → Fin 7) (h : ∀ j i, σ j (σ j i) = i) : Drum :=
  ⟨fun x => σ (finOf x), fun x i => h _ i⟩

/-- Theorem 1: the formal statement (drums, `Unfolding`, `BoundarySides`, `frontier`,
`openSector`) is equivalent to the transcription (raw involutions, matrices, explicit mirror
formula, `closure D \ D`, `PaperSector`). -/
theorem theorem_one_correspondence :
    (∀ D D' : Drum, Connected D → Connected D' → Transplantable D D' → ¬ Iso D D' →
      ∀ (T : Triangle) (U : Unfolding D T), U.BoundarySides →
      ∀ U' : Unfolding D' T, U'.BoundarySides →
      (¬ Convex ℝ U.domain ∧ ∃ p ∈ frontier U.domain, ∃ r > 0, ∃ φ₀ α : ℝ,
          12 * Real.pi / 11 ≤ α ∧ openSector p r φ₀ α ⊆ U.domain) ∧
        (¬ Convex ℝ U'.domain ∧ ∃ p ∈ frontier U'.domain, ∃ r > 0, ∃ φ₀ α : ℝ,
          12 * Real.pi / 11 ≤ α ∧ openSector p r φ₀ α ⊆ U'.domain)) ↔
    (∀ σ τ : Fin 3 → Fin 7 → Fin 7, (∀ j i, σ j (σ j i) = i) → (∀ j i, τ j (τ j i) = i) →
      PaperConnected σ → PaperConnected τ → PaperTransplantable σ τ → ¬ PaperRelabelling σ τ →
      ∀ Vab Vbc Vca : ℂ, ¬ Collinear ℝ ({Vab, Vbc, Vca} : Set ℂ) →
      ∀ G G' : Fin 7 → ℂ → ℂ, PaperPlaced σ Vab Vbc Vca G → PaperPlaced τ Vab Vbc Vca G' →
      PaperNonconvexCorner (PaperDomain Vab Vbc Vca G) ∧
        PaperNonconvexCorner (PaperDomain Vab Vbc Vca G')) := by
  constructor
  · intro hF σ τ hσ hτ hcσ hcτ htr hnr Vab Vbc Vca hnc G G' hG hG'
    have e : ∀ x, (drumOf σ hσ).σ x = σ (finOf x) := fun _ => rfl
    have e' : ∀ x, (drumOf τ hτ).σ x = τ (finOf x) := fun _ => rfl
    obtain ⟨U, rfl, hU⟩ := unfolding_of_placed (T := triOf hnc) e hG
    obtain ⟨U', rfl, hU'⟩ := unfolding_of_placed (T := triOf hnc) e' hG'
    have := hF _ _ ((connected_iff e).2 hcσ) ((connected_iff e').2 hcτ)
      ((transplantable_iff e e').2 htr) (fun hi => hnr ((iso_iff e e').1 hi)) _ U hU U' hU'
    exact ⟨(concl_iff U.isOpen_domain).1 this.1, (concl_iff U'.isOpen_domain).1 this.2⟩
  · intro hP D D' hD hD' hT hne T U hU U' hU'
    obtain ⟨σ, e⟩ : ∃ σ : Fin 3 → Fin 7 → Fin 7, ∀ x, D.σ x = σ (finOf x) :=
      ⟨fun j => D.σ (colOf j), fun x => by simp only [colOf_finOf]⟩
    obtain ⟨τ, e'⟩ : ∃ τ : Fin 3 → Fin 7 → Fin 7, ∀ x, D'.σ x = τ (finOf x) :=
      ⟨fun j => D'.σ (colOf j), fun x => by simp only [colOf_finOf]⟩
    have hσ : ∀ j i, σ j (σ j i) = i := fun j i => by
      have h := e (colOf j); rw [finOf_colOf] at h; rw [← h]; exact D.invol _ i
    have hτ : ∀ j i, τ j (τ j i) = i := fun j i => by
      have h := e' (colOf j); rw [finOf_colOf] at h; rw [← h]; exact D'.invol _ i
    have := hP σ τ hσ hτ ((connected_iff e).1 hD) ((connected_iff e').1 hD')
      ((transplantable_iff e e').1 hT) (fun hr => hne ((iso_iff e e').2 hr))
      T.vab T.vbc T.vca T.noncollinear U.g U'.g
      (placed_of_unfolding e U hU) (placed_of_unfolding e' U' hU')
    exact ⟨(concl_iff U.isOpen_domain).2 this.1, (concl_iff U'.isOpen_domain).2 this.2⟩

/-- The correspondence: the Lean development proves exactly the paper statements.  The proof
rewrites boundary points and sectors between the two descriptions, builds the fan data
`FanRealization` from the raw data of the paper (and conversely takes it apart), and turns the
list membership `certifiedTriples` into the explicit disjunction. It is not a reflexivity
proof. -/
theorem intended_correspondence : formal_claim ↔ paper_claim := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, theorem_one_correspondence.1 h4⟩
    · intro D ho hc p hp k θ φ₀ ε hε hs
      have hp' : p ∈ frontier D := by rwa [ho.frontier_eq]
      exact h1 D ho hc p hp' k θ φ₀ ε hε (by rwa [sector_eq])
    · intro D ho θab θbc θca hab hbc hca hsum Kab Kbc Kca hKab hKbc hKca c1 c2 c3
      simp only [← ho.frontier_eq, ← sector_eq] at c1 c2 c3
      have := h2 D ho ⟨θab, θbc, θca, hab, hbc, hca, hsum, Kab, Kbc, Kca, c1, c2, c3⟩
        hKab hKbc hKca
      simpa only [ho.frontier_eq, sector_eq, recipSum] using this
    · intro D ho θab θbc θca hab hbc hca hsum Kab Kbc Kca hc c1 c2 c3
      simp only [← ho.frontier_eq, ← sector_eq] at c1 c2 c3
      have hc' : (Kab, Kbc, Kca) ∈ certifiedTriples := by
        simp only [certifiedTriples, List.mem_cons, List.mem_nil_iff, or_false]; exact hc
      have := h3 D ho ⟨⟨θab, θbc, θca, hab, hbc, hca, hsum, Kab, Kbc, Kca, c1, c2, c3⟩, hc'⟩
      simpa only [ho.frontier_eq, sector_eq] using this
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, theorem_one_correspondence.2 h4⟩
    · intro D ho hc p hp k θ φ₀ r hr hs
      have hp' : p ∈ closure D \ D := by rwa [← ho.frontier_eq]
      exact h1 D ho hc p hp' k θ φ₀ r hr (by rwa [← sector_eq])
    · intro D ho F hKab hKbc hKca
      have := h2 D ho F.θab F.θbc F.θca F.pos_ab F.pos_bc F.pos_ca F.angle_sum F.Kab F.Kbc F.Kca
        hKab hKbc hKca (by simpa only [ho.frontier_eq, sector_eq] using F.corner_ab)
        (by simpa only [ho.frontier_eq, sector_eq] using F.corner_bc)
        (by simpa only [ho.frontier_eq, sector_eq] using F.corner_ca)
      simpa only [← ho.frontier_eq, ← sector_eq, recipSum] using this
    · intro D ho ⟨F, hc⟩
      have hc' : (F.Kab, F.Kbc, F.Kca) = (3, 3, 4) ∨ (F.Kab, F.Kbc, F.Kca) = (3, 4, 3) ∨
          (F.Kab, F.Kbc, F.Kca) = (4, 3, 3) ∨ (F.Kab, F.Kbc, F.Kca) = (3, 4, 4) ∨
          (F.Kab, F.Kbc, F.Kca) = (4, 3, 4) ∨ (F.Kab, F.Kbc, F.Kca) = (4, 4, 3) ∨
          (F.Kab, F.Kbc, F.Kca) = (4, 4, 4) := by
        simpa only [certifiedTriples, List.mem_cons, List.mem_nil_iff, or_false] using hc
      have := h3 D ho F.θab F.θbc F.θca F.pos_ab F.pos_bc F.pos_ca F.angle_sum F.Kab F.Kbc F.Kca
        hc' (by simpa only [ho.frontier_eq, sector_eq] using F.corner_ab)
        (by simpa only [ho.frontier_eq, sector_eq] using F.corner_bc)
        (by simpa only [ho.frontier_eq, sector_eq] using F.corner_ca)
      simpa only [← ho.frontier_eq, ← sector_eq] using this

/-- Public theorem, obtained through the correspondence. -/
theorem paper_claim_holds : paper_claim :=
  intended_correspondence.mp formal_claim_holds

end Frohman.Semantics
