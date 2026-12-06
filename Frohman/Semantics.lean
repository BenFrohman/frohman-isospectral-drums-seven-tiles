/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Frohman.Geometry

/-!
# Semantics lock (Truth Gate)

`formal_claim` is what the Lean development in `Frohman/Geometry.lean` proves.
`paper_claim` is an independent, literal transcription of the reworded statements of
the paper (Lemma 1, Corollary 1, Proposition 1).  It is written from the quotes below, uses its
own definitions (`PaperSector`, `PaperFanCorner`, a polar description of sectors and
`closure D \ D` for the boundary of an open set), and does not mention `formal_claim`
or any declaration of `Frohman/Geometry.lean`.

Paper file: `frohman_isospectral_drums.tex`, sha256 `ae258538dbfd1be3bceb2653921043912b680c084738e6bfec6e592e8b9c6168`
Sections: Part A (Lemma 1, Corollary 1, Proposition 1, Definitions 1-2).
Verbatim quotes of the LaTeX source:
  > Let \(D\subset\mathbb{C}\) be open and convex, let \(p\in\partial D\), let \(k\) be a natural number, \(\theta,\varphi_0\in\mathbb{R}\) and \(\varepsilon>0\). If \(S(p,\varphi_0,k\theta,\varepsilon)\subseteq D\), then \(k\theta\le\pi\).
  > Let \(D\subset\mathbb{C}\) be open. Let \(\theta_{ab},\theta_{bc},\theta_{ca}>0\) with \(\theta_{ab}+\theta_{bc}+\theta_{ca}=\pi\), let \(K_{ab},K_{bc},K_{ca}\ge1\) be integers, and suppose \(D\) has a \(K_{xy}\)-fan corner of angle \(\theta_{xy}\) for each of \(xy=ab,bc,ca\). Put \(\Sigma=\frac1{K_{ab}}+\frac1{K_{bc}}+\frac1{K_{ca}}\).
  > \item[(i)] If \(D\) is convex, then \(\theta_{xy}\le\pi/K_{xy}\) for each pair, \(\pi\le\pi\Sigma\), and \(\Sigma\ge1\).
  > \item[(ii)] (No convexity assumed.) If \(\Sigma<1\), then there are \(p\in\partial D\), \(\varphi_0\in\mathbb{R}\), \(\varepsilon>0\) and \(\alpha\in\mathbb{R}\) with \(D\cap B(p,\varepsilon)=S(p,\varphi_0,\alpha,\varepsilon)\), \(\alpha\ge\pi/\Sigma\) and \(\alpha>\pi\).
  > In the setting of Corollary~\ref{cor:sum}, suppose \((K_{ab},K_{bc},K_{ca})\) is one of \((3,3,4),(3,4,3),(4,3,3),(3,4,4),(4,3,4),(4,4,3),(4,4,4)\). Then \(\Sigma\in\{11/12,\,5/6,\,3/4\}\), there are \(p\in\partial D\), \(\varphi_0\), \(\varepsilon>0\) and \(\alpha\ge12\pi/11\) with \(\alpha>\pi\) and \(D\cap B(p,\varepsilon)=S(p,\varphi_0,\alpha,\varepsilon)\), and \(D\) is not convex.
  > Let \(D\subset\mathbb{C}\) be open, \(\theta>0\) and \(K\ge1\) an integer. \(D\) has a \emph{\(K\)-fan corner of angle \(\theta\)} if there are a boundary point \(p\in\partial D\), a direction \(\varphi_0\in\mathbb{R}\) and \(\varepsilon>0\) such that

Theorem 1 of the paper (non-congruent pairs; enumeration and tile gluing) is NOT part of
this lock: it is not formalised, and the paper labels it "not kernel-proved".

STATUS: the transcription is PENDING AUTHOR REVIEW.  The author approved creating this lock
(message t470u, "Ok!") but has not yet signed off on the transcription itself.
-/

open Metric

namespace Frohman.Semantics

-- BEGIN PAPER TRANSCRIPTION
/-- Definition 1 (open sector), polar form: `0 < |z - p| < ε` and `z - p = |z - p| e^{iφ}`
with `φ₀ < φ < φ₀ + α`. -/
def PaperSector (p : ℂ) (φ₀ α ε : ℝ) : Set ℂ :=
  {z | 0 < ‖z - p‖ ∧ ‖z - p‖ < ε ∧
    ∃ φ : ℝ, φ₀ < φ ∧ φ < φ₀ + α ∧
      z - p = ((‖z - p‖ : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)}

/-- Definition 2 (fan corner): a boundary point `p ∈ ∂D = closure D \ D` of the open set `D`
near which `D` is exactly the open sector of opening `K θ`. -/
def PaperFanCorner (D : Set ℂ) (θ : ℝ) (K : ℕ) : Prop :=
  ∃ p ∈ closure D \ D, ∃ φ₀ ε : ℝ, 0 < ε ∧
    D ∩ ball p ε = PaperSector p φ₀ ((K : ℝ) * θ) ε

/-- Paper statements: Lemma 1, Corollary 1 (i) and (ii), Proposition 1. -/
def paper_claim : Prop :=
  (∀ D : Set ℂ, IsOpen D → Convex ℝ D → ∀ p ∈ closure D \ D, ∀ (k : ℕ) (θ φ₀ ε : ℝ),
      0 < ε → PaperSector p φ₀ ((k : ℝ) * θ) ε ⊆ D → (k : ℝ) * θ ≤ Real.pi) ∧
  (∀ D : Set ℂ, IsOpen D → ∀ θab θbc θca : ℝ, 0 < θab → 0 < θbc → 0 < θca →
      θab + θbc + θca = Real.pi → ∀ Kab Kbc Kca : ℕ, 0 < Kab → 0 < Kbc → 0 < Kca →
      PaperFanCorner D θab Kab → PaperFanCorner D θbc Kbc → PaperFanCorner D θca Kca →
      (Convex ℝ D →
        θab ≤ Real.pi / Kab ∧ θbc ≤ Real.pi / Kbc ∧ θca ≤ Real.pi / Kca ∧
        Real.pi ≤ Real.pi * (1 / (Kab : ℝ) + 1 / (Kbc : ℝ) + 1 / (Kca : ℝ)) ∧
        1 ≤ 1 / (Kab : ℝ) + 1 / (Kbc : ℝ) + 1 / (Kca : ℝ)) ∧
      (1 / (Kab : ℝ) + 1 / (Kbc : ℝ) + 1 / (Kca : ℝ) < 1 →
        ∃ p ∈ closure D \ D, ∃ α φ₀ ε : ℝ, 0 < ε ∧
          Real.pi / (1 / (Kab : ℝ) + 1 / (Kbc : ℝ) + 1 / (Kca : ℝ)) ≤ α ∧ Real.pi < α ∧
          D ∩ ball p ε = PaperSector p φ₀ α ε)) ∧
  (∀ D : Set ℂ, IsOpen D → ∀ θab θbc θca : ℝ, 0 < θab → 0 < θbc → 0 < θca →
      θab + θbc + θca = Real.pi → ∀ Kab Kbc Kca : ℕ, 0 < Kab → 0 < Kbc → 0 < Kca →
      (Kab, Kbc, Kca) ∈ ({(3, 3, 4), (3, 4, 3), (4, 3, 3), (3, 4, 4), (4, 3, 4), (4, 4, 3),
          (4, 4, 4)} : Finset (ℕ × ℕ × ℕ)) →
      PaperFanCorner D θab Kab → PaperFanCorner D θbc Kbc → PaperFanCorner D θca Kca →
      (∃ p ∈ closure D \ D, ∃ α φ₀ ε : ℝ, 0 < ε ∧ 12 * Real.pi / 11 ≤ α ∧ Real.pi < α ∧
          D ∩ ball p ε = PaperSector p φ₀ α ε) ∧ ¬ Convex ℝ D)
-- END PAPER TRANSCRIPTION

open Frohman

/-- What the Lean development proves, stated with its own definitions
(`sector`, `HasFanCorner`, `frontier`, `recipSum`, `certifiedTriples`). -/
def formal_claim : Prop :=
  (∀ D : Set ℂ, IsOpen D → Convex ℝ D → ∀ p ∈ frontier D, ∀ (k : ℕ) (θ φ₀ ε : ℝ),
      0 < ε → sector p φ₀ ((k : ℝ) * θ) ε ⊆ D → (k : ℝ) * θ ≤ Real.pi) ∧
  (∀ D : Set ℂ, IsOpen D → ∀ θab θbc θca : ℝ, 0 < θab → 0 < θbc → 0 < θca →
      θab + θbc + θca = Real.pi → ∀ Kab Kbc Kca : ℕ, 0 < Kab → 0 < Kbc → 0 < Kca →
      HasFanCorner D θab Kab → HasFanCorner D θbc Kbc → HasFanCorner D θca Kca →
      (Convex ℝ D →
        θab ≤ Real.pi / Kab ∧ θbc ≤ Real.pi / Kbc ∧ θca ≤ Real.pi / Kca ∧
        Real.pi ≤ Real.pi * recipSum Kab Kbc Kca ∧ 1 ≤ recipSum Kab Kbc Kca) ∧
      (recipSum Kab Kbc Kca < 1 →
        ∃ p ∈ frontier D, ∃ α φ₀ ε : ℝ, 0 < ε ∧
          Real.pi / recipSum Kab Kbc Kca ≤ α ∧ Real.pi < α ∧
          D ∩ ball p ε = sector p φ₀ α ε)) ∧
  (∀ D : Set ℂ, IsOpen D → ∀ θab θbc θca : ℝ, 0 < θab → 0 < θbc → 0 < θca →
      θab + θbc + θca = Real.pi → ∀ Kab Kbc Kca : ℕ, 0 < Kab → 0 < Kbc → 0 < Kca →
      (Kab, Kbc, Kca) ∈ certifiedTriples →
      HasFanCorner D θab Kab → HasFanCorner D θbc Kbc → HasFanCorner D θca Kca →
      (∃ p ∈ frontier D, ∃ α φ₀ ε : ℝ, 0 < ε ∧ 12 * Real.pi / 11 ≤ α ∧ Real.pi < α ∧
          D ∩ ball p ε = sector p φ₀ α ε) ∧ ¬ Convex ℝ D)

/-- The Lean development inhabits `formal_claim`. -/
theorem formal_claim_holds : formal_claim :=
  ⟨fun D ho hc p hp k θ φ₀ ε hε hs => corner_lemma D ho hc p hp k θ φ₀ ε hε hs,
   fun D ho θab θbc θca hab hbc hca hsum Kab Kbc Kca hKab hKbc hKca fab fbc fca =>
     corollary_sum D ho θab θbc θca hab hbc hca hsum Kab Kbc Kca hKab hKbc hKca fab fbc fca,
   fun D ho θab θbc θca hab hbc hca hsum Kab Kbc Kca hKab hKbc hKca hc fab fbc fca =>
     corner_ge_of_certified_fans D ho θab θbc θca hab hbc hca hsum Kab Kbc Kca hKab hKbc hKca
       hc fab fbc fca⟩

/-- Polar and parametric descriptions of an open sector agree. -/
theorem sector_eq (p : ℂ) (φ₀ α ε : ℝ) : sector p φ₀ α ε = PaperSector p φ₀ α ε := by
  ext z
  constructor
  · rintro ⟨r, φ, hr, hrε, h1, h2, rfl⟩
    have hn : ‖(p + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) - p‖ = r := by
      rw [add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hr.le]
    refine ⟨?_, ?_, φ, h1, h2, ?_⟩ <;> rw [hn]
    · exact hr
    · exact hrε
    · simp
  · rintro ⟨h0, hε, φ, h1, h2, h3⟩
    exact ⟨‖z - p‖, φ, h0, hε, h1, h2, by rw [← h3]; ring⟩

theorem fan_iff {D : Set ℂ} (ho : IsOpen D) (θ : ℝ) (K : ℕ) :
    HasFanCorner D θ K ↔ PaperFanCorner D θ K := by
  unfold HasFanCorner PaperFanCorner
  simp only [ho.frontier_eq, sector_eq]

/-- The correspondence: the Lean development proves exactly the paper statements.  The proof
rewrites boundary points, sectors, fan corners and reciprocal sums between the two descriptions;
it is not a reflexivity proof. -/
theorem intended_correspondence : formal_claim ↔ paper_claim := by
  unfold formal_claim paper_claim
  refine and_congr ?_ (and_congr ?_ ?_)
  · refine forall_congr' fun D => imp_congr_right fun ho => ?_
    simp only [ho.frontier_eq, sector_eq]
  · refine forall_congr' fun D => imp_congr_right fun ho => ?_
    simp only [fan_iff ho, ho.frontier_eq, sector_eq, recipSum]
  · refine forall_congr' fun D => imp_congr_right fun ho => ?_
    simp only [fan_iff ho, ho.frontier_eq, sector_eq, certifiedTriples]

/-- Public theorem, obtained through the correspondence. -/
theorem paper_claim_holds : paper_claim :=
  intended_correspondence.mp formal_claim_holds

end Frohman.Semantics

#print axioms Frohman.Semantics.intended_correspondence
#print axioms Frohman.Semantics.paper_claim_holds
