/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Frohman
import Frohman.Paper

/-!
# Semantics lock (Truth Gate)

`formal_claim` is what the Lean development proves (`Frohman.lean` and `Frohman/Paper.lean`).
`paper_claim` is an independent, literal transcription of the reworded statements of the
paper (Lemma 1, Corollary 1 (i) and (ii), conditional Proposition 1).  It uses its own
definitions (`PaperSector`, a polar description of sectors; `closure D \ D` for the boundary of
an open set; raw angle and fan-length data instead of `FanRealization`; an explicit
disjunction of the seven fan triples instead of `certifiedTriples`) and does not mention
`formal_claim` or any declaration of `Frohman.lean` or `Frohman/Paper.lean`.

Paper file: `frohman_isospectral_drums.tex`, sha256 `9e849623991d2ddcc47e4efd35c79e0e7fd958c0fc7b10f245660629fb6cc4cd`
(also recorded in `truth-gate.lock.json` and checked by `scripts/verify-lock.sh`).
Sections: Part A (Definitions 1-2, Lemma 1, Corollary 1, Proposition 1).
Verbatim quotes of the LaTeX source:
  > Let \(D\subset\mathbb{C}\) be open and convex, let \(p\in\partial D\), let \(k\) be a natural number, \(\theta,\varphi_0\in\mathbb{R}\) and \(\varepsilon>0\). If \(S(p,\varphi_0,k\theta,\varepsilon)\subseteq D\), then \(k\theta\le\pi\).
  > Let \(D\subset\mathbb{C}\) be open. Let \(\theta_{ab},\theta_{bc},\theta_{ca}>0\) with \(\theta_{ab}+\theta_{bc}+\theta_{ca}=\pi\), let \(K_{ab},K_{bc},K_{ca}\ge1\) be integers, and suppose \(D\) has a \(K_{xy}\)-fan corner of angle \(\theta_{xy}\) for each of \(xy=ab,bc,ca\). Put \(\Sigma=\frac1{K_{ab}}+\frac1{K_{bc}}+\frac1{K_{ca}}\).
  > \item[(i)] If \(D\) is convex, then \(\theta_{xy}\le\pi/K_{xy}\) for each pair, \(\pi\le\pi\Sigma\), and \(\Sigma\ge1\).
  > \item[(ii)] (No convexity assumed.) If \(\Sigma<1\), then there are \(p\in\partial D\), \(\varphi_0\in\mathbb{R}\), \(\varepsilon>0\) and \(\alpha\in\mathbb{R}\) with \(S(p,\varphi_0,\alpha,\varepsilon)\subseteq D\), \(\alpha\ge\pi/\Sigma\) and \(\alpha>\pi\).
  > In the setting of Corollary~\ref{cor:sum} (open \(D\), angles \(\theta_{xy}>0\) summing to \(\pi\), and a \(K_{xy}\)-fan corner of angle \(\theta_{xy}\) for each pair), suppose \((K_{ab},K_{bc},K_{ca})\) is one of \((3,3,4),(3,4,3),(4,3,3),(3,4,4),(4,3,4),(4,4,3),(4,4,4)\). Then \(D\) is not convex, and there are \(p\in\partial D\), \(\varphi_0\), \(\varepsilon>0\) and \(\alpha\ge12\pi/11\) with \(S(p,\varphi_0,\alpha,\varepsilon)\subseteq D\).
  > Let \(D\subset\mathbb{C}\) be open, \(\theta>0\) and \(K\ge1\) an integer. \(D\) has a \emph{\(K\)-fan corner of angle \(\theta\)} if there are a boundary point \(p\in\partial D\), a direction \(\varphi_0\in\mathbb{R}\) and \(\varepsilon>0\) such that

Proposition 1 is a conditional implication (fan data with a certified triple implies
non-convexity and a corner of opening at least 12π/11), as in `Frohman.frohman_theorem`.
Theorem 1 of the paper (non-congruent pairs; enumeration and tile gluing) is NOT part of this
lock: it is not formalised and the paper labels it "not kernel-proved".

STATUS: the transcription was APPROVED by the author, Frohman, Benjamin Stanley
(ORCID 0009-0006-7068-3718), on 2026-12-07 (messages t473u 'go ahead!', t475u 'merge it green').
-/

namespace Frohman.Semantics

-- BEGIN PAPER TRANSCRIPTION
/-- Definition 1 (open sector), polar form: `0 < |z - p| < ε` and `z - p = |z - p| e^{iφ}`
with `φ₀ < φ < φ₀ + α`. -/
def PaperSector (p : ℂ) (φ₀ α ε : ℝ) : Set ℂ :=
  {z | 0 < ‖z - p‖ ∧ ‖z - p‖ < ε ∧
    ∃ φ : ℝ, φ₀ < φ ∧ φ < φ₀ + α ∧
      z - p = ((‖z - p‖ : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)}

/-- Paper statements: Lemma 1, Corollary 1 (i) and (ii), Proposition 1 (conditional).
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
          PaperSector p φ₀ α ε ⊆ D)
-- END PAPER TRANSCRIPTION

open Frohman

/-- What the Lean development proves, stated with its own definitions (`openSector`,
`frontier`, `recipSum`, `FanRealization`, `certifiedTriples`). -/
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
        ∃ p ∈ frontier D, ∃ r > 0, ∃ φ₀ α : ℝ, 12 * Real.pi / 11 ≤ α ∧ openSector p r φ₀ α ⊆ D)

/-- The Lean development inhabits `formal_claim`. -/
theorem formal_claim_holds : formal_claim :=
  ⟨fun _ ho hc _ hp _ _ _ _ hr hs => corner_lemma ho hc hp hr hs,
   fun _ ho F hab hbc hca =>
     ⟨fun hc => corollary_one_convex ho hc F hab hbc hca,
      fun hlt => corollary_one_corner F hab hbc hca hlt⟩,
   fun D ho hF => frohman_theorem D ho hF⟩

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

/-- The correspondence: the Lean development proves exactly the paper statements.  The proof
rewrites boundary points and sectors between the two descriptions, builds the fan data
`FanRealization` from the raw data of the paper (and conversely takes it apart), and turns the
list membership `certifiedTriples` into the explicit disjunction. It is not a reflexivity
proof. -/
theorem intended_correspondence : formal_claim ↔ paper_claim := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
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
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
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
