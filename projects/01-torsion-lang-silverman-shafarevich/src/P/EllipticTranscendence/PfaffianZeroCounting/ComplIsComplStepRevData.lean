import Mathlib
import P.EllipticTranscendence.PfaffianZeroCounting.IsClosedIsOpenCondition
import P.EllipticTranscendence.PfaffianZeroCounting.ExistsBoundOfContinuousOnMap
import P.EllipticTranscendence.PfaffianZeroCounting.NatDegreeNeEval

set_option autoImplicit false

namespace SiegelOptimalBounds.BallEvalCondition_2

open ModularRelationBounds.K ModularRelationBounds.K.FderivProdMkDivImTheory ModularRelationBounds.K.OfIsUnitDetFinrankEqOneIffTheory ModularRelationBounds.K.CompContDiffOnImCLMTheory Set Module MeasureTheory Filter Topology Function
open scoped ENNReal

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ padicAlgCl_21 μ ι : Type} [Fintype κ] [Fintype padicAlgCl_21] [Fintype μ]
  {U : Set X} {N : ℕ} {x : X}

theorem fderivIdentity_13 {Φ : X → κ → ℝ} (h : DifferentiableAt ℝ Φ x) (ζ : X) (i : κ) :
    fderiv ℝ Φ x ζ i = fderiv ℝ (fun y => Φ y i) x ζ := by rw [fderiv_apply h]; rfl

theorem toLinearMapPiApplyEqSumUniv {X : Type} {C : HasDerivAtCondition X} {d : ℕ} {F : X → κ → ℝ} (h : ∀ i, addSubmonoidInProof C d fun x => F x i) : AddSubmonoidNormedAddCommGroup C d F := fun l => by
  classical
  exact .congr (fun x _ => (l.toLinearMap.pi_apply_eq_sum_univ (F x)).trans (Finset.sum_congr rfl fun i _ => mul_comm _ _))
    (coeffIdentity_14 Finset.univ fun i => addSubmonoidGtMul (h i) _)

theorem contDiffOnGtElim {H : X → padicAlgCl_21 → ℝ} {l : X → μ → ℝ} (h : ContDiffOn ℝ 1 H U) (h' : ContDiffOn ℝ 1 l U) :
    ContDiffOn ℝ 1 (fun x => Sum.elim (H x) (l x)) U :=
  contDiffOn_pi.2 (by rintro (i | i); exacts [contDiffOn_pi.1 h i, contDiffOn_pi.1 h' i])

theorem fderivEqElim_2 {H : X → padicAlgCl_21 → ℝ} {l : X → μ → ℝ} (h : DifferentiableAt ℝ H x) (h' : DifferentiableAt ℝ l x) (ζ : X) :
    fderiv ℝ (fun x => Sum.elim (H x) (l x)) x ζ = Sum.elim (fderiv ℝ H x ζ) (fderiv ℝ l x ζ) := funext fun i => by
  rw [fderivIdentity_13 (differentiableAt_pi.2 (by rintro (i | i); exacts [differentiableAt_pi.1 h i, differentiableAt_pi.1 h' i]))]
  rcases i with i | i
  exacts [(fderivIdentity_13 h ζ i).symm, (fderivIdentity_13 h' ζ i).symm]

structure ComplIsComplStepRevData (C : HasDerivAtCondition X) (M : ℕ) (ξ : X → X →L[ℝ] X) (l : X → μ → ℝ) (B : Set (μ → ℝ)) (ψ : ι → X → ℝ) (K : ℕ) : Prop where
  cd : ContDiffOn ℝ 1 l C.U
  singleMembership : ∃ m : X → (μ → ℝ) →L[ℝ] μ → ℝ, (∀ x ∈ C.U, Injective (m x)) ∧ ∀ e, AddSubmonoidNormedAddCommGroup C M fun x => m x (fderiv ℝ l x (ξ x e))
  mNePolynomial : ∀ j, addSubmonoidInProof C M (ψ j)
  valuationLePow : ∀ x ∈ C.U, l x ∈ B → (∀ j, |ψ j x| ≤ K) ∧
    ∀ a ζ, ∃ j, |fderiv ℝ (fun y => l y a) x ζ| ≤ K * |fderiv ℝ (ψ j) x ζ|

end SiegelOptimalBounds.BallEvalCondition_2
