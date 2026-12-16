import P.MilnorWoodMethod.HolomorphicFormNorms.Forms
import P.MilnorWoodMethod.BranchedCoverFunctions.ProdEqMvPolynomial

noncomputable section

open Set Filter Topology Metric Polynomial

namespace Arithmetic.MilnorWood.FormsL2Norm.EventuallyImpDistribLeftMetricTheory
open BranchedCoverAnalysis
open Hyperbolic (Space detIdentity)

variable {B : Type} {k d : ℕ}

def algebraMapIdentity (ξ : Space 2) : Space 1 := fun _ => ξ 0

def mvPolynomialEval_15 (U : SpaceMvPolynomialIsCoveringMapOnData B 1) (u : B → ComputableIrreducibleCondition k d) (Δ : MvPolynomial (Fin 2) ℂ) : SpaceMvPolynomialIsCoveringMapOnData (B × ℂ × ℂ) 2 :=
  ⟨{z | z.1 ∈ U.Ω ∧ MvPolynomial.eval ![U.p z.1 0, z.2.1] Δ ≠ 0 ∧ ((u z.1).F z.2.1).IsRoot z.2.2},
    fun z => ![U.p z.1 0, z.2.1], Δ⟩

def SpaceMvPolynomialCondition_4 (U : SpaceMvPolynomialIsCoveringMapOnData B 1) (u : B → ComputableIrreducibleCondition k d) (Δ : MvPolynomial (Fin 2) ℂ) : Prop :=
  ∀ ξ : Space 2, MvPolynomial.eval ξ Δ ≠ 0 →
    MvPolynomial.eval (algebraMapIdentity ξ) U.Δ ≠ 0 ∧ ∀ x ∈ U.detLogIff (algebraMapIdentity ξ), ((u x).F (ξ 1)).Separable

theorem vIdentity_13 (v : Space 1) (t : ℂ) : algebraMapIdentity ![v 0, t] = v :=
  funext fun i => by rw [Subsingleton.elim i 0]; rfl

theorem analyticAtInProof_24 (ξ : Space 2) : AnalyticAt ℂ algebraMapIdentity ξ :=
  AnalyticAt.pi fun _ => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).analyticAt ξ

theorem continuousInProof_23 : Continuous algebraMapIdentity := continuous_pi fun _ => continuous_apply 0

theorem mvPolynomialIdentity_112 (ξ : Space 2) (Q : MvPolynomial (Fin 1) ℂ) :
    MvPolynomial.eval ξ (MvPolynomial.rename (fun _ => 0) Q) = MvPolynomial.eval (algebraMapIdentity ξ) Q :=
  MvPolynomial.eval_rename _ _ _

theorem detIdentityBound_3 (ξ : Space 2) : detIdentity (algebraMapIdentity ξ) ≤ detIdentity ξ := by
  rw [Hyperbolic.detIdentity, Fin.sum_univ_one]
  exact normLeDetIdentity_6 ξ 0

end Arithmetic.MilnorWood.FormsL2Norm.EventuallyImpDistribLeftMetricTheory
