import P.PadicFrobeniusMethod.TorusFrobeniusComparison.AutSmulMulSmulComm
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.TorusFrobeniusComparison.TwoIsRegular
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.GMemOfEqOfMemTheory
open Matrix PadicFrobenius PadicFrobenius.FrobeniusMatrices
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open Lie (IsUnitCondition)
open ChevalleyGroups (G submoduleInProof_7 StdIsUnitSepData)
open Ideal (span)
open Ideal.Quotient (mk)
variable {n l p c k : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {Λ : ChevalleyGroups.LtImpl l} {A B : Type} [CommRing A] [CommRing B] {g g' g'' : FlipCondition n A}
variable {φ : A →+* A} {u : FlipCondition n A}
theorem matrixGtPolynomial_2 (h : ChevalleyGroups.MvPolynomialTopCondition_3) (h' : ChevalleyGroups.MvPolynomialTopCondition_36) (σ : ChevalleyGroups.Std H) : PureShimuraBounds.Y.matrixInProof_7 ((PureShimuraBounds.Y.subringInProof_5 n).depGt ((PureShimuraBounds.Y.subringInProof_5 l).depGt (PureShimuraBounds.Y.subringInProof_5 H))) (PureShimuraBounds.Y.mvPolynomialInProof_3 3) PureShimuraBounds.Y.subringInProof_5 fun c => 0 < c ∧ polynomialInProof_3 H c ∧ KInProof H c := by
  obtain ⟨c, c0, κ⟩ := matrixGtPolynomial h σ
  obtain ⟨c', -, a⟩ := h' n l H σ
  refine ⟨c + c', by omega, κ.mono (by omega), fun Λ p F _ _ hp z u g hg => ?_⟩
  have := isAdicCompleteIsLocalRing F; have := isAlgClosedIsLocalRing_3 F
  obtain ⟨h, b, e⟩ := a Λ F (canonicalHeights_5 hp z) p 1 hp.two_le (subalgebraSubring (isUnitFactorial (by omega) u)) (fun x => (sub_self (x ^ p)).symm ▸ zero_mem _)
    (isUnitOneDiagonal (Λ := ⊤)).1 (fun i j o => by rw [not_not.1 fun d => o (one_apply_ne d)]) g hg
  exact ⟨h, b, (mul_one _).symm.trans (e.trans (one_mul _))⟩
end PureShimura.PadicEtaleCharts.GMemOfEqOfMemTheory
