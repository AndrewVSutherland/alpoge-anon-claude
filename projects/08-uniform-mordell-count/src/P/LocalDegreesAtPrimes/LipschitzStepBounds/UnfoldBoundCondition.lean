import P.LocalDegreesAtPrimes.LipschitzStepBounds.PostCarrier
import P.Framework.GaussianModels.StepRankIntegrals.ClosedSubmoduleSystemAction
import P.LocalDegreesAtPrimes.LipschitzStepBounds.RelGrpOver

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValuationSubringMvPolynomial
open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry RadialMetricAction

theorem appIdentity_62 {T : ClosedSubmoduleSystem} {Γ : Type} [Group Γ] (a : T.Action Γ) (g : Γ) (φ : ℝ) {S : T.Sub Unit}
    (hS : S ∈ T.C Unit) : T.subInProof φ (a.app g S) = a.app g (T.subInProof φ S) := by
  unfold ClosedSubmoduleSystem.subInProof
  rw [a.sup g _ hS _ (T.scale_mem_C _ _ ClosedSubmoduleSystem.hSSIdentityMem), a.appIdentity_8]

theorem cardPosIdentity_3 (A : ArithmeticGaussianGeometry) (ℓ : Nat.Primes) (g : renamingGroup MixedAlphabetIndex) (φ : ℝ) (U U' : A.M.Sub Unit) :
    AddNeTopToRealLeAddTheory.relGrpOver_5 ℓ φ (cardPos_2 A g U) (cardPos_2 A g U') = AddNeTopToRealLeAddTheory.relGrpOver_5 ℓ φ U U' := by
  have hU : A.realize ℓ U ∈ (A.pl ℓ).T.C Unit := (A.isPure_and_localRank_eq_rank ℓ U).1.1
  have hU' : A.realize ℓ U' ∈ (A.pl ℓ).T.C Unit := (A.isPure_and_localRank_eq_rank ℓ U').1.1
  have hW : (A.pl ℓ).T.subInProof φ (A.realize ℓ U') ∈ (A.pl ℓ).T.C Unit := by
    unfold ClosedSubmoduleSystem.subInProof
    exact ((A.pl ℓ).T.C Unit).sup_mem hU' ((A.pl ℓ).T.scale_mem_C _ _ ClosedSubmoduleSystem.hSSIdentityMem)
  unfold AddNeTopToRealLeAddTheory.relGrpOver_5 cardPos_2
  rw [← A.localAct_realize ℓ g Unit U, ← A.localAct_realize ℓ g Unit U', appIdentity_62 (A.localAct ℓ) g φ hU',
    (A.localAct ℓ).rel g _ hU _ hW]

theorem unfoldBoundCondition : SubgroupEquivSubCondition := by
  intro A g m φ U U'
  unfold BoundCondition.logRel
  exact Finset.sum_congr rfl fun ℓ _ => by rw [cardPosIdentity_3]

end Arithmetic.E.ValuationSubringMvPolynomial
