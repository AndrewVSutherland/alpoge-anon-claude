import P.PadicFrobeniusMethod.WeightSupportedMatrices.StdSubmonoid
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.FrobeniusLiftConnections.ExplicitInequalities
import P.PadicFrobeniusMethod.EffectiveSizeLevels.SubringIsAdicComplete
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.ChevalleyGroups
open Matrix PureShimura.L
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {R : Type} [CommRing R]
variable {i j : Fin n} {m : ℤ} {ν : Fin l → ℤ} {Λ : LtImpl l} {A : Subring R} {Ψ toAffinePoint_50 S : Set (Fin l → ℤ)} {g t : FlipCondition n R}
theorem Std.matrixSubring_28 (σ : Std H) : PureShimuraBounds.Y.matrixInProof_7 ((PureShimuraBounds.Y.subringInProof_5 n).depGt ((PureShimuraBounds.Y.subringInProof_5 l).depGt (PureShimuraBounds.Y.subringInProof_5 H))) (PureShimuraBounds.Y.mvPolynomialInProof_3 1) PureShimuraBounds.Y.subringInProof_5 fun c => 0 < c ∧ (∀ {i j m ν}, EvalDistinctExpSymCondition H i j m ν → m.natAbs ≤ c) ∧
    ∀ c', c ≤ c' → ∀ (R : Type) [CommRing R], IsUnit (c'.factorial : R) → StdIsUnitSepData H R :=
  PureShimuraBounds.EffectiveWitnesses.natDegreeNeEval_2 1 σ.mvPolynomialInProof_10 fun _ => PureShimuraBounds.EffectiveWitnesses.subringSubalgebra_3 σ.mvPolynomialInProof_10 (PureShimuraBounds.subalgebraInProof_2.existsSubgroupNatAbs σ)
theorem genSubmoduleSubalgebra : MvPolynomialTopCondition_23 :=
  PureShimuraBounds.EffectiveWitnesses.impCoprimeFactorialOfLt genSubmodule (PureShimuraBounds.subalgebraInProof_2.localResolutionDataNeZero PureShimuraBounds.EffectiveWitnesses.submoduleCompletion_6).rel
end PureShimura.ChevalleyGroups
