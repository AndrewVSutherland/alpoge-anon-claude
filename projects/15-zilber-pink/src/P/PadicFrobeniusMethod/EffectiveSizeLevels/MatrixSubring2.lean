import P.PadicFrobeniusMethod.WeightSupportedMatrices.ScalarColumnImage2
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.ChevalleyGroups.Decompositions
open Matrix PureShimura.L
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {R : Type} [CommRing R] {Λ : LtImpl l} {A : Subring R} {Ψ toAffinePoint_50 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : FlipCondition n R}
theorem matrixSubring_25 (σ : Std H) : PureShimuraBounds.Y.matrixInProof_7 ((PureShimuraBounds.Y.subringInProof_5 n).depGt ((PureShimuraBounds.Y.subringInProof_5 l).depGt (PureShimuraBounds.Y.subringInProof_5 H))) (PureShimuraBounds.Y.mvPolynomialInProof_3 1) PureShimuraBounds.Y.subringInProof_5 fun (c₀ : ℕ) => ∀ c : ℕ, c₀ ≤ c → ∀ (R : Type) [CommRing R], IsUnit (c.factorial : R) → StdIsUnitSepKaData H R :=
  PureShimuraBounds.EffectiveWitnesses.natDegreeNeEval_2 1 (existsIsUnitFactorial_3 σ) fun _ => PureShimuraBounds.EffectiveWitnesses.subringSubalgebra_3 (existsIsUnitFactorial_3 σ) (PureShimuraBounds.subalgebraInProof_2.existsSubgroupIsUnit_2 σ)
variable {u : Fin l → Rˣ}
end PureShimura.ChevalleyGroups.Decompositions
