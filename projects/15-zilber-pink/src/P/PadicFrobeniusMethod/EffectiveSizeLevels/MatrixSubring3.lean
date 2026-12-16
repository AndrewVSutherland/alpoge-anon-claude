import P.PadicFrobeniusMethod.WeightSupportedMatrices.MonotoneMapIsLocalHom
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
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
open Decompositions (ProjectiveVarietiesCondition diagonalFMembershipDiagonal StdIsUnitSepKaData subringPadicAlgCl)
variable {i j : Fin n} {m : ℤ} {ν μ ρ : Fin l → ℤ} {Λ Λ' : LtImpl l} {Ψ : Set (Fin l → ℤ)} {g g' u : FlipCondition n R}
section
variable {R' : Type} [CommRing R'] (φ : R →+* R') (h2 : IsUnit (2 : R))
include h2
variable (s : Function.Surjective φ)
include s
end
section
variable (γ : TwoFamGenSymData H R) (z : ∀ v ∈ Λ', v ∈ Λ ∧ v ⬝ᵥ μ = 0)
include γ z
end
variable (γ : StdIsUnitSepData H R) (δ : StdIsUnitSepKaData H R)
include γ δ
omit γ δ
theorem Std.matrixSubring_3 (σ : Std H) : PureShimuraBounds.Y.matrixInProof_7 ((PureShimuraBounds.Y.subringInProof_5 n).depGt ((PureShimuraBounds.Y.subringInProof_5 l).depGt (PureShimuraBounds.Y.subringInProof_5 H))) (PureShimuraBounds.Y.mvPolynomialInProof_3 1) PureShimuraBounds.Y.subringInProof_5 fun c => 0 < c ∧ ∀ c', c ≤ c' → ∀ (R : Type) [CommRing R], IsUnit (c'.factorial : R) → StdIsUnitSepData H R ∧ StdIsUnitSepKaData H R :=
  PureShimuraBounds.EffectiveWitnesses.natDegreeNeEval_2 1 σ.existsIsUnitFactorial fun _ => PureShimuraBounds.EffectiveWitnesses.subringSubalgebra_3 σ.existsIsUnitFactorial (PureShimuraBounds.subalgebraInProof_2.existsSubgroupIsUnit σ)
end PureShimura.ChevalleyGroups
