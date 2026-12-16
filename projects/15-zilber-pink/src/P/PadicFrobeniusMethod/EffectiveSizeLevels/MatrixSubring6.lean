import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.SubringIsUnitCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.MatrixSubring3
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
open Decompositions (ProjectiveVarietiesCondition diagonalFMembershipDiagonal StdIsUnitSepKaData subringPadicAlgCl)
open IsLocalRing PowerSeries
variable {Λ : LtImpl l}
theorem matrixSubring_21 (reg : MvPolynomialTopCondition_24) (σ : Std H) : PureShimuraBounds.Y.matrixInProof_7 ((PureShimuraBounds.Y.subringInProof_5 n).depGt ((PureShimuraBounds.Y.subringInProof_5 l).depGt (PureShimuraBounds.Y.subringInProof_5 H))) (PureShimuraBounds.Y.mvPolynomialInProof_3 2) PureShimuraBounds.Y.subringInProof_5 fun c => 0 < c ∧ ∀ c', c ≤ c' → ∀ (k : Type) [Field k], IsUnit (c'.factorial : k) →
    StdIsUnitSepData H k ∧ StdIsUnitSepKaData H k ∧ ∀ Λ, SubringIsUnitCondition_3 H k Λ :=
  by
  obtain ⟨c, a, b⟩ := σ.matrixSubring_3
  obtain ⟨d, _, e⟩ := reg n l H σ
  exact ⟨c + d, by omega, fun c' f k _ u => ⟨(b c' (by omega) k u).1, (b c' (by omega) k u).2, fun Λ =>
    e Λ k⟦X⟧ _ (Decompositions.subringInProof_78 (Decompositions.isUnitFactorial (by omega) (map_natCast (C : k →+* k⟦X⟧) c'.factorial ▸ u.map (C : k →+* k⟦X⟧))))⟩⟩
variable {k : Type} [Field k] (γ : StdIsUnitSepData H k) (δ : StdIsUnitSepKaData H k)
include γ δ
variable [IsAlgClosed k] (coeffIffRange : SubringIsUnitCondition_3 H k Λ)
include coeffIffRange
omit γ δ coeffIffRange
end PureShimura.ChevalleyGroups
