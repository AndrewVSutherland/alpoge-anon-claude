import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.LeftInvEqRightInvToSubring
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.MatrixSubring3
import P.PadicFrobeniusMethod.EffectiveSizeLevels.ToSubringCondition
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.ChevalleyGroups.TwoValMulTheory
open Matrix PureShimura.L Decompositions
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {Λ Λ' : LtImpl l} {ν μ ρ q q' : Fin l → ℤ}
section
variable {R : Type} [CommRing R] {A : Subring R} {g g' : FlipCondition n R} {ϖ : Rˣ}
variable {R' : Type} [CommRing R'] (φ : R →+* R')
end
variable {K : Type} [Field K] {O : ValuationSubring K} {ϖ : Kˣ} {g g' b : FlipCondition n K} (φ : MemToSubringFacToSubringData O ϖ)
include φ
variable (γ' : TopSubringTopEquivLeftInvEqRightData H O.toSubring)
include γ'
omit φ γ'
theorem mvPolynomialTop_4 : PadicFrobenius.SubalgebraMvPolynomialCondition_4 := fun _ _ _ σ => σ.matrixSubring_3.instMaxInProof fun c h => ⟨h.1, fun _ K _ _ _ ι ok _ =>
  subStrictBound ⟨(h.2 c le_rfl K ok.unit').1, (h.2 c le_rfl K ok.unit').2⟩ ι⟩
end PureShimura.ChevalleyGroups.TwoValMulTheory
