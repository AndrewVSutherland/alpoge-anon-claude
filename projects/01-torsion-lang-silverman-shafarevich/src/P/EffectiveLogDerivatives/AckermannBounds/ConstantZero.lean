import P.EffectiveHeightBounds.ExplicitConeBounds.SubgroupMaxBound
import P.EffectiveVojtaInequality.RestrictionOfScalars.AbcStatementComputableRelativeAbc
import P.EffectiveAbelianVarieties.HermiteReduction.FourPosAlgGt
import P.EffectiveAbelianVarieties.HermiteReduction.DiagPosIsSymmDiagonal

namespace Arithmetic.AckermannBounds.ComputableConstTheory

open Arithmetic.AbelianHeights ExplicitAbelianVarieties

def arithmeticInProof_12 (M₀ : ℕ → ℕ) : ℕ → ℕ → ℕ := arithmeticAbelianHeights_89 (fun g n => 4 * factorialMatrixMatrix g (n + 1)) (fun _ => 4) M₀

def constantZeroInProof_4 (S G G₁ : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ :=
  arithmeticAbelianHeights_90 (fun g n M d => infinitePlaceInProof_8 g M (n + 1) * d)
    (arithmeticAbelianHeights_70 S arithmeticAbelianHeights_31 (subgroupMaxBound E.constantZero G G₁ G))

theorem constantZeroInProof_3 {M₀ S G G₁ : ℕ → ℕ} (hS : EffectiveAlgebra.CharZeroIsAlgClosedCondition_21 G) (hG : EffectiveAlgebra.MatrixMvPolynomialCondition_5 G)
    (hC : CurveReduction.EffectiveFormImpl.ArithmeticConditionCondition_2 G₁) (h : ConeCondition_8 S M₀) : MatrixSiegelCondition_21 (arithmeticInProof_12 M₀) (constantZeroInProof_4 S G G₁) :=
  constantZeroInProof_8 constantZeroInProof hS hG hC h addGt_48 fourPosAlgGt diagPosIsSymmDiagonal

attribute [local irreducible] Computable infinitePlaceInProof_8 factorialMatrixMatrix in
theorem computableConstantZero_2 (h : ComputableConeConditionCondition) : ComputableCondition_16 :=
  have hB : Computable E.constantZero := E.PosMatrixSubData.coeffIdentityComputable_2.2 _ _ E.ConstantFamily.ncardCard_2 E.PosMatrixSubData.coeffIdentityComputable_2.1
  computableGt_82 E.constantZero hB constantZeroInProof h (M₁ := fun g n => 4 * factorialMatrixMatrix g (n + 1))
    (C₁ := fun g n M d => infinitePlaceInProof_8 g M (n + 1) * d) (M₂ := fun _ => 4) computableGtAdd_5
    computableGtAdd_8 (.const 4) addGt_48 fourPosAlgGt diagPosIsSymmDiagonal

end Arithmetic.AckermannBounds.ComputableConstTheory
