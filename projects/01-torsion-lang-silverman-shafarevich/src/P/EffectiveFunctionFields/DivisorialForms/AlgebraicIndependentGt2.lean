module
public import P.EffectiveFunctionFields.DivisorialForms.Subfield
import P.EffectiveFunctionFields.DivisorialForms.AlgebraicIndependent

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SizedThetaPresentations
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.EffectiveAlgebra Arithmetic.CharZeroOpensCondition Fintype
open scoped Nat

variable {g M : ℕ}
theorem algebraicIndependentGt_12 {f : Frame g M} (hf : subalgebraOpens_3 M f ≠ 0) :
    AlgebraicIndependent ℚ fun i => algebraMapExp (g := g) M (f i) := by
  classical
  have hjacImpl : Arithmetic.MatrixConditionSubmonoidSingleData.subalgebraInProof_12.matrixDependent (fun s => expInProof_5 (g := g) M (f s)) ≠ 0 := by
    intro h0
    apply hf
    rw [subalgebraOpens_3, subalgebraOpens_5, h0, mul_zero, smul_zero]
  have hconv : Convex ℝ (opensInProof g : Set (arithmeticAbelianHeights_4 g → ℂ)) :=
    fun x hx y hy a b ha hb hab => convexMatrix hx hy ha hb hab
  have hq : AlgebraicIndependent ℚ fun s => expInProof_5 (g := g) M (f s) :=
    (Arithmetic.MatrixConditionSubmonoidSingleData.subalgebraInProof_12.algebraicIndependent_7 hconv.isPreconnected hjacImpl).restrictScalars
      (K := ℂ) (algebraMap ℚ ℂ).injective
  exact hq.map' (f := IsScalarTower.toAlgHom ℚ (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g))
    (IsFractionRing.injective (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g))

end Arithmetic.AbelianHeights.SizedThetaPresentations
