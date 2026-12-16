module
public import P.GaloisGeometryBaseChange.RestrictionOfScalars.NumberFieldIsGaloisCondition
public import P.Framework.SubmoduleSystems.MeasuredSystems.RelIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ZeroFreeHalfPlane.Field.InfIdemInfAssocTheory
open ArithmeticProofFramework

theorem isUnitMatrixLe {A : ArithmeticGaussianGeometry} {ι : Type} [Fintype ι] [DecidableEq ι] (ℓ : Nat.Primes)
    {t : Matrix ι ι ℤ} (ht : (intMatrixCast ℚ t).det ≠ 0) {X Y : A.M.Sub ι} (hXY : X ≤ Y)
    (hX : ArithmeticGaussianGeometry.rationalImage t X = X) (hY : ArithmeticGaussianGeometry.rationalImage t Y = Y) : A.localImageDefectENNReal ℓ t X ≤ A.localImageDefectENNReal ℓ t Y := by
  have hu : IsUnit (intMatrixCast ℚ t).det := isUnit_iff_ne_zero.mpr ht
  have h1 : intMatrixCast ℚ t * (intMatrixCast ℚ t)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  have h2 : (intMatrixCast ℚ t)⁻¹ * intMatrixCast ℚ t = 1 := Matrix.nonsing_inv_mul _ hu
  have hX' : X.map (intMatrixCast ℚ t) = X := hX
  have hY' : Y.map (intMatrixCast ℚ t) = Y := hY
  have hc : X.comap (intMatrixCast ℚ t) = X := by
    have e : X.map (intMatrixCast ℚ t) = X.comap (intMatrixCast ℚ t)⁻¹ := SubmoduleSystem.Sub.comapSubmoduleIdentity h1 h2 X
    calc X.comap (intMatrixCast ℚ t) = (X.comap (intMatrixCast ℚ t)⁻¹).comap (intMatrixCast ℚ t) := by rw [← e, hX']
      _ = X.comap ((intMatrixCast ℚ t)⁻¹ * intMatrixCast ℚ t) := SubmoduleSystem.Sub.comapEqV _ _ _
      _ = X := by rw [h2, SubmoduleSystem.Sub.comapIffValuation_4]
  have hb : A.realize ℓ X = A.realize ℓ Y ⊓ (A.realize ℓ X).comap t := by
    have h := A.realize_inf_comap ℓ t Y X
    rwa [hc, inf_eq_right.mpr hXY] at h
  have hm : (A.realize ℓ X).map t = (A.realize ℓ Y).map t ⊓ A.realize ℓ X := by
    conv_lhs => rw [hb]
    exact SubmoduleSystem.Sub.comapSubmoduleIdentity_2 _ _ _
  unfold ArithmeticGaussianGeometry.localImageDefectENNReal
  rw [hX', hY', hm]
  calc (A.pl ℓ).T.rel (A.realize ℓ X) ((A.realize ℓ Y).map t ⊓ A.realize ℓ X)
      = (A.pl ℓ).T.rel (A.realize ℓ X) ((A.realize ℓ Y).map t) :=
        RelAddEdistTheory.relIdentity_3 _ (by rw [inf_comm _ (A.realize ℓ X), ← inf_assoc, inf_idem])
    _ ≤ (A.pl ℓ).T.rel (A.realize ℓ Y) ((A.realize ℓ Y).map t) :=
        RelAddEdistTheory.relBound_3 _ ((A.realize ℓ).mono hXY) _

end ZeroFreeHalfPlane.Field.InfIdemInfAssocTheory
