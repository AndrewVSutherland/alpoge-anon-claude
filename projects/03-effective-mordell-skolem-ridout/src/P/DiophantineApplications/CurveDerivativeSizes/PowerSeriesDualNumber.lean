module
public import P.DiophantineApplications.CurveDerivativeSizes.FoundationsLemmas

@[expose] public section

noncomputable section
namespace Corollaries.Curves

namespace DerivationMatrixCondition_2

variable {R : Type} [CommRing R] [Algebra ℚ R] (D : Derivation ℚ R R)

def powerSeriesDualNumber_2 : R →+* DualNumber R where
  toFun r := TrivSqZeroExt.inl r + TrivSqZeroExt.inr (D r)
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp [Derivation.leibniz, smul_eq_mul]
      ring
  map_zero' := by ext <;> simp
  map_add' a b := by
    ext <;> simp

end DerivationMatrixCondition_2

theorem inclAlgebraMap : DerivationMatrixCondition_2 := by
  intro R _ _ D ι _ _ Y Z h
  set incl := algebraMap R (DualNumber R)
  have hZImpl : (DerivationMatrixCondition_2.powerSeriesDualNumber_2 D).mapMatrix Z =
      (1 + (DualNumber.eps : DualNumber R) • Y.map incl) * Z.map incl := by
    rw [add_mul, one_mul, Matrix.smul_mul, ← Matrix.map_mul, ← h]
    ext i j <;> simp [incl, TrivSqZeroExt.algebraMap_eq_inl, DerivationMatrixCondition_2.powerSeriesDualNumber_2]
  have hmapImpl := (DerivationMatrixCondition_2.powerSeriesDualNumber_2 D).map_det Z
  have hdetImpl : (Z.map incl).det = incl Z.det := (incl.map_det Z).symm
  have htrace : (Y.map incl).trace = incl Y.trace := (AddMonoidHom.map_trace incl.toAddMonoidHom Y).symm
  rw [hZImpl, Matrix.det_mul, Matrix.det_one_add_smul, pow_two, DualNumber.eps_mul_eps, mul_zero, add_zero,
    hdetImpl, htrace] at hmapImpl
  have hsnd := congrArg TrivSqZeroExt.snd hmapImpl
  simp [incl, TrivSqZeroExt.algebraMap_eq_inl, DerivationMatrixCondition_2.powerSeriesDualNumber_2] at hsnd
  exact hsnd

end Corollaries.Curves
