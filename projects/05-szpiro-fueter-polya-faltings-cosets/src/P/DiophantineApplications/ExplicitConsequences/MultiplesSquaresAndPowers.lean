import P.SzpiroConjecture.ExplicitConstants.ExplicitConstantsFormInteger2
import P.DiophantineApplications.ConsecutiveSquareValues.SquareValuesAndRationalDistances
import P.SzpiroConjecture.DiophantineCorollaries.IccFilter2
import P.DiophantineApplications.CrossRatioHeights.ComputableRange
import P.DiophantineApplications.PolynomialValueRadicals.Corollaries20
import P.DiophantineApplications.PolynomialValueRadicals.Corollaries16
import P.DiophantineApplications.PolynomialValueRadicals.Corollaries18

namespace Arithmetic.AckermannBounds.NatCastFloorEqFloorLeFloorTheory

open AbcStatement Corollaries OfNatLeAbsPosTheory

theorem explicitInequalitiesArithmetic : CastRingHomSeparableCondition_8 explicitInequalities_11 := fun f hf H n h2 hH =>
  PolynomialAbcCorollaries.ExplicitInequalitiesImpl.arithmeticVariants_18 _ n f hf rfl H h2 hH

theorem zeroLeTwoLeFloor {M : ℕ → ℕ → ℕ} (hM : CastRingHomSeparableCondition_8 M) : CastRingHomSeparableCondition_43 (M 3 15) := by
  intro f hf h3 H h2 hH a b hab hNeInProof
  have hH0 : 0 ≤ H := zero_le_two.trans h2
  have h := hM f hf ⌊H⌋₊ 15 (Nat.le_floor (by exact_mod_cast h2)) (fun i => by
    rw [Int.natCast_floor_eq_floor hH0, Int.le_floor, Int.cast_abs]
    exact hH i) a b hab hNeInProof
  rw [h3, show (((3 : ℕ) : ℝ) - 1 - 1 / (((15 : ℕ) : ℝ) + 1)) = 3 - 1 - 1 / 16 by norm_num] at h
  rw [Real.rpow_natCast]
  exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hH0) _)
    (Nat.cast_nonneg _))

theorem integralMultiples_natAbs_le :
    IntegralMultipleBound (integralMultipleIndexBound (ExplicitConstantsForm.integerConstant 49)
      (NatMulToCompTheory.rangeInProof_25 ExplicitConstantsForm.lamIdentity_11)) :=
  eraseImageHcountHMdef _ _ EqZeroOrPosOnePosTheory.explicitConstantsFormInteger (NatMulToCompTheory.rangeInProof_41 ExplicitConstantsForm.relativeInequalityAtLamIdentity)

theorem sIntegralMultiples_sq_le :
    SIntegralMultipleBound (sIntegralMultipleConstant (ExplicitConstantsForm.integerConstant 49)
      (NatMulToCompTheory.rangeInProof_44 ExplicitConstantsForm.lamIdentity_11 1 3)) :=
  eraseImageHcountHMdef_2 _ _ EqZeroOrPosOnePosTheory.explicitConstantsFormInteger
    (NatMulToCompTheory.rangeInProof_49 ExplicitConstantsForm.relativeInequalityAtLamIdentity 1 3 le_rfl)

theorem exists_ellipticPrimitiveDivisor :
    EllipticPrimitiveDivisorBound (primitiveDivisorThreshold (ExplicitConstantsForm.integerConstant 49) (explicitInequalities_11 3 15)) :=
  denConditionEraseImage _ _ EqZeroOrPosOnePosTheory.explicitConstantsFormInteger (zeroLeTwoLeFloor explicitInequalitiesArithmetic)

theorem squaring_buchiDefinable :
    BuchiDefinesSquaring (max (EffectiveNumberFieldBounds.valueRunBound SquareValuesAndRationalDistances.polyValueAbcConstant 2) 2) :=
  maxCondition_2 _ SquareValuesAndRationalDistances.buchi_integerSquares

theorem mul_buchiDefinable :
    BuchiDefinesProduct (max (EffectiveNumberFieldBounds.valueRunBound SquareValuesAndRationalDistances.polyValueAbcConstant 2) 2) :=
  maxCondition_16 _ SquareValuesAndRationalDistances.buchi_integerSquares

theorem asymptoticFermat_coeff :
    AsymptoticFermatCoeffBound (fermatExponentBound ExplicitConstantsForm.lamIdentity_11 PreperiodicPoints.ExplicitInequalitiesImpl.arithmeticExplicitInequalities_9
      (rangeInProof_21 corollariesInProof_41)) :=
  rangeHMdefCastNonneg _ _ ExplicitConstantsForm.relativeInequalityAtLamIdentity PreperiodicPoints.ExplicitInequalitiesImpl.basisFinrank_9

theorem asymptoticFermat :
    AsymptoticFermatBound (fermatExponentBound ExplicitConstantsForm.lamIdentity_11 PreperiodicPoints.ExplicitInequalitiesImpl.arithmeticExplicitInequalities_9
      (rangeInProof_21 corollariesInProof_41)) :=
  rangeHMdefCastNonneg_2 _ _ ExplicitConstantsForm.relativeInequalityAtLamIdentity PreperiodicPoints.ExplicitInequalitiesImpl.basisFinrank_9

theorem mulGt_87 :
    CastRingHomSeparableCondition_54 (corollariesInProof_98 arithmeticInProof_131) fun d H => d * corollariesInProof_87 d H :=
  iccFilter_3 _ powerFreeValues_shortIntervals PowerFreeValues.hrootsInProof_6

theorem castNonneg_8 :
    PrimeConditionCondition_39 (corollariesInProof_117 explicitInequalities_11) (corollariesInProof_172 explicitInequalities_11) :=
  castNonneg_4 explicitInequalitiesArithmetic

theorem rangeHcoef_3 : CastRingHomSeparableCondition_58 (corollariesInProof_89 explicitInequalities_11) :=
  rangeHcoef explicitInequalitiesArithmetic

theorem rangeHcoef_4 : CastRingHomSeparableCondition_64 (corollariesInProof_150 explicitInequalities_11) :=
  rangeHcoef_2 explicitInequalitiesArithmetic

end Arithmetic.AckermannBounds.NatCastFloorEqFloorLeFloorTheory
