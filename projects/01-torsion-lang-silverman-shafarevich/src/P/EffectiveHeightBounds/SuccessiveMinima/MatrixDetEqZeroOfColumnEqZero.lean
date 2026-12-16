import P.FixedDegreeWittMethod.WittCoordinateIdeals.AbcRelativeFixedDegreeCondition
import P.EffectiveHeightBounds.SuccessiveMinima.ArithmeticFixedDegreeCondition3

namespace Arithmetic.FixedDegree
open NumberField Matrix

theorem matrixDetEqZeroOfColumnEqZero (hD : NumberFieldMatrixCondition_7) (hF : ArithmeticFixedDegreeCondition_5)
    (hE : ArithmeticFixedDegreeCondition_11) (hI : NumberFieldMatrixCondition_13) (hM : NumberFieldMatrixCondition_21)
    (hA : ArithmeticFixedDegreeCondition_15) (hP : NumberFieldMatrixCondition_14) : CardConditionLenConditionCondition_4 := by
  intro hB F ι _ _ _ _ s V Φ S hV hΦ
  have hst : InjectiveMulVecCondition V Φ S := ⟨hV, hΦ⟩
  obtain ⟨C, hC⟩ := hE (hF hD) F ι s V Φ S hst
  have hpos : ∀ k, 0 < infinitePlaceInProof_2 V (fun i => C i k) := fun k =>
    (hI F ι s V _).2 hV fun h => hC.1 (Matrix.det_eq_zero_of_column_eq_zero k fun i =>
      congrFun h i)
  refine ⟨C, fun k => Real.log (infinitePlaceInProof_2 V (fun i => C i k)), hC.1, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    exact Real.log_le_log (hpos a) (hM F ι s V Φ C hC hab)
  · intro l k
    refine ⟨fun w => ?_, fun w => ?_⟩
    · have h := (hC.2 k).1 w l
      rw [← Matrix.mul_assoc]
      exact h
    · rw [Real.exp_log (hpos k)]
      exact (hI F ι s V (fun i => C i k)).1 w l
  · intro k
    rw [Real.log_le_iff_le_exp (hpos k)]
    exact hA hB F ι s V Φ S hst C hC k
  · intro j T o o' h₁ h₂
    exact hP F ι s V Φ S hst C hC j T o o' h₁ h₂

end Arithmetic.FixedDegree
