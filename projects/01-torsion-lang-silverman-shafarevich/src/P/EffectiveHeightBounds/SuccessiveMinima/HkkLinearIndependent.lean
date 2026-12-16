import P.EffectiveHeightBounds.SuccessiveMinima.ArithmeticFixedDegreeCondition3

noncomputable section
namespace Arithmetic.FixedDegree

theorem hkkLinearIndependent : NumberFieldMatrixCondition_21 := by
  intro F ι _ _ _ _ s V Φ C hC k k' hkk'
  obtain ⟨hdetImpl, hminImpl⟩ := hC
  have hind : LinearIndependent F fun k i => C i k :=
    Matrix.linearIndependent_cols_of_det_ne_zero hdetImpl
  have hout : k' ∉ {k'' : Fin s | k'' < k} := fun h => absurd hkk' (not_le.mpr h)
  exact (hminImpl k).2 _ (hminImpl k').1 (hind.notMem_span_image hout)

end Arithmetic.FixedDegree
