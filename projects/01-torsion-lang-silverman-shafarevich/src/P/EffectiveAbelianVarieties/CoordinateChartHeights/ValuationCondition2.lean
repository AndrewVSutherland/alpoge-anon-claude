import P.EffectiveAbelianVarieties.RiemannForms.ImpLevelComputable
import P.EffectiveAbelianVarieties.ThetaValueIntegrality.Frames
import P.EffectiveAbelianVarieties.CoordinateChartHeights.Isomorphic2

namespace ExplicitAbelianVarieties

theorem ComputableMatrixCondition_2.linearUnitElimCondition {β : ℕ → ℕ} (h : ComputableMatrixCondition_2 β) (hβ : Computable β) : ComputableNumberFieldCondition_11 β :=
  coversMulIdentity hβ algebraMapAlgebraicNumbers linearUnit (elimCondition_3 algebraMapAlgebraicNumbers (h.linearUnit_2 hβ))
    (computableFactorial_5 hβ (h.factorialInProof_45 hβ))

theorem bGt_8 (h : IsWeightedHomogeneousLogHeightTheory.valuationInProof ∨ Arithmetic.AbelianHeights.MatrixSiegelCondition_4) (b : ℕ) : ComputableNumberFieldCondition_11 fun _ => b :=
  have ⟨_, _, h, level⟩ := factorialDivisibility h
  (bGt_2 h level b).linearUnitElimCondition (.const b)

theorem valuationCondition_23 : ValuationCondition_32 :=
  ⟨fun h => bGt_8 (.inl h), fun h => (levelComputable h).linearUnitElimCondition .id,
    fun _ _ _ _ c c' _ h => isomorphicInProof c c' h⟩

end ExplicitAbelianVarieties
