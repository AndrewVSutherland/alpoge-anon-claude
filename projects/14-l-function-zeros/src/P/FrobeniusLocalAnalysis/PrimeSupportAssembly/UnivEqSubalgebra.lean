module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ShiftLastCoord

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.RpowPosOfPosNEqTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B} {K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl : ℕ}

theorem univEqSubalgebra (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl) (hx : 1 ≤ subalgebraInProof.x) (b : Fin subalgebraInProof.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ) :
    ∑ k : {k : R.cardCharZero // R.subalgebraInProof_18 k = b}, R.S k.1 τ u = R.subalgebraValuationBound b τ u := by
  classical
  have hx0 : 0 < subalgebraInProof.x := by linarith
  have hη : 0 < subalgebraInProof.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) subalgebraInProof.hPowBound_8
  have hLogHeightEqBy : subalgebraInProof.x ^ (-6 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
  have rEqZero : 0 < R.valuationBound_2 := by
    unfold SubalgebraGamPrimitiveElementData.valuationBound_2
    exact div_pos hη (by exact_mod_cast R.hValuePos_9)
  have hf1 : R.valuationBound_2 ≤ 1 / 10 := by
    unfold SubalgebraGamPrimitiveElementData.valuationBound_2
    have := R.hSubalgebraBound_4
    have h1 : subalgebraInProof.η * subalgebraInProof.x ^ (-6 : ℝ) ≤ subalgebraInProof.η := mul_le_of_le_one_right hη.le hLogHeightEqBy
    linarith [subalgebraInProof.hLe_3]
  have hL : 0 ≤ R.shiftLastCoord := by
    unfold SubalgebraGamPrimitiveElementData.shiftLastCoord
    exact Real.log_nonneg (by exact_mod_cast R.primeInProof_2.one_lt.le)
  rw [← Finset.sum_subtype (Finset.univ.filter fun k => R.subalgebraInProof_18 k = b) (fun k => by simp)
    (fun k => R.S k τ u)]
  simp only [SubalgebraGamPrimitiveElementData.subalgebraValuationBound, Pi.add_apply]
  rw [Finset.sum_filter, Fintype.sum_sum_type]
  congr 1
  · unfold QuantitativeNeZeroStartScData.repEqZero univFilter_10
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ν _ => ?_
    by_cases h : subalgebraInProof.detEqFromCols ν = b <;> simp [h, SubalgebraGamPrimitiveElementData.subalgebraInProof_18, SubalgebraGamPrimitiveElementData.S]
  · rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single b (fun b' _ hb' => Finset.sum_eq_zero fun j _ => by simp [SubalgebraGamPrimitiveElementData.subalgebraInProof_18, hb'])
      (by simp)]
    simp only [SubalgebraGamPrimitiveElementData.subalgebraInProof_18, SubalgebraGamPrimitiveElementData.S, ↓reduceIte]
    rw [Fin.sum_univ_eq_sum_range (fun i => logInProof_36 R.valuationBound_2 R.shiftLastCoord subalgebraInProof.sc.n (subalgebraInProof.repEqZero b) i τ u) R.evalIdentity_12]
    exact rangeIdentity_88 rEqZero hf1 hL τ u

end ArtinLSeries.RpowPosOfPosNEqTheory
