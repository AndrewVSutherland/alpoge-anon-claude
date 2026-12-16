module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.GamPrimitiveElementConstant
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.MvPolynomialIdentity
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.GamPrimitiveElementConstant4
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.SubalgebraBound12

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem SubalgebraGamPrimitiveElementData.expIdentityMemSupp (hH : ZeroFreeHalfPlane.Field.QuantitativeImpl.NeZeroMeasurableConditionCondition L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ gamPrimitiveElementConstant_8 : ℕ, c₀ ≤ gamPrimitiveElementConstant_8 → ∀ (gam_2 primitiveElementConstantImpl c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl), x₀ ≤ subalgebraInProof.x →
    ∀ (X : R.cardCharZero → MixedSampleSpace → expIdentity subalgebraInProof.w.D subalgebraInProof.q) (Xb : Fin subalgebraInProof.I → MixedSampleSpace → expIdentity subalgebraInProof.w.D R.q'), R.HaveISubalgebraCondition X Xb →
      ∀ p ∈ R.suppInProof_2,
        ∑ ν : Fin subalgebraInProof.N, (R.r' * subalgebraInProof.a₀ * rexpInProof (Real.log subalgebraInProof.x) (R.S (.inl ν)) -
            subalgebraInProof.a₀ / 2 * ∑ τ, ∫ u in (0 : ℝ)..Real.log subalgebraInProof.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) -
            subalgebraInProof.I * subalgebraInProof.a₀ * subalgebraInProof.x ^ (-8 : ℝ) ≤
          (R.valuationSubringSubalgebra p.1).b (R.submoduleZMod_17 X) ((R.valuationSubringSubalgebra p.1).isUnitIffEval (R.subalgebraInProof_21 X Xb)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, h₁⟩ := IPosFlatTheory.gamPrimitiveElementConstant hH β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := IPosFlatTheory.mvPolynomialIdentity_6 hH β₀ A a K₀ Q cH
  obtain ⟨c₃, h₃⟩ := IPosFlatTheory.gamPrimitiveElementConstant_4 hH β₀ A a K₀ Q cH
  obtain ⟨c₄, h₄⟩ := IPosFlatTheory.subalgebraBound_10 (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max c₁ c₂) (max c₃ c₄), fun gamPrimitiveElementConstant_8 hc gam_2 primitiveElementConstantImpl c B => ?_⟩
  obtain ⟨x₁, g₁⟩ := h₁ gamPrimitiveElementConstant_8 (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc) gam_2 primitiveElementConstantImpl c B
  obtain ⟨x₂, g₂⟩ := h₂ gamPrimitiveElementConstant_8 (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc) gam_2 primitiveElementConstantImpl c B
  obtain ⟨x₃, g₃⟩ := h₃ gamPrimitiveElementConstant_8 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc) gam_2 primitiveElementConstantImpl c B
  obtain ⟨x₄, g₄⟩ := h₄ gamPrimitiveElementConstant_8 (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc) gam_2 primitiveElementConstantImpl c B
  refine ⟨max (max (max x₁ x₂) (max x₃ x₄)) 1, fun subalgebraInProof R hx X Xb hJU p hp => ?_⟩
  have hx0 : max (max x₁ x₂) (max x₃ x₄) ≤ subalgebraInProof.x := le_trans (le_max_left _ _) hx
  have hx1 : (1 : ℝ) ≤ subalgebraInProof.x := le_trans (le_max_right _ _) hx
  have hB := g₁ subalgebraInProof R (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx0) p hp X Xb hJU
  have hP := g₂ subalgebraInProof R (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx0) p hp X Xb hJU
  have hF := g₃ subalgebraInProof R (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx0) p hp X Xb hJU
  have hN := g₄ subalgebraInProof R (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx0) p hp
  have hε0 : 0 ≤ (subalgebraInProof.I : ℝ) * subalgebraInProof.a₀ * subalgebraInProof.x ^ (-8 : ℝ) := by
    have hZImpl : (0 : ℝ) ≤ R.Z := le_trans (by norm_num) R.hZBound
    have hh : 0 ≤ subalgebraInProof.h := le_trans (pow_nonneg hZImpl _) R.hGamLeSubalgebra
    have ha : 0 ≤ subalgebraInProof.a₀ := by unfold QuantitativeNeZeroStartScData.a₀; exact mul_nonneg hh (by linarith)
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ha) (Real.rpow_nonneg (by linarith) _)
  set ε : ℝ := (subalgebraInProof.I : ℝ) * subalgebraInProof.a₀ * subalgebraInProof.x ^ (-8 : ℝ) with hε
  have hI : (1 : ℝ) ≤ subalgebraInProof.I := by exact_mod_cast R.I_pos
  have hcard : (Fintype.card R.cardCharZero : ℝ) * (ε / (2 * (Fintype.card R.cardCharZero : ℝ))) ≤ ε / 2 := by
    rcases Nat.eq_zero_or_pos (Fintype.card R.cardCharZero) with h0 | h0
    · rw [h0, Nat.cast_zero, zero_mul]; linarith
    · have hc0 : (0 : ℝ) < Fintype.card R.cardCharZero := Nat.cast_pos.mpr h0
      rw [show (Fintype.card R.cardCharZero : ℝ) * (ε / (2 * (Fintype.card R.cardCharZero : ℝ))) = ε / 2 * ((Fintype.card R.cardCharZero : ℝ) / (Fintype.card R.cardCharZero : ℝ)) by ring, div_self hc0.ne', mul_one]
  have hcs : (Fintype.card R.cardCharZero : ℝ) = (subalgebraInProof.N : ℝ) + (Fintype.card (Fin subalgebraInProof.I × Fin R.evalIdentity_12) : ℝ) := by
    simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
  have hsum : (subalgebraInProof.N : ℝ) * (ε / (4 * (Fintype.card R.cardCharZero : ℝ))) + (subalgebraInProof.N : ℝ) * (ε / (4 * (Fintype.card R.cardCharZero : ℝ))) +
      (Fintype.card (Fin subalgebraInProof.I × Fin R.evalIdentity_12) : ℝ) * (ε / (2 * (Fintype.card R.cardCharZero : ℝ))) ≤ ε / 2 := by
    have h2 : (subalgebraInProof.N : ℝ) * (ε / (4 * (Fintype.card R.cardCharZero : ℝ))) + (subalgebraInProof.N : ℝ) * (ε / (4 * (Fintype.card R.cardCharZero : ℝ))) +
        (Fintype.card (Fin subalgebraInProof.I × Fin R.evalIdentity_12) : ℝ) * (ε / (2 * (Fintype.card R.cardCharZero : ℝ))) = ((subalgebraInProof.N : ℝ) + (Fintype.card (Fin subalgebraInProof.I × Fin R.evalIdentity_12) : ℝ)) * (ε / (2 * (Fintype.card R.cardCharZero : ℝ))) := by ring
    rw [h2, ← hcs]; exact hcard
  have a1 := Finset.sum_le_sum (s := Finset.univ) fun ν _ => hN ν
  have hSumLeSumIdentity := Finset.sum_le_sum (s := Finset.univ) fun ν _ => hF ν
  have a2 := Finset.sum_le_sum (s := Finset.univ) fun bi _ => hP bi
  simp only [Fintype.sum_sum_type] at hB
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    smul_neg] at a1 hSumLeSumIdentity a2 hB ⊢
  linarith

end ArtinLSeries
