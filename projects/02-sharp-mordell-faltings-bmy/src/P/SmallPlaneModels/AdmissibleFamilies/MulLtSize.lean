module
public import P.SmallPlaneModels.AdmissibleFamilies.FinInfEqLog
public import P.SmallPlaneModels.AdmissibleFamilies.ValueLeJump
public import P.SmallPlaneModels.BranchClasses.LogDiscrLeSubring

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {hT : LogConditionLeafData} {s : BasisBranchData} {d : ℕ} {Ω ψ φ : Type}

theorem LamLogCardBoundAdmissibleData.mulLtSize [Finite ψ] [Finite φ] (overInProof_24 : IdealMvPolynomialCondition_17) (hs : s.LinearIndependentCondition)
    (V : LamLogCardBoundAdmissibleData hT s d Ω) (c : PivotSecondPowerLcInvData s ψ φ) (hp : c.power = s.reductionInProof)
    (hc : ∀ i, c.lines i = PairHeightOneSpectrumRangeLaData.inrInProof_6 (c.setInProof i)) {δ : ℝ} (hδ : 0 < δ)
    (F : ∀ o, (V.C o).LamHeightOneSpectrumInfinitePlace c (V.lam o) (δ * V.J o)) : ∃ ρ > (0 : ℝ), ∀ o, ρ * V.J o < (V.X o).size := by
  classical
  obtain ⟨t, ht⟩ := V.valueLeJump hs c hp hδ F
  have hg : (0 : ℝ) < (8 * s.σ.g - 8 : ℕ) := by
    have := s.σ.two_le
    exact_mod_cast (by omega : 0 < 8 * s.σ.g - 8)
  have hK : (0 : ℝ) < 32 * (8 * s.σ.g - 8 : ℕ) := by positivity
  obtain ⟨ρ₀, hOneBound_25, H⟩ := BaseClassesPairLcInvData.logDiscrLeSubring (F := fun o => (V.X o).F) (J := V.J) overInProof_24 hT
    (fun o => (V.X o).finrank_eq) V.logBound_2 c t (fun o => (ht o).1) (div_pos hδ hK)
  set M : ℝ := max 1 (Real.log s.rangeLagrangeLog) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMPos : 0 < M := lt_of_lt_of_le one_pos hM1
  refine ⟨ρ₀ / M, div_pos hOneBound_25 hMPos, fun o => ?_⟩
  by_contra hlt'
  have hlt := not_lt.mp hlt'
  have hJImpl : 1 ≤ V.J o := V.logBound_2 o
  have hsize : 1 ≤ (V.X o).size := (V.X o).oneLeMax
  have hAckBoundEqMulLeOfLeOneLeft : ρ₀ / M * V.J o ≤ ρ₀ * V.J o := by
    gcongr
    exact div_le_self hOneBound_25.le hM1
  have differentiableOnEqExp : Real.log s.rangeLagrangeLog ≤ ρ₀ * V.J o := by
    have h1 : 1 ≤ ρ₀ / M * V.J o := hsize.trans hlt
    have h2 : ρ₀ * V.J o = M * (ρ₀ / M * V.J o) := by field_simp
    rw [h2]
    calc Real.log s.rangeLagrangeLog ≤ M := le_max_right _ _
      _ = M * 1 := (mul_one M).symm
      _ ≤ M * (ρ₀ / M * V.J o) := by gcongr
  have hm := (ht o).2
  have hf := V.reduced o
  have hordBound := H o (fun v => .inr ((F o).infinitePlaceInProof_9 v)) (fun w => (F o).heightOneSpectrum_18 w.maximalIdeal)
    (((V.X o).arithmeticLeSize.trans hlt).trans hAckBoundEqMulLeOfLeOneLeft)
    (fun w z hz => by
      have := hm.finitePlaceLeOne_2 (F o) hc hf w.maximalIdeal z hz
      rwa [FinitePlace.mk_maximalIdeal] at this)
    (fun v z hz => (hm.inrInProof_17 (F o) hc hf v z hz).trans
      ((Real.le_exp_log _).trans (Real.exp_le_exp.mpr differentiableOnEqExp)))
  rw [hm.finInfEqLog (F o)] at hordBound
  have hSphereMembership := (F o).mvPolynomialInProof_4
  have hd : (1 : ℝ) ≤ d := by
    rw [← (V.X o).finrank_eq]
    exact_mod_cast Module.finrank_pos
  have hnn : 0 ≤ δ * V.J o / (32 * (8 * s.σ.g - 8 : ℕ)) := by positivity
  have : δ / (32 * (8 * s.σ.g - 8 : ℕ)) * V.J o ≤ d * (Real.log (F o).q - 2 * Real.log (F o).U) := by
    calc δ / (32 * (8 * s.σ.g - 8 : ℕ)) * V.J o = δ * V.J o / (32 * (8 * s.σ.g - 8 : ℕ)) := by ring
      _ ≤ 1 * (δ * V.J o / (32 * (8 * s.σ.g - 8 : ℕ))) := (one_mul _).ge
      _ ≤ d * (Real.log (F o).q - 2 * Real.log (F o).U) := by gcongr
  linarith

end Arithmetic.CurveReduction
