module
public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.BoxTileEstimates.SaturatedSystems.CoefficientNormLeTrans

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinLSeries.FullImpl.SysMeasurableSumTheory.InvLeInvPowLePowOfLeOneTheory

open ZeroFreeHalfPlane

theorem powBoundInProof_1693 {c₀ : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} (invLeInv : ParWidthFactorialBoundTestData c₀ sc g) : sc.T ^ 2 ≤ g.β := by
  have hT0Impl : 0 < sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hx0 : 0 ≤ sc.e / sc.T := div_nonneg sc.valuePos.le hT0Impl.le
  have hx : sc.e / sc.T ≤ 1 / sc.T ^ 2 := by
    calc sc.e / sc.T ≤ (1 / sc.T) / sc.T := by gcongr; exact sc.addLeLog
      _ = 1 / sc.T ^ 2 := by ring
  have hx1 : 1 / sc.T ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [sc.tEqLeSelfPowLe]
  have h4 : (sc.e / sc.T) ^ 4 ≤ 1 / sc.T ^ 2 :=
    calc (sc.e / sc.T) ^ 4 ≤ (sc.e / sc.T) ^ 1 :=
          pow_le_pow_of_le_one hx0 (hx.trans hx1) (by norm_num)
      _ = sc.e / sc.T := pow_one _
      _ ≤ 1 / sc.T ^ 2 := hx
  have hinv : g.β⁻¹ ≤ (sc.T ^ 2)⁻¹ :=
    (invLeInv.1.2.trans (sc.hPowBound_2.trans h4)).trans_eq (one_div _)
  exact (inv_le_inv₀ g.hValuePos (by positivity)).1 hinv

theorem tInProof_2 {c₀ c c' : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} (hcc : c' ≤ c) (invLeInv : ParWidthFactorialBoundTestData c₀ sc g)
    (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) (hW : SubringOrderExponentTestData c sc g sc.T) (hG : (g.β * sc.T) ^ c ≤ sc.G) (hΛ : sc.G ^ c ≤ sc.ω.Λ) :
    SubringOrderExponentTestData c' sc g sc.T ∧ (g.β * sc.T) ^ c' ≤ sc.G ∧ sc.G ^ c' ≤ sc.ω.Λ := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hAddBound_15 : 1 ≤ g.β := le_trans (one_le_pow₀ coefficientNormInProof) (powBoundInProof_1693 invLeInv)
  have logInProof_149 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hAddBound_15 coefficientNormInProof
  have hG1Impl : 1 ≤ sc.G := coefficientNormInProof.trans sc.maxBound
  exact ⟨ArtinLSeries.FullImpl.MulLeMulOfNonnegLeftCeilMonoTheory.TsubLeTsubRightTsubLeSelfTheory.coefficientNormOneLePow hcc hW, (pow_le_pow_right₀ logInProof_149 hcc).trans hG,
    (pow_le_pow_right₀ hG1Impl hcc).trans hΛ⟩

theorem powBoundExpLe {c₀ : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} (invLeInv : ParWidthFactorialBoundTestData c₀ sc g) (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) {ϖ : ℝ≥0}
    {i₀ R : ℕ} (hϖ : (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η))) (hR : (ϖ : ℝ) * sc.G ^ 2 ≤ R)
    (isOfFinAddOrderInProof_5 : (R : ℝ) ≤ sc.G ^ 3) : sc.T ≤ ϖ ∧ (ϖ : ℝ) ≤ sc.G := by
  have hβ := powBoundInProof_1693 invLeInv
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hexpImpl : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.hValuePos_2.le)
  have hG0Impl : 0 < sc.G := by linarith [sc.maxBound]
  constructor
  · rw [hϖ]
    have h1 : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right g.hValuePos.le hexpImpl
    have h2 : 100 * sc.T ≤ sc.T ^ 2 := by nlinarith
    linarith
  · have h : (ϖ : ℝ) * sc.G ^ 2 ≤ sc.G * sc.G ^ 2 := (hR.trans isOfFinAddOrderInProof_5).trans_eq (by ring)
    exact le_of_mul_le_mul_right h (by positivity)

theorem powLeExp_16 {c₀ : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} (invLeInv : ParWidthFactorialBoundTestData c₀ sc g) (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) {Θ : ℝ}
    (logInProof_149 : Real.log (g.β * sc.T) ≤ Θ) : sc.T ≤ Real.exp Θ := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hAddBound_15 : 1 ≤ g.β := le_trans (one_le_pow₀ coefficientNormInProof) (powBoundInProof_1693 invLeInv)
  have hpos : 0 < g.β * sc.T := mul_pos g.hValuePos (by linarith)
  have h := (Real.log_le_iff_le_exp hpos).1 logInProof_149
  have h' : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) hAddBound_15
  linarith

end ArtinLSeries.FullImpl.SysMeasurableSumTheory.InvLeInvPowLePowOfLeOneTheory

end
