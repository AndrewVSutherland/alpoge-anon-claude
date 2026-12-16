module

public import P.EntropyEstimates.ShiftedEntropyInequality.ScInvAnti
public import P.EntropyEstimates.ShiftedEntropyInequality.SqrtPolynomial
public import P.EntropyEstimates.ShiftedEntropyInequality.NeZeroLeSc2
public import P.EntropyEstimates.ShiftedEntropyInequality.NeZeroLeSc3
public import P.EntropyEstimates.ShiftedEntropyInequality.PowBound
public import P.EntropyEstimates.ShiftedEntropyInequality.PadicAlgClMono
public import P.EntropyEstimates.ShiftedEntropyInequality.PowLeMatrix

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.InvLeIffOneLeMulLtOfMulLtMulRightTheory

theorem powBoundInProof_1254 {P Θ u e₁ e₂ a b S : ℝ} (hΘ : 100 ≤ Θ) (hP : 1 ≤ P) (hu0 : 0 < u)
    (huP : u * (P * Θ ^ 2) ≤ 1) (he₁ : 0 ≤ e₁) (hTMemRange_2 : e₁ ≤ u) (he₂ : 0 ≤ e₂) (hTMemRange_3 : e₂ ≤ u)
    (ha : 0 ≤ a) (ha' : a ≤ P) (hb : 0 ≤ b) (hb' : b ≤ P) (hS : 0 < S) :
    (a + b) * (2 * (e₁ + e₂ + 4 * u) + √(8 * S * (u ^ 2 / (8 * S)))) +
      (2 * (e₁ + e₂ + 4 * u) + √(8 * S * (u ^ 2 / (8 * S)))) ^ 2 / 2 ≤ 1 / 2 := by
  have h8Impl : 8 * S * (u ^ 2 / (8 * S)) = u ^ 2 := by field_simp
  rw [h8Impl, Real.sqrt_sq hu0.le]
  set E := 2 * (e₁ + e₂ + 4 * u) + u with hE
  have hE0 : 0 ≤ E := by rw [hE]; linarith
  have hMulIdentity_227 : E ≤ 13 * u := by rw [hE]; linarith
  have hTBound_3 : (10000 : ℝ) ≤ Θ ^ 2 := by nlinarith
  have hMulEqBy_249 : u * P * 10000 ≤ 1 := by
    have h1 : u * P * 10000 ≤ u * P * Θ ^ 2 :=
      mul_le_mul_of_nonneg_left hTBound_3 (mul_nonneg hu0.le (by linarith))
    nlinarith
  have hu : u * 10000 ≤ 1 := by nlinarith
  have h1 : (a + b) * E ≤ (2 * P) * (13 * u) :=
    mul_le_mul (by linarith) hMulIdentity_227 hE0 (by linarith)
  have h2 : E ^ 2 ≤ (13 * u) ^ 2 := pow_le_pow_left₀ hE0 hMulIdentity_227 2
  nlinarith

theorem powLtOne {G u Λ B₁ B₂ : ℝ} (hG : 100 ≤ G) (hu0 : 0 < u) (hu1 : u ≤ 1) (huG : 1 ≤ u * G)
    (hΛ : G ^ 13 ≤ Λ) (hB₁ : B₁ ≤ G ^ 2) (hB₂ : B₂ ≤ G ^ 2) :
    1 / 2 + (B₁ + B₂ + 2000 * (G ^ 2 + 2 * u) * (2 * (G ^ 2 + 2 * u) / u)) /
      (u ^ 2 / (8 * (G ^ 2 + 2 * u)) * Λ) < 1 := by
  set S := G ^ 2 + 2 * u with hSdef
  have hG2Impl : (10000 : ℝ) ≤ G ^ 2 := by nlinarith
  have hS1 : G ^ 2 ≤ S := by rw [hSdef]; linarith
  have frameInProof_2 : S ≤ 3 * G ^ 2 := by rw [hSdef]; linarith
  have hS0 : 0 < S := by linarith
  have hG0Impl : 0 < G := by linarith
  have hinv : 1 / u ≤ G := by rw [div_le_iff₀ hu0]; linarith
  have hnum : B₁ + B₂ + 2000 * S * (2 * S / u) ≤ 2 * G ^ 2 + 4000 * S ^ 2 * G := by
    have e : 2000 * S * (2 * S / u) = 4000 * S ^ 2 * (1 / u) := by field_simp; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hinv (by positivity : (0 : ℝ) ≤ 4000 * S ^ 2)
    linarith
  have hSqImpl : S ^ 2 ≤ 9 * G ^ 4 := by nlinarith
  have hDerivationEqAeval : 2 * G ^ 2 + 4000 * S ^ 2 * G ≤ 36002 * G ^ 5 := by
    have h1 : 4000 * S ^ 2 * G ≤ 36000 * G ^ 5 := by nlinarith
    have h2 : 2 * G ^ 2 ≤ 2 * G ^ 5 := by
      have : G ^ 2 ≤ G ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    linarith
  have hu2 : 1 ≤ u ^ 2 * G ^ 2 := by nlinarith
  have hValueNonneg_23 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hden : 0 < u ^ 2 / (8 * S) * Λ := by positivity
  have subgroupInProof_13 : (100000000 : ℝ) ≤ G ^ 4 := by nlinarith
  have hkeyImpl : 16 * S * (36002 * G ^ 5) * G ^ 2 < Λ := by
    have h1 : 16 * S * (36002 * G ^ 5) * G ^ 2 ≤ 16 * (3 * G ^ 2) * (36002 * G ^ 5) * G ^ 2 := by
      have : 0 ≤ (36002 * G ^ 5) * G ^ 2 := by positivity
      nlinarith
    have h2 : 16 * (3 * G ^ 2) * (36002 * G ^ 5) * G ^ 2 = 1728096 * G ^ 9 := by ring
    have h3 : 1728096 * G ^ 9 < G ^ 4 * G ^ 9 := by
      have : 0 < G ^ 9 := by positivity
      nlinarith
    have h4 : G ^ 4 * G ^ 9 = G ^ 13 := by ring
    linarith
  have hValuationIdentity : (B₁ + B₂ + 2000 * S * (2 * S / u)) / (u ^ 2 / (8 * S) * Λ) < 1 / 2 := by
    rw [div_lt_iff₀ hden]
    have hN : B₁ + B₂ + 2000 * S * (2 * S / u) ≤ 36002 * G ^ 5 := hnum.trans hDerivationEqAeval
    have inlInr : 0 ≤ 36002 * G ^ 5 := by positivity
    have hlowImpl : Λ ≤ u ^ 2 * G ^ 2 * Λ := by nlinarith
    have e : 1 / 2 * (u ^ 2 / (8 * S) * Λ) = u ^ 2 * Λ / (16 * S) := by field_simp; ring
    rw [e, lt_div_iff₀ (by positivity : (0 : ℝ) < 16 * S)]
    have h5 : 16 * S * (36002 * G ^ 5) * G ^ 2 < u ^ 2 * G ^ 2 * Λ := lt_of_lt_of_le hkeyImpl hlowImpl
    have h6Impl : (B₁ + B₂ + 2000 * S * (2 * S / u)) * (16 * S) ≤ 36002 * G ^ 5 * (16 * S) :=
      mul_le_mul_of_nonneg_right hN (by positivity)
    have h7 : 36002 * G ^ 5 * (16 * S) * G ^ 2 < u ^ 2 * Λ * G ^ 2 := by linarith
    have hPowEqPowLePowLeft_2 : 0 < G ^ 2 := by positivity
    have h8Impl := lt_of_mul_lt_mul_right h7 hPowEqPowLePowLeft_2.le
    linarith
  linarith

end ArtinLSeries.Filter.InvLeIffOneLeMulLtOfMulLtMulRightTheory

namespace ArtinLSeries.Filter

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones

theorem neZeroLeSc_4 (hH : NeZeroMeasurableConditionCondition) : ∃ C c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), padicAlgCl c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl hMap : ℕ),
      PairFilterLogUpdateCommData C c sc g ε Θ r κ m N ϖ i₀ kl hMap →
    ∀ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ sc' : UltrafilterTendstoAtTopRepData, padicAlgCl c sc' g → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → sc'.n = m →
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], UnivFilterCondition_2 ((g.β * sc.T) ^ c) Q' →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ K : ∀ i, w.AtTopMeasureCondition sc' (Q' i) (Cone.coneInProof_2 sc'.n ((iocExp g i₀ kl hMap).indicator fun _ => (1 : ℝ≥0))),
    ∀ J' : ∀ α : matrixInProof_2 κ m, w.AtTopMeasureCondition sc (Q' α.2) (icoIndicator_2 g i₀ kl hMap α),
    ∀ B : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q', IsUniformLocal B →
      5 * κ * (subringInProof_13 m : ℝ) * (gam - ε / 2) - 1 ≤
        conePairing ((famInProof_10 (κ := κ) ϖ R' K).Y B) ((FamImpl.productSubmodules fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y B) := by
  obtain ⟨MatrixConditionCondition, caImpl, ha⟩ := RLeScTheory.neZeroLeSc hH
  obtain ⟨affineHeightIdeal, cp, hp⟩ := RLeScTheory.neZeroLeSc_6 hH
  obtain ⟨cs, hs⟩ := powBoundInProof_253 (MatrixConditionCondition + 2) 0
  refine ⟨MatrixConditionCondition + affineHeightIdeal, caImpl + cp + cs + 416, ?_⟩
  intro w sc g hE ε Θ r κ m N inlInr ϖ i₀ kl hMap hS R' hPowEqLeCeil hHRIdentity sc' hEImpl hω hT hG hn Q' hPolynomialIdentity_5 dirInProof_10 inlInrSc K J' B hB
  have logInProof_149 := hE.oneLeMul
  have hfaImpl : UnivFilterCondition_2 ((g.β * sc.T) ^ caImpl) Q' := dirInProof_10.mono (pow_le_pow_right₀ logInProof_149 (by omega))
  have hfp : UnivFilterCondition_2 ((g.β * sc.T) ^ cp) Q' := dirInProof_10.mono (pow_le_pow_right₀ logInProof_149 (by omega))
  obtain ⟨⟨R₁, B₁, e₁, hx, hR₁, hB₁, he₁⟩, ⟨R₂, B₂, e₂, hy, hR₂, hB₂, he₂⟩, hnx, hny⟩ :=
    ha w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl hMap (hS.mono (by omega) (by omega)) R' hPowEqLeCeil hHRIdentity sc'
      (hEImpl.mono (by omega)) hω hT hG hn Q' hfaImpl inlInrSc K J' B hB
  have hM := hp w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl hMap (hS.mono (by omega) (by omega)) R' hPowEqLeCeil hHRIdentity
    sc' (hEImpl.mono (by omega)) hω hT hG hn Q' hfp inlInrSc K J' B hB
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hScEqLeTrans : (100 : ℝ) ≤ sc.G := hTBound_2.trans sc.maxBound
  have hu0 : 0 < ResidueFamilyEstimates.oneInProof sc 5 := by unfold ResidueFamilyEstimates.oneInProof; exact Real.rpow_pos_of_pos (by linarith) _
  have hu1 := oneBound_59 sc 5
  have hBijectiveKerEqSpanEq : ResidueFamilyEstimates.oneInProof sc 4 ≤ ResidueFamilyEstimates.oneInProof sc 5 := analyticAtBound sc 4
  have logNumberField_3 : sc.T⁻¹ ≤ ResidueFamilyEstimates.oneInProof sc 5 := by
    have h := Real.rpow_le_rpow_of_exponent_le (x := sc.T) (by linarith) (show (-1 : ℝ) ≤ -((1 / 3 : ℝ) ^ 5) by norm_num)
    rw [Real.rpow_neg_one] at h
    unfold ResidueFamilyEstimates.oneInProof
    exact h
  have huG : 1 ≤ ResidueFamilyEstimates.oneInProof sc 5 * sc.G := by
    have h1 : 1 ≤ ResidueFamilyEstimates.oneInProof sc 5 * sc.T := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)] at logNumberField_3
      linarith [mul_comm sc.T (ResidueFamilyEstimates.oneInProof sc 5)]
    have h2 : ResidueFamilyEstimates.oneInProof sc 5 * sc.T ≤ ResidueFamilyEstimates.oneInProof sc 5 * sc.G := mul_le_mul_of_nonneg_left sc.maxBound hu0.le
    linarith
  have hΛ : (sc.G ^ 32) ^ 13 ≤ sc.ω.Λ := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ (by linarith) (by omega)).trans hE.hPowBound
  have hPowEqLeSelfPow_16 : sc.G ≤ sc.G ^ 32 := le_self_pow₀ (by linarith) (by norm_num)
  have hPowIdentity_930 : (100 : ℝ) ≤ sc.G ^ 32 := hScEqLeTrans.trans hPowEqLeSelfPow_16
  have hPowEqMulLeMulOfNonnegLeft_19 : 1 ≤ ResidueFamilyEstimates.oneInProof sc 5 * sc.G ^ 32 := huG.trans (mul_le_mul_of_nonneg_left hPowEqLeSelfPow_16 hu0.le)
  have hR₁' : R₁ ≤ (sc.G ^ 32) ^ 2 := by rw [← pow_mul]; exact hR₁
  have hR₂' : R₂ ≤ (sc.G ^ 32) ^ 2 := by rw [← pow_mul]; exact hR₂.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hPowEqPowMul_9 : B₁ ≤ (sc.G ^ 32) ^ 2 := by rw [← pow_mul]; exact hB₁
  have hPowEqPowMul_8 : B₂ ≤ (sc.G ^ 32) ^ 2 := by rw [← pow_mul]; exact hB₂.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith [hS.leTransLe]
  have hsmImpl := hs sc Θ hS.leTransLe (le_trans (pow_le_pow_right₀ hOneStrictBound_2 (by omega)) hS.hPowBound_7)
  have hP1 : (1 : ℝ) ≤ Θ ^ MatrixConditionCondition := one_le_pow₀ hOneStrictBound_2
  have huP : ResidueFamilyEstimates.oneInProof sc 5 * (Θ ^ MatrixConditionCondition * Θ ^ 2) ≤ 1 := by
    rw [← pow_add]
    have : 0 ≤ Θ ^ (MatrixConditionCondition + 2) := by positivity
    simp only [pow_zero] at hsmImpl
    nlinarith
  have hLeTransIdentity_2 : 0 ≤ e₁ := by obtain ⟨z, -, hz⟩ := hx; exact dist_nonneg.trans hz
  have hMulPosIdentity : 0 ≤ e₂ := by obtain ⟨z, -, hz⟩ := hy; exact dist_nonneg.trans hz
  have hS0 : 0 < (sc.G ^ 32) ^ 2 + 2 * ResidueFamilyEstimates.oneInProof sc 5 := by positivity
  have hK : 0 < ResidueFamilyEstimates.oneInProof sc 5 ^ 2 / (8 * ((sc.G ^ 32) ^ 2 + 2 * ResidueFamilyEstimates.oneInProof sc 5)) := by positivity
  have hD := ArtinLSeries.BoxTileEstimates.LeMinLeSqrtOfSqLeTheory.powLeMatrix_13 w hx hy hu0 (by linarith : R₁ + 2 * ResidueFamilyEstimates.oneInProof sc 5 ≤ (sc.G ^ 32) ^ 2 + 2 * ResidueFamilyEstimates.oneInProof sc 5)
    (by linarith : R₂ + 2 * ResidueFamilyEstimates.oneInProof sc 5 ≤ (sc.G ^ 32) ^ 2 + 2 * ResidueFamilyEstimates.oneInProof sc 5) hK sc.ω hM (by norm_num)
    (InvLeIffOneLeMulLtOfMulLtMulRightTheory.powLtOne hPowIdentity_930 hu0 hu1 hPowEqMulLeMulOfNonnegLeft_19 hΛ hPowEqPowMul_9 hPowEqPowMul_8)
  have hL := InvLeIffOneLeMulLtOfMulLtMulRightTheory.powBoundInProof_1254 hS.leTransLe hP1 hu0 huP hLeTransIdentity_2 (he₁.trans hBijectiveKerEqSpanEq) hMulPosIdentity (he₂.trans hBijectiveKerEqSpanEq)
    (valueNonneg _) hnx (valueNonneg _) hny hS0
  linarith

end ArtinLSeries.Filter
