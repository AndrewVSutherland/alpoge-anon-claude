module

public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.RampProfiles.Quantitative
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition2
public import P.ResidueBoxProfiles.RationalPointProperty.Chart
import P.ResidueBoxFamilies.RampProfiles.SubmoduleLeSqrt
import P.ResidueBoxFamilies.RampProfiles.NormLeEval
import P.ResidueBoxFamilies.RationalPointProperty.SubmoduleLeAdd
import P.ResidueBoxProfiles.RationalPointProperty.CoeffConditionGtCard2
import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.PowLeRpowNatCastTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition ArtinLSeries.Filter ArtinLSeries.CoefficientNets ArtinLSeries.ProjectiveLineCones

open Classical

namespace ChooseLePowDivHrowsTheory

theorem sqrtBound_4 {padicIntDistinct MapMulMapPCondition elimIdentity_3 ϖ unpairPair t : ℝ} (algebraMapInProof_149 : padicIntDistinct ≤ 4) (hEvalGt : 0 ≤ MapMulMapPCondition) (hoe : 0 ≤ elimIdentity_3) (hϖ : 1 ≤ ϖ) (ht : t ≤ 1)
    (hc : ϖ * (4 * MapMulMapPCondition + 4 * elimIdentity_3 + 2) + 4 ≤ unpairPair) : padicIntDistinct * MapMulMapPCondition + t ≤ unpairPair / ϖ := by
  rw [le_div_iff₀ (by linarith)]
  have h1 : padicIntDistinct * MapMulMapPCondition ≤ 4 * MapMulMapPCondition := mul_le_mul_of_nonneg_right algebraMapInProof_149 hEvalGt
  have h2 : padicIntDistinct * MapMulMapPCondition + t ≤ 4 * MapMulMapPCondition + 4 * elimIdentity_3 + 2 := by linarith
  have h3 : (padicIntDistinct * MapMulMapPCondition + t) * ϖ ≤ (4 * MapMulMapPCondition + 4 * elimIdentity_3 + 2) * ϖ := mul_le_mul_of_nonneg_right h2 (by linarith)
  nlinarith

theorem logLeMax {padicIntDistinct o r T : ℝ} (algebraMapInProof_149 : padicIntDistinct ≤ 4) (ho : 0 ≤ o) (hr : 1 ≤ r) (hT : 1 ≤ T)
    (realInProof_70 : 17 * (r + 1) ^ 2 ≤ T ^ (1 / 10 : ℝ)) :
    padicIntDistinct * ((r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹) + T⁻¹ ≤ 1000 * r ^ 2 * o + T ^ (-(9 / 10 : ℝ)) := by
  have hT0Impl : 0 < T := by linarith
  have ha : 0 < T⁻¹ := inv_pos.2 hT0Impl
  have e : T ^ (-(9 / 10 : ℝ)) = T ^ (1 / 10 : ℝ) * T⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hT0Impl]
    norm_num
  have hX : 0 ≤ (r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹ := by positivity
  have h1 : padicIntDistinct * ((r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹) ≤
      4 * ((r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹) := mul_le_mul_of_nonneg_right algebraMapInProof_149 hX
  have h2 : 4 * (r + 1) ^ 2 * o ≤ 1000 * r ^ 2 * o :=
    mul_le_mul_of_nonneg_right (by nlinarith) ho
  have h3 : (4 * (r + 1) ^ 2 + 4 * (2 * r + r + 3) + 1) * T⁻¹ ≤ 17 * (r + 1) ^ 2 * T⁻¹ :=
    mul_le_mul_of_nonneg_right (by nlinarith) ha.le
  have h4 : 17 * (r + 1) ^ 2 * T⁻¹ ≤ T ^ (1 / 10 : ℝ) * T⁻¹ := mul_le_mul_of_nonneg_right realInProof_70 ha.le
  rw [e]
  nlinarith [h1, h2, h3, h4]

end ChooseLePowDivHrowsTheory

theorem logLeSqrt_2 : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C → ∀ ce : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (unpairPair : ℕ) (D R o ε U δ : ℝ),
    RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c B x sc h → PowLeNamesEtaBoxData c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → ExpCondition_2 η m g → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ unpairPair →
    (unpairPair : ℝ) ≤ 2 / 5 * h * Θ ^ C → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o →
    o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → U ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ S : NeZeroMvPolynomialMatrixBoxData w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ, ∀ v : SpecAlgebraicClosureCarrier,
      CoeffCondition_3 (FamImpl.smul (padicIntDistinct v) (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : σ₀ × Fin (r + 1) => q') v 0 (famBox_5 r S.st.y)))
        (unpairPair / (2 / 5 * h)) (C₀ * r ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) := by
  refine ⟨1000, by norm_num, fun C hC ce => ⟨10000 * (⌈1000 * (C / 1000)⌉₊ + 1), fun c hc => ?_⟩⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ unpairPair D R o ε U δ hSet stepsInProof hr1 hrm hmn integralNormalizationInProof hq hlq sqrtInProof_23 unpairPair_7
    hD0 hD1 hR1 hNeInProof hONonneg_2 hPrimrecSuccIdentity hδ hU S v
  have sizesInProof_6 : 1 ≤ C / 1000 := by rw [le_div_iff₀ (by norm_num)]; linarith
  have hMaxEqLeMaxRight_11 : 1000 * (C / 1000) = C := by ring
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith [stepsInProof.ge]
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hPowBound_3 : Θ ^ (10000 * (⌈1000 * (C / 1000)⌉₊ + 1)) ≤ sc.T :=
    (pow_le_pow_right₀ hOneStrictBound_2 hc).trans stepsInProof.pow_le
  have intermediateFieldInProof_131 : sc.T ^ (10000 * (⌈1000 * (C / 1000)⌉₊ + 1)) ≤ h :=
    (pow_le_pow_right₀ coefficientNormInProof hc).trans hSet.hPowLeH
  have hh1Impl : 1 ≤ h := le_trans (one_le_pow₀ coefficientNormInProof) hSet.hPowLeH
  have hMulEqOneLeMulOfOneLeOfOneLe : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hh1Impl coefficientNormInProof
  have hΛ : (h * sc.T) ^ (10000 * (⌈1000 * (C / 1000)⌉₊ + 1)) ≤ sc.ω.Λ :=
    (pow_le_pow_right₀ hMulEqOneLeMulOfOneLeOfOneLe hc).trans hSet.hPowBound
  have hValuationGt : (1 : ℝ) ≤ Fintype.card σ₀ := by exact_mod_cast Fintype.card_pos
  have hrM : (r : ℝ) + 1 ≤ Fintype.card (σ₀ × Fin (r + 1)) := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; nlinarith
  have hLogLePow_13 : sc.T ^ 10 ≤ (q : ℝ) := by
    refine le_trans ?_ hq
    have h1 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
    have h2 : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ r + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    have h4 : (0 : ℝ) ≤ sc.T ^ 10 := by positivity
    calc sc.T ^ 10 = 1 * 1 * 1 * sc.T ^ 10 := by ring
      _ ≤ (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := by gcongr
  have hL1Impl : 1 ≤ Real.log q := by
    have hMulBound_26 : sc.T ≤ sc.T ^ 10 := le_self_pow₀ (by linarith [sc.tEqLeSelfPowLe]) (by norm_num)
    have hq3 : Real.exp 1 ≤ (q : ℝ) := by linarith [Real.exp_one_lt_d9, sc.tEqLeSelfPowLe]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log q := Real.log_le_log (Real.exp_pos 1) hq3
  have realInProof_32 : 0 ≤ submoduleInProof_46 S.st.y := by
    unfold submoduleInProof_46; split_ifs
    exacts [dist_nonneg, le_rfl]
  have onePoint_30 := DiteEqRightIffIsRatTheory.submoduleLeAdd_2 (by linarith) hONonneg_2 S.st.rat
  have hch : (((r + 1).choose 2 : ℕ) : ℝ) ≤ ((r : ℝ) + 1) ^ 2 := by
    have h1 : (((r + 1).choose 2 : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ 2 / ((Nat.factorial 2 : ℕ) : ℝ) :=
      Nat.choose_le_pow_div 2 (r + 1)
    have h2 : ((r + 1 : ℕ) : ℝ) ^ 2 / ((Nat.factorial 2 : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ 2 :=
      div_le_self (by positivity) (by norm_num [Nat.factorial])
    push_cast at h1 h2
    linarith
  have N := LeOfPowLePowLeftSqrtTheory.normLeEval (C / 1000) sc.T h Θ sc.ω.Λ r (Fintype.card (σ₀ × Fin (r + 1))) (Real.log q) R D o unpairPair
    (submoduleInProof_46 S.st.y) (((r + 1).choose 2 : ℕ) : ℝ) sizesInProof_6 sc.tEqLeSelfPowLe stepsInProof.ge hPowBound_3 intermediateFieldInProof_131 hΛ stepsInProof.hT
    (by exact_mod_cast hr1) hrM stepsInProof.names hL1Impl hlq (by rw [hMaxEqLeMaxRight_11]; exact sqrtInProof_23) (by rw [hMaxEqLeMaxRight_11]; exact unpairPair_7)
    hD0 hD1 hR1 hONonneg_2 hPrimrecSuccIdentity realInProof_32 onePoint_30 (by positivity) hch
  dsimp only at N
  obtain ⟨⟨listHeightLog, hSBound_3, hPowLeT_3, hTS, hderivPowAt, hδ1, hδ2, hwit⟩, ⟨hLogLeR, hDerivativeEqPos⟩, ⟨hExpIdentity_45, hσ1, cardInProof_130, quotientAddGroup, heR, hLeNatDegreeOfMemSuppIdentity⟩,
      ⟨hOneStrictBound_5, hIdealMembershipEqRpowNonneg, hElimIdentityEqBy, hERk, hc1, -, -⟩, -, -, ⟨-, hmSImpl, -, -⟩⟩ := N
  have hAddLeFoldl : ElimBoundHRData ((h * sc.T) ^ 3) sc.T sc.T⁻¹ := ⟨hSBound_3, hPowLeT_3, hTS, hderivPowAt, hδ1, hδ2, ⟨sc.ω, hwit⟩⟩
  have hrows := SumRangeIdChooseTwoRightTheory.rationalPointLog_2 hAddLeFoldl hr1 (y := S.st.y) (by linarith) hD0 hONonneg_2 hLogLeR hDerivativeEqPos S.st.rat
  have hHImpl : Real.log (∏ _α : σ₀ × Fin (r + 1), (q : ℝ)) ≤
      (Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) + 1) ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]; exact quotientAddGroup
  have hNormLeX := ArtinLSeries.ShiftedCoefficientFamilies.logLeSqrt (q := fun _ : σ₀ × Fin (r + 1) => q) (q' := fun _ : σ₀ × Fin (r + 1) => q')
    hAddLeFoldl v 0 (by rw [NNReal.coe_zero, add_zero]; exact hExpIdentity_45) hσ1 cardInProof_130 hHImpl
    (by rw [NNReal.coe_zero, add_zero]; exact heR) hLeNatDegreeOfMemSuppIdentity hrows
  simp only [NNReal.coe_zero, add_zero] at hNormLeX
  have algebraMapInProof_149 : ((ArtinLSeries.Filter.padicIntDistinct v : ℝ≥0) : ℝ) ≤ 4 := by
    cases v <;> simp [ArtinLSeries.Filter.padicIntDistinct] <;> norm_num
  have hsmImpl := rationalPointSmul hAddLeFoldl (ArtinLSeries.Filter.padicIntDistinct v) (by linarith) heR hLeNatDegreeOfMemSuppIdentity hNormLeX
  have hPowEqPowLePowLeft_7 : (17 : ℝ) ^ (1000 : ℕ) ≤ sc.T := by
    have hLeTransIdentity_18 : 1000 ≤ c := by
      have : 10000 ≤ 10000 * (⌈1000 * (C / 1000)⌉₊ + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      omega
    calc (17 : ℝ) ^ (1000 : ℕ) ≤ 100 ^ (1000 : ℕ) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ ≤ Θ ^ (1000 : ℕ) := pow_le_pow_left₀ (by norm_num) stepsInProof.ge _
      _ ≤ Θ ^ c := pow_le_pow_right₀ hOneStrictBound_2 hLeTransIdentity_18
      _ ≤ sc.T := stepsInProof.pow_le
  have depInProof_132 : (17 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    calc (17 : ℝ) = ((17 : ℝ) ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) hPowEqPowLePowLeft_7 (by norm_num)
  have hM0Impl : (0 : ℝ) ≤ Fintype.card (σ₀ × Fin (r + 1)) := Nat.cast_nonneg _
  have hr' : (r : ℝ) + 1 ≤ sc.T ^ (1 / 1000 : ℝ) :=
    hrM.trans ((le_mul_of_one_le_right hM0Impl hL1Impl).trans hmSImpl)
  have hp : sc.T ^ (1 / 1000 : ℝ) * (sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ)) ≤ sc.T ^ (1 / 10 : ℝ) := by
    have hT0Impl : 0 < sc.T := lt_of_lt_of_le one_pos coefficientNormInProof
    rw [← Real.rpow_add hT0Impl, ← Real.rpow_add hT0Impl]
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have realInProof_70 : 17 * ((r : ℝ) + 1) ^ 2 ≤ sc.T ^ (1 / 10 : ℝ) := by
    have hr0 : (0 : ℝ) ≤ (r : ℝ) + 1 := by positivity
    calc 17 * ((r : ℝ) + 1) ^ 2 = 17 * (((r : ℝ) + 1) * ((r : ℝ) + 1)) := by ring
      _ ≤ sc.T ^ (1 / 1000 : ℝ) * (sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ)) := by gcongr
      _ ≤ _ := hp
  refine coeffCondition_7 (rationalPoint hsmImpl ?_ le_rfl ?_)
  · exact ChooseLePowDivHrowsTheory.sqrtBound_4 algebraMapInProof_149 hIdealMembershipEqRpowNonneg hElimIdentityEqBy hOneStrictBound_5 hδ2 hc1
  · exact ChooseLePowDivHrowsTheory.logLeMax algebraMapInProof_149 hONonneg_2 (by exact_mod_cast hr1) coefficientNormInProof realInProof_70

end ArtinLSeries.RampProfiles.PowLeRpowNatCastTheory
