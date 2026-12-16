module

public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.RampProfiles.Quantitative
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition2
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.RampProfiles.ExistsCardLog
public import P.ResidueBoxFamilies.RampProfiles.LogLePow4
public import P.ResidueBoxFamilies.RampProfiles.PowBound

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.InvAntiCeilLtAddOneTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition

open Classical

theorem logLeMax {r : ℕ} {C δ o Θ A s : ℝ} (h1r : 1 ≤ r) (hC0Impl : 1 ≤ C) (hValueNonneg : 0 ≤ δ) (hONonneg_2 : 0 ≤ o)
    (hLe_50 : 100 ≤ Θ) (hs : 0 ≤ s) :
    (10 * r : ℝ)⁻¹ * ((C * r * δ + C * r ^ 2 * o + Θ ^ (-(A + 1))) * s + 2 * (Θ ^ (-(A + 1)) * s)) + 2 * 0 ≤
      (C * δ + C * r ^ 2 * o + Θ ^ (-A)) * s := by
  have hFrameIdentity_4 : (0 : ℝ) < Θ := lt_of_lt_of_le (by norm_num) hLe_50
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast h1r
  have hA : Θ ^ (-(A + 1)) ≤ Θ ^ (-A) / 100 := by
    rw [show -(A + 1) = -A + -1 by ring, Real.rpow_add hFrameIdentity_4, Real.rpow_neg_one, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) hLe_50) (Real.rpow_pos_of_pos hFrameIdentity_4 _).le
  have hLamMembership : 0 ≤ Θ ^ (-(A + 1)) := (Real.rpow_pos_of_pos hFrameIdentity_4 _).le
  have hp : 0 ≤ Θ ^ (-A) := (Real.rpow_pos_of_pos hFrameIdentity_4 _).le
  have hLsb : 0 ≤ (10 * r : ℝ)⁻¹ := by positivity
  have hMulEqBy_215 : (10 * r : ℝ)⁻¹ ≤ 1 / 10 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by nlinarith)
  have key1Impl : (10 * r : ℝ)⁻¹ * (C * r * δ) ≤ C * δ := by
    have : (10 * r : ℝ)⁻¹ * (C * r * δ) = C * δ / 10 := by field_simp
    rw [this]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ C) hValueNonneg]
  have key2Impl : (10 * r : ℝ)⁻¹ * (C * r ^ 2 * o) ≤ C * r ^ 2 * o := by
    have hp2 : 0 ≤ C * r ^ 2 * o := by positivity
    nlinarith
  have hDistGtToNNReal_2 : (10 * r : ℝ)⁻¹ * (3 * Θ ^ (-(A + 1))) ≤ Θ ^ (-A) := by nlinarith
  have e1 : (10 * r : ℝ)⁻¹ * ((C * r * δ + C * r ^ 2 * o + Θ ^ (-(A + 1))) * s + 2 * (Θ ^ (-(A + 1)) * s)) +
      2 * 0 = ((10 * r : ℝ)⁻¹ * (C * r * δ) + (10 * r : ℝ)⁻¹ * (C * r ^ 2 * o) +
        (10 * r : ℝ)⁻¹ * (3 * Θ ^ (-(A + 1)))) * s := by ring
  rw [e1]
  exact mul_le_mul_of_nonneg_right (by linarith) hs

theorem logLePow_71 (hH : NeZeroMeasurableConditionCondition) (hT : ArtinLSeries.CoefficientNets.ArtinLSeriesCondition) : ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ C₀ : ℝ,
    ∀ C : ℝ, C₀ ≤ C → ∀ A : ℝ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (unpairPair : ℕ) (D R o ε U δ : ℝ),
    RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c B x sc h → PowLeNamesEtaBoxData c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → ExpCondition_2 η m g → 0 < η → η ≤ 1 / 10000 → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q' →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ unpairPair →
    (unpairPair : ℝ) ≤ 2 / 5 * h * Θ ^ C →
    0 ≤ ε → ε ≤ 1 → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ResidueFamilyEstimates.TendstoNhdsCondition sc →
    ∀ S : NeZeroMvPolynomialMatrixBoxData w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
    ∀ (Q₀ : ℕ) [NeZero Q₀], (q' : ℝ) * sc.T ^ 10 ≤ Q₀ → 3 * sc.n * Real.log sc.Y ≤ Real.log Q₀ →
      Real.log Q₀ ≤ U - C * sc.n - c * Real.log sc.T + 5 * Real.log sc.T →
    ∀ J₀ : ∀ α : σ₀ × Fin (r + 1), w.AtTopMeasureCondition sc Q₀ ((matrixInProof_103 r (g α.1) α.2).of_applyInProof h η),
      Le (zMod_2 (Q := fun _ : σ₀ × Fin (r + 1) => Q₀) (q := fun _ => q'))
        (FamImpl.productSubmodules fun α => (J₀ α).toNeZeroSubmoduleZModDigitsData.toFamImpl)
        (famBox_10 r S.st.y q' (Real.toNNReal (2 / 5 * h)) unpairPair)
        ((C * δ + C * r ^ 2 * o + Θ ^ (-A)) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by
  obtain ⟨k1InProof, hP0⟩ := PowLeHqTheory.existsCardLog_3 hH
  obtain ⟨k1InProof_2, hNatDegreeLeN⟩ := PowLeHqTheory.logLePow_84 hH hT
  obtain ⟨hPowBound_173, hId⟩ := PowLeHqTheory.powBoundInProof_374 hH hT
  refine ⟨max k1InProof (max k1InProof_2 hPowBound_173), fun ce hce => ?_⟩
  have hLeTransIdentity_38 : k1InProof ≤ ce := le_trans (le_max_left _ _) hce
  have hLeTransIdentity_41 : k1InProof_2 ≤ ce := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hce
  have hLeTransIdentity_79 : hPowBound_173 ≤ ce := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hce
  obtain ⟨C1, hP0⟩ := hP0 ce hLeTransIdentity_38
  obtain ⟨C2Impl, hNatDegreeLeN⟩ := hNatDegreeLeN ce hLeTransIdentity_41
  refine ⟨max C1 (max C2Impl 1), fun C hC A => ?_⟩
  have hcomapImpl : C1 ≤ C := le_trans (le_max_left _ _) hC
  have submoduleMatrix_8 : C2Impl ≤ C := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hC
  have hC0Impl : (1 : ℝ) ≤ C := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hC
  obtain ⟨c1, hP0⟩ := hP0 C hcomapImpl
  obtain ⟨c2, hNatDegreeLeN⟩ := hNatDegreeLeN C submoduleMatrix_8 (A + 1)
  obtain ⟨c3Impl, hId⟩ := hId ce hLeTransIdentity_79 (A + 1)
  refine ⟨max c1 (max c2 (max c3Impl 3000)), fun c hc => ?_⟩
  have hc1 : c1 ≤ c := le_trans (le_max_left _ _) hc
  have hc2Impl : c2 ≤ c := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hc
  have hc3 : c3Impl ≤ c := le_trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hc
  have hc4Impl : 3000 ≤ c := le_trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hc
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ unpairPair D R o ε U δ hSet stepsInProof h1r hrm hmn integralNormalizationInProof hValueNonneg_21 hOneBound_22 hMulEqLinearCombination hlq hq'
    sqrtInProof_23 unpairPair_7 hε0 hSubMemPow hD0 hD1 hR1 hNeInProof hONonneg_2 hPrimrecSuccIdentity hValueNonneg extInProof hU2Impl hByIdentity S Q₀ _ inrInProof_38 rpowPosOfPos rpowPosOfPos_3 J₀
  obtain ⟨Q₁, hRpowPosOfPos_2, hRpowPosOfPos, hRpowPosOfPos_4, hRpowPosOfPos_5, hRpowPosOfPos_6, hRpowPosOfPos_3, ⟨J⟩⟩ := hP0 c hc1 Θ B x w sc h η m r σ₀ g q q' U hSet
    stepsInProof h1r hrm hmn integralNormalizationInProof hlq hq' extInProof hU2Impl hByIdentity Q₀ inrInProof_38 rpowPosOfPos rpowPosOfPos_3
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < sc.T := lt_of_lt_of_le (by norm_num) sc.tEqLeSelfPowLe
  have hh1Impl : sc.T ≤ h := le_trans (le_self_pow₀ coefficientNormInProof (by omega)) hSet.hPowLeH
  have listHeightLog : 0 < h := lt_of_lt_of_le hT0Impl hh1Impl
  have hG1Impl : h ≤ sc.G := by
    have hhT : (1 : ℝ) ≤ h * sc.T := by nlinarith
    calc h ≤ h * sc.T := le_mul_of_one_le_right listHeightLog.le coefficientNormInProof
      _ ≤ (h * sc.T) ^ c := le_self_pow₀ hhT (by omega)
      _ ≤ sc.G := hSet.hPowBound_5
  have hG0Impl : 0 < sc.G := lt_of_lt_of_le listHeightLog hG1Impl
  set R' : ℕ := ⌈2 / 5 * h * sc.G ^ 2⌉₊ with resCoeff
  have hPowEqLeCeil : 2 / 5 * h * sc.G ^ 2 ≤ R' := Nat.le_ceil _
  have hHRIdentity : (R' : ℝ) ≤ sc.G ^ 4 := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 / 5 * h * sc.G ^ 2 by positivity)
    have hScEqLeTrans : (100 : ℝ) ≤ sc.G := le_trans sc.tEqLeSelfPowLe (hh1Impl.trans hG1Impl)
    have h2 : h * sc.G ^ 2 ≤ sc.G ^ 3 := by
      calc h * sc.G ^ 2 ≤ sc.G * sc.G ^ 2 := mul_le_mul_of_nonneg_right hG1Impl (by positivity)
        _ = sc.G ^ 3 := by ring
    have h3 : 2 * sc.G ^ 3 ≤ sc.G ^ 4 := by
      calc 2 * sc.G ^ 3 ≤ sc.G * sc.G ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = sc.G ^ 4 := by ring
    have h4 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ (by linarith)
    nlinarith
  have hPowIdentity_973 : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ Q₀ :=
    hq'.trans (le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ coefficientNormInProof)) inrInProof_38)
  have hle := hNatDegreeLeN c hc2Impl Θ B x w sc h η m r σ₀ g q q' unpairPair D R o ε U δ hSet stepsInProof h1r hrm hmn integralNormalizationInProof hValueNonneg_21 hOneBound_22 hMulEqLinearCombination hlq
    hq' sqrtInProof_23 unpairPair_7 hε0 hSubMemPow hD0 hD1 hR1 hNeInProof hONonneg_2 hPrimrecSuccIdentity hValueNonneg extInProof hU2Impl hByIdentity S Q₀ Q₁ inrInProof_38 hRpowPosOfPos hRpowPosOfPos_4 hRpowPosOfPos_5 hRpowPosOfPos_6
    hRpowPosOfPos_3 J R' hPowEqLeCeil hHRIdentity
  have valuationAlgebraMap_5 := hId c hc3 Θ B x w sc h η m r σ₀ g hSet stepsInProof h1r hrm hmn integralNormalizationInProof hByIdentity hNeInProof Q₁ Q₀ hRpowPosOfPos_4 hRpowPosOfPos_3
    hPowIdentity_973 J J₀ R' hPowEqLeCeil hHRIdentity
  have h1 := actInProof_3 hle valuationAlgebraMap_5
  have h2 := actSmul h1 (10 * r : ℝ≥0)⁻¹
  have hr0 : (10 * r : ℝ≥0) ≠ 0 := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast h1r
    positivity
  have h3 : CondSuccCondition (((FamImpl.productSubmodules fun α => (J₀ α).toNeZeroSubmoduleZModDigitsData.toFamImpl).smul (10 * r : ℝ≥0)).smul (10 * r : ℝ≥0)⁻¹)
      (FamImpl.productSubmodules fun α => (J₀ α).toNeZeroSubmoduleZModDigitsData.toFamImpl) 0 := by
    intro X hX
    show dist ((10 * r : ℝ≥0)⁻¹ • ((10 * r : ℝ≥0) • _)) _ ≤ 0
    rw [smul_smul, inv_mul_cancel₀ hr0, one_smul, dist_self]
  have h4 := actInProof_3 h2 h3
  refine actInProof h4 ?_
  have hinv : (((10 * r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (10 * r : ℝ)⁻¹ := by push_cast; ring
  rw [hinv]
  exact logLeMax h1r hC0Impl hValueNonneg hONonneg_2 stepsInProof.ge (Real.sqrt_nonneg _)

end ArtinLSeries.RampProfiles.InvAntiCeilLtAddOneTheory
