module

public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.RampProfiles.Quantitative
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition
public import P.ResidueBoxFamilies.RampProfiles.SubmoduleLeSqrt
public import P.RationalPointApproximation.StepIntegrals.UnpairPairLeAevalMembership
public import P.ResidueBoxFamilies.RationalPointProperty.SubmoduleLeAdd
public import P.ResidueBoxProfiles.RationalPointProperty.SubmoduleIdentity
public import P.ResidueBoxFamilies.RampProfiles.NormLeEval
public import P.ResidueBoxProfiles.RationalPointProperty.Chart
public import P.ResidueBoxFamilies.RationalPointProperty.ZModGtRestrict

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition

open Classical

theorem logLeSqrt (hH : NeZeroMeasurableConditionCondition) : ∃ (naturalInProof_34 : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ c : ℕ,
    ∀ (Θ B x : ℝ) (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (unpairPair : ℕ) (D R o ε U δ : ℝ),
    RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c B x sc h → PowLeNamesEtaBoxData c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → ExpCondition_2 η m g → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ unpairPair →
    (unpairPair : ℝ) ≤ 2 / 5 * h * Θ ^ C →
    0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → U ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ S : NeZeroMvPolynomialMatrixBoxData w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
      RationalPointInProof (famBox_10 r S.st.y q' (Real.toNNReal (2 / 5 * h)) unpairPair) (unpairPair / (2 / 5 * h) + 2)
              ((10 * r : ℝ)⁻¹ * (10 * (r + 1).choose 2 * D + C * (2 / 5 * h) * r ^ 3 * (submoduleInProof_46 S.st.y + 1) ^ 2) +
                sc.T ^ c)
              (C * r ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) ∧
        CoeffCondition_3 (famBox_10 r S.st.y q' (Real.toNNReal (2 / 5 * h)) unpairPair) (unpairPair / (2 / 5 * h) + 2) (C * r ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) ∧
        submoduleInProof_46 (famBox_10 r S.st.y q' (Real.toNNReal (2 / 5 * h)) unpairPair) ≤ C * Real.sqrt r * (submoduleInProof_46 S.st.y + 1) ∧
        distLeAdd (famBox_10 r S.st.y q' (Real.toNNReal (2 / 5 * h)) unpairPair) (sc.T ^ (1 / 1000 : ℝ)) 100 (C / sc.T) := by
  obtain ⟨C₀, hC₀, hInjBound⟩ := HsoneDivLtDivOfPosRightTheory.unpairPairLeAevalMembership
  refine ⟨0, 1000 * C₀, by linarith, fun ce _ => ⟨10000 * (⌈1000 * C₀⌉₊ + 1), ?_⟩⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ unpairPair D R o ε U δ hSet stepsInProof hr1 hrm hmn integralNormalizationInProof hq hlq sqrtInProof_23 unpairPair_7
    hD0 hD1 hR1 hNeInProof hONonneg_2 hPrimrecSuccIdentity hδ hU S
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
    have coefficientNormInProof : sc.T ≤ sc.T ^ 10 := le_self_pow₀ (by linarith [sc.tEqLeSelfPowLe]) (by norm_num)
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
  have N := LeOfPowLePowLeftSqrtTheory.normLeEval C₀ sc.T h Θ sc.ω.Λ r (Fintype.card (σ₀ × Fin (r + 1))) (Real.log q) R D o unpairPair
    (submoduleInProof_46 S.st.y) (((r + 1).choose 2 : ℕ) : ℝ) hC₀ sc.tEqLeSelfPowLe stepsInProof.ge stepsInProof.pow_le hSet.hPowLeH hSet.hPowBound stepsInProof.hT
    (by exact_mod_cast hr1) hrM stepsInProof.names hL1Impl hlq sqrtInProof_23 unpairPair_7 hD0 hD1 hR1 hONonneg_2 hPrimrecSuccIdentity realInProof_32 onePoint_30 (by positivity) hch
  dsimp only at N
  obtain ⟨⟨listHeightLog, hSBound_3, hPowLeT_3, hTS, hderivPowAt, hδ1, hδ2, hwit⟩, ⟨hLogLeR, hDerivativeEqPos⟩, ⟨hExpIdentity_45, hσ1, cardInProof_130, quotientAddGroup, heR, hLeNatDegreeOfMemSuppIdentity⟩,
      ⟨hOneStrictBound_5, hIdealMembershipEqRpowNonneg, hElimIdentityEqBy, hERk, hc1, hc2Impl, hc3⟩, ⟨hs1, hs2Impl, hEquivIdentity⟩, ⟨hfR, hfDImpl, hfo⟩, ⟨hfnImpl, hmSImpl, hValuationSubring, hme⟩⟩ := N
  have hAddLeFoldl : ElimBoundHRData ((h * sc.T) ^ 3) sc.T sc.T⁻¹ := ⟨hSBound_3, hPowLeT_3, hTS, hderivPowAt, hδ1, hδ2, ⟨sc.ω, hwit⟩⟩
  have hrows := SumRangeIdChooseTwoRightTheory.rationalPointLog_2 hAddLeFoldl hr1 (y := S.st.y) (by linarith) hD0 hONonneg_2 hLogLeR hDerivativeEqPos S.st.rat
  set ϖ : ℝ≥0 := Real.toNNReal (2 / 5 * h) with periodPair_41
  have hϖ : (ϖ : ℝ) = 2 / 5 * h := Real.coe_toNNReal _ (by linarith)
  have hHImpl : Real.log (∏ _α : σ₀ × Fin (r + 1), (q : ℝ)) ≤
      (Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) + 1) ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]; exact quotientAddGroup
  have hNormLeX : ∀ v : Option ℤ, RationalPointInProof (ArtinLSeries.ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : σ₀ × Fin (r + 1) => q') v 0 (famBox_5 r S.st.y))
      (((r : ℝ) + 1) ^ 2 * (R + sc.T⁻¹) + 20 * ((r : ℝ) + 1) *
          (Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) + 1) *
          (1 + Real.log ((Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) + 1) / sc.T⁻¹)) + r + 2)
      ((((r + 1).choose 2 : ℕ) : ℝ) * D + ((r : ℝ) + 1) ^ 2 * sc.T ^ 6 * Real.log ((h * sc.T) ^ 3) +
        ((r : ℝ) + 2) * sc.T ^ 6 * Real.log ((h * sc.T) ^ 3))
      (((r : ℝ) + 1) ^ 2 * (o + sc.T⁻¹) + (2 * (r : ℝ) + r + 3) * sc.T⁻¹) := by
    intro v
    have := ArtinLSeries.ShiftedCoefficientFamilies.logLeSqrt (q := fun _ : σ₀ × Fin (r + 1) => q) (q' := fun _ : σ₀ × Fin (r + 1) => q') hAddLeFoldl v 0 (by rw [NNReal.coe_zero, add_zero]; exact hExpIdentity_45) hσ1 cardInProof_130 hHImpl
      (by rw [NNReal.coe_zero, add_zero]; exact heR) hLeNatDegreeOfMemSuppIdentity hrows
    simpa only [NNReal.coe_zero, add_zero] using this
  have hsum : ∀ E : ℝ, ∑ i, ((ArtinLSeries.Filter.padicIntDistinct (ArtinLSeries.Filter.artinLSeriesFilter_2 i) : ℝ≥0) : ℝ) * E = 10 * E := by
    intro E
    simp [Fin.sum_univ_three, ArtinLSeries.Filter.artinLSeriesFilter_2, ArtinLSeries.Filter.padicIntDistinct] <;> ring
  obtain ⟨hNNRealCoeLeCoe, hPowEqBy_217⟩ := hInjBound w hAddLeFoldl ϖ (by rw [← NNReal.coe_le_coe, NNReal.coe_one, hϖ]; exact hOneStrictBound_5) unpairPair
    (fun v => ArtinLSeries.ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : σ₀ × Fin (r + 1) => q') v 0 (famBox_5 r S.st.y))
    (fun _ => (((r + 1).choose 2 : ℕ) : ℝ) * D + ((r : ℝ) + 1) ^ 2 * sc.T ^ 6 * Real.log ((h * sc.T) ^ 3) +
        ((r : ℝ) + 2) * sc.T ^ 6 * Real.log ((h * sc.T) ^ 3))
    (ν := Real.sqrt ((r : ℝ) ^ 3) * submoduleInProof_46 S.st.y) hIdealMembershipEqRpowNonneg hElimIdentityEqBy (by positivity) (fun _ => hERk)
    (fun i => hNormLeX _)
    (fun i => (ArtinLSeries.ShiftedCoefficientFamilies.submoduleBound_13 (q := fun _ : σ₀ × Fin (r + 1) => q) (q' := fun _ : σ₀ × Fin (r + 1) => q') _ _ _).trans (SumRangeIdChooseTwoRightTheory.submoduleLeSqrt r _))
    (by rw [hϖ]; exact hc1) (by rw [hϖ]; exact hc2Impl) (by rw [hsum, hϖ]; exact hc3)
  rw [hsum, hϖ] at hNNRealCoeLeCoe
  have hcs : (((10 * r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (10 * (r : ℝ))⁻¹ := by push_cast; ring
  have hsmImpl := rationalPointSmul hAddLeFoldl (10 * r : ℝ≥0)⁻¹ (by rw [hcs]; exact hs1) hs2Impl hEquivIdentity hNNRealCoeLeCoe
  rw [hcs] at hsmImpl
  have hfin := rationalPoint hsmImpl hfR hfDImpl hfo
  refine ⟨hfin, fun X hX => ?_, ?_, ?_⟩
  · obtain ⟨u, hu, hd⟩ := hfin X hX
    exact ⟨u, hu.range, hd⟩
  · show submoduleInProof_46 (FamImpl.smul (10 * r : ℝ≥0)⁻¹ (ArtinLSeries.Filter.famInProof_3 ϖ unpairPair _)) ≤ _
    rw [SmulBigOperatorsTheory.submoduleIdentity_65, hcs]
    refine le_trans ?_ hfnImpl
    gcongr
  · have hS' : Real.log (∏ _α : σ₀ × Fin (r + 1), (q : ℝ)) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      rw [Finset.prod_const, Finset.card_univ, Real.log_pow]; exact hmSImpl
    have hw : ∀ i : Fin 3, distLeAdd (FamImpl.smul (ArtinLSeries.Filter.padicIntDistinct (ArtinLSeries.Filter.artinLSeriesFilter_2 i))
        (ArtinLSeries.ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : σ₀ × Fin (r + 1) => q') (ArtinLSeries.Filter.artinLSeriesFilter_2 i) 0 (famBox_5 r S.st.y)))
        (sc.T ^ (1 / 1000 : ℝ)) (8 * r) 0 := by
      intro i
      refine hXValueNonneg (smulInProof _ (ArtinLSeries.ShiftedCoefficientFamilies.evalIdentity_53 (q := fun _ : σ₀ × Fin (r + 1) => q) (q' := fun _ : σ₀ × Fin (r + 1) => q') (ArtinLSeries.Filter.artinLSeriesFilter_2 i) 0 _ hS')) ?_ (by simp)
      have algebraMapInProof_149 : ((ArtinLSeries.Filter.padicIntDistinct (ArtinLSeries.Filter.artinLSeriesFilter_2 i) : ℝ≥0) : ℝ) ≤ 4 := by
        fin_cases i <;> simp [ArtinLSeries.Filter.artinLSeriesFilter_2, ArtinLSeries.Filter.padicIntDistinct] <;> norm_num
      have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      have h8Impl := mul_le_mul_of_nonneg_right algebraMapInProof_149 (by positivity : (0 : ℝ) ≤ 2 * r)
      rw [NNReal.coe_zero, add_zero]
      linarith
    have hptImpl : GcdCondition (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by norm_num, fun v => by simp⟩
    have hValueNeZero_16 : 0 < ϖ := by rw [← NNReal.coe_pos, hϖ]; linarith
    have hm := smulInProof (10 * r : ℝ≥0)⁻¹
      (smulInProof 3 (hXSub ArtinLSeries.Filter.injectiveInProof_2 hptImpl (by norm_num) hValueNeZero_16 unpairPair hw))
    refine hXValueNonneg hm ?_ ?_
    · rw [hcs]; push_cast; linarith [hValuationSubring]
    · rw [hcs, hϖ]; push_cast; linarith [hme]

end ArtinLSeries.RampProfiles
