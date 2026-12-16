module

public import P.ResidueBoxFamilies.RampProfiles.LogIdentity
public import P.ResidueBoxFamilies.RampProfiles.LogIdentity2
public import P.ResidueBoxFamilies.RampProfiles.PowLeMax
public import P.ResidueBoxFamilies.RampProfiles.PowLeGam
public import P.ResidueBoxFamilies.RampProfiles.ALePow
public import P.ResidueBoxFamilies.RampProfiles.Matrix
public import P.ResidueBoxFamilies.RampProfiles.FamSmul
public import P.ResidueBoxFamilies.RampProfiles.LogLeSqrt2
public import P.ResidueBoxProfiles.RationalPointProperty.Chart
public import P.ResidueBoxFamilies.UniformVariables.ActGt

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition

open Classical

namespace PowLeRpowNatCastTheory

theorem existsToNNReal {w : PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {q : ℕ} [NeZero q] {σ : Type}
    {F F' : σ → ℕ → ℝ → ℝ≥0} (hF : F = F') (ζ : ∀ α, NeZeroFamZModCellData w sc q (F α)) (hζ : ∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) :
    ∃ ζ' : ∀ α, NeZeroFamZModCellData w sc q (F' α), (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ' α)) ∧
      (fun α => (ζ' α).toFamImpl) = fun α => (ζ α).toFamImpl := by
  subst hF
  exact ⟨ζ, hζ, rfl⟩

end PowLeRpowNatCastTheory


theorem existsNeZeroUnpairPair (hH : NeZeroMeasurableConditionCondition) (hT : ArtinLSeries.CoefficientNets.ArtinLSeriesCondition) : ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ C : ℝ, 1 ≤ C ∧ ∃ c : ℕ,
    ∀ (Θ B x : ℝ) (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (m r : ℕ) (G : Type) [Fintype G] [DecidableEq G]
      (κ : ℕ) (g : G × Fin κ → ℤ → ℕ) (ε₁ : ℝ) (q q' q₁ : ℕ) [NeZero q] [NeZero q'] [NeZero q₁] (unpairPair : ℕ)
      (D R o ε U δ : ℝ),
    RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c B x sc h → PowLeNamesEtaBoxData c Θ sc h η (Fintype.card ((G × Fin κ) × Fin (r + 1))) → 1 ≤ r →
    r ≤ m → (m : ℝ) ≤ sc.n → ExpCondition_2 η m g → 0 < η → η ≤ 1 / 10000 → Nonempty G → 0 < ε₁ → ε₁ ≤ 1 / 10 → ε₁⁻¹ ≤ Θ →
    κ = ⌈ε₁⁻¹ ^ 2⌉₊ → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    (q₁ : ℝ) * C ^ (2 * r) * ((κ * r : ℕ) : ℝ) ^ (2 * C) * sc.T ^ (2 * c) ≤ q' →
    (C / ε₁) ^ (2 * r) * sc.T ^ c ≤ q₁ → sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q₁ →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card ((G × Fin κ) × Fin (r + 1)) * Real.log q) * Real.log sc.T) *
      (2 / 5 * h) ≤ unpairPair → (unpairPair : ℝ) ≤ 2 / 5 * h * Θ ^ C → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → U ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ S : NeZeroMvPolynomialMatrixBoxData w sc h η (G × Fin κ) g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
    ∀ ζ₁ : ∀ α : (G × Fin κ) × Fin (r + 1), NeZeroFamZModCellData w sc q₁ ((matrixInProof_139 r η ⌊Real.log ε₁ / η⌋ α.2).of_applyInProof h η),
      (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ₁ α)) →
      Le zMod_2 (famBox_10 r S.st.y q' (Real.toNNReal (2 / 5 * h)) unpairPair)
        (FamilyOperations.add (FamImpl.filterLocal (1 / 2)) (FamImpl.smul (1 / 2) (FamImpl.productSubmodules fun α => (ζ₁ α).toFamImpl)))
        ((C * r ^ 3 * Real.sqrt ε₁ + C * r ^ 2 * o + ResidueFamilyEstimates.oneInProof sc 9) *
          Real.sqrt (Fintype.card ((G × Fin κ) × Fin (r + 1)))) := by
  obtain ⟨c₀, hTS⟩ := hT
  obtain ⟨C₁, hC₁, hCoeffConditionFam⟩ := PowLeRpowNatCastTheory.logLeSqrt_2
  refine ⟨max c₀ 20, fun ce hce => ?_⟩
  have hLeOfMaxLeLeftIdentity : c₀ ≤ ce := le_of_max_le_left hce
  have hLeTransIdentity_26 : 20 ≤ ce := le_of_max_le_right hce
  obtain ⟨FinrankConditionHomogeneousCondition, TorsionValuationSubringCondition, gam_2, hQInProof_3⟩ := hTS ce hLeOfMaxLeLeftIdentity
  obtain ⟨cG, supportedInProof_2⟩ := PowLeRpowNatCastTheory.logIdentity_113 c₀ gam_2
  obtain ⟨hGam_6, hAevalIdentity_56⟩ := PowLeRpowNatCastTheory.powLeMax_15 TorsionValuationSubringCondition gam_2
  obtain ⟨subringConditionYPairCondition, hGam_2, cN, hN⟩ := PowLeRpowNatCastTheory.powLeGam TorsionValuationSubringCondition gam_2
  obtain ⟨etaleCoordinates, subalgebraMatrixOfReal, hE⟩ := PowLeRpowNatCastTheory.aLePow_9 FinrankConditionHomogeneousCondition TorsionValuationSubringCondition C₁
  obtain ⟨C, hcomapImpl, hLeMaxLeftIdentity_8, hCNImpl, hCE⟩ : ∃ C : ℝ, 1 ≤ C ∧ C₁ ≤ C ∧ subringConditionYPairCondition ≤ C ∧ etaleCoordinates ≤ C :=
    ⟨max (max (max C₁ subringConditionYPairCondition) etaleCoordinates) 1, le_max_right _ _,
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)),
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)),
      le_trans (le_max_right _ _) (le_max_left _ _)⟩
  obtain ⟨spanBoundSubmodule, hI⟩ := hCoeffConditionFam C hLeMaxLeftIdentity_8 ce
  obtain ⟨c, rangeConst, hPowEqMulNonneg_4, cardInProof_126, hMulLeJ, hCIdentity_3⟩ : ∃ c : ℕ, cG ≤ c ∧ hGam_6 ≤ c ∧ cN ≤ c ∧ subalgebraMatrixOfReal ≤ c ∧ spanBoundSubmodule ≤ c :=
    ⟨cG + hGam_6 + cN + subalgebraMatrixOfReal + spanBoundSubmodule, by omega, by omega, by omega, by omega, by omega⟩
  refine ⟨C, hcomapImpl, c, ?_⟩
  intro Θ B x w sc h η m r G _ _ κ g ε₁ q q' q₁ _ _ _ unpairPair D R o ε U δ hS hSt hr1 hrm hmn integralNormalizationInProof hValueNonneg_21 hOneBound_22 hDetIdentityDistinct hε0
    hSubMemPow hLe_78 hκ hqqImpl logInProof_150 toNNRealInProof_34 toNNRealInProof_37 toNNRealInProof_36 sqrtInProof_23 unpairPair_7 hD0 hD1 hR1 hONonneg_2 hPrimrecSuccIdentity hValueNonneg hU S ζ₁ hζ₁
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hLtOfLtOfLeIdentity : 0 < sc.T := by linarith
  have hLtOfLtOfLeIdentity_3 : 0 < h := lt_of_lt_of_le (pow_pos hLtOfLtOfLeIdentity c) hS.hPowLeH
  have hCardIdentity_149 : Fintype.card ((G × Fin κ) × Fin (r + 1)) = Fintype.card G * κ * (r + 1) := by
    simp [Fintype.card_prod, Fintype.card_fin]
  have hMatrixIdentity_2 : 1 ≤ Fintype.card G := Fintype.card_pos
  obtain ⟨hByIdentity, grImpl, hEqInProof_45, hToNatIdentity, hHIdentity, invLeInv, hStepIdentity_2, liftInProof_38, hPowEqPowLePowRight⟩ :=
    supportedInProof_2 c rangeConst ce hLeOfMaxLeLeftIdentity hLeTransIdentity_26 B x Θ sc h η ε₁ _ hS hSt hε0 hSubMemPow hLe_78
  obtain ⟨realInProof_61, hLe_51, hCarrierIdentity_2, rpowNonneg_5, hmarkedImpl, realInProof_72, hPowBound_3, ⟨R₀, hOneBound_53, hAddEqBy_16⟩, realInProof_70, hGT, hOneStrictBound_3, hΛ, hMBound_10⟩ :=
    hAevalIdentity_56 c hPowEqMulNonneg_4 Θ sc h η ε₁ r κ (Fintype.card G) _ hSt hCardIdentity_149 hr1 hMatrixIdentity_2 hε0 hSubMemPow hLe_78 hκ hS.hPowLeH
  have hOneLeIffNeZeroIdentity_6 : 1 ≤ q₁ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q₁)
  obtain ⟨N, hN1, hPowEqLeCeil_3, hN2, hPowBound_4, extInProof_11, extInProof_19⟩ :=
    hN C hCNImpl c cardInProof_126 sc.T ε₁ κ r q₁ q' hTBound_2 hε0 hSubMemPow hr1 hOneStrictBound_3 hOneLeIffNeZeroIdentity_6 toNNRealInProof_34 toNNRealInProof_37
  haveI : NeZero N := ⟨by omega⟩
  haveI : Nonempty (Fin κ) := ⟨⟨0, by omega⟩⟩
  have realInProof_54 : (q' : ℝ) ≤ q := by
    have h1 : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ (by linarith)
    have h3 : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
    have h4 : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    have h5 : (1 : ℝ) ≤ 3 ^ r * ((r : ℝ) + 1) * sc.T ^ 10 := by
      have h6Impl := mul_le_mul h1 h4 zero_le_one (by positivity)
      have h7 := mul_le_mul h6Impl h2 zero_le_one (by positivity)
      simpa using h7
    calc (q' : ℝ) = q' * 1 := (mul_one _).symm
      _ ≤ q' * (3 ^ r * ((r : ℝ) + 1) * sc.T ^ 10) := mul_le_mul_of_nonneg_left h5 h3
      _ = q' * 3 ^ r * ((r : ℝ) + 1) * sc.T ^ 10 := by ring
      _ ≤ q := hqqImpl
  have hFrameIdentity_4 : (0 : ℝ) ≤ Θ := by linarith [hSt.ge]
  have hLogBound_38 : Real.log N ≤ max Θ TorsionValuationSubringCondition := by
    have inlInr : (0 : ℝ) < N := by exact_mod_cast hN1
    exact (Real.log_le_log inlInr (hPowEqLeCeil_3.trans realInProof_54)).trans (logInProof_150.trans (le_max_left _ _))
  set kl : ℕ := ⌈Real.log ε₁⁻¹ / η⌉₊ with existsDenCast
  set hMap : ℕ := ⌈Real.log 2 / η⌉₊ with hLogIdentity_7
  have hToNNRealEqCoeToNNReal_9 : ((Real.toNNReal (2 / 5 * h) : ℝ≥0) : ℝ) = 2 / 5 * h := Real.coe_toNNReal _ (by positivity)
  obtain ⟨𝓔, -, hinj, heightLeFinrank, hallImpl⟩ := hQInProof_3 w sc grImpl invLeInv hStepIdentity_2 liftInProof_38 hPowEqPowLePowRight hS.fderivEqElim hByIdentity ε₁ (max Θ TorsionValuationSubringCondition) r κ hε0 hSubMemPow
    (by rw [hEqInProof_45]; linarith) hκ hr1 (hrm.trans (by exact_mod_cast hmn)) realInProof_61 hLe_51 hCarrierIdentity_2 (hSt.oneLeMulOfOneLeOfOneLe.trans (le_max_left _ _)) hmarkedImpl realInProof_72 hPowBound_3
    (Real.toNNReal (2 / 5 * h)) kl kl hMap le_rfl (by rw [hToNatIdentity]) (by rw [hToNNRealEqCoeToNNReal_9, hEqInProof_45, hHIdentity]) (by rw [hEqInProof_45])
    (by rw [hEqInProof_45]) N hN2 hLogBound_38
  obtain ⟨-, -, -, hupImpl⟩ := hallImpl R₀ (by rw [hToNNRealEqCoeToNNReal_9]; exact hOneBound_53) (by rw [hToNNRealEqCoeToNNReal_9]; exact hAddEqBy_16)
  have hF : (fun α : (G × Fin κ) × Fin (r + 1) => (matrixInProof_139 r η ⌊Real.log ε₁ / η⌋ α.2).of_applyInProof h η) =
      fun α => CoefficientNets.icoIndicator_3 grImpl kl kl hMap (α.1.2, α.2) :=
    funext fun α => PowLeRpowNatCastTheory.logIdentity_71 grImpl h η ε₁ r κ hr1 hEqInProof_45 hε0 hSubMemPow hHIdentity α.1.2 α.2
  obtain ⟨ζ, hcellInProof, hClosureIdentity⟩ := PowLeRpowNatCastTheory.existsToNNReal hF ζ₁ hζ₁
  have hsq1 : (1 : ℝ) ≤ √(Fintype.card ((G × Fin κ) × Fin (r + 1)) : ℝ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast Fintype.card_pos
  have hUnfoldIdentity_22 : (0 : ℝ) ≤ ResidueFamilyEstimates.oneInProof sc 5 := by unfold ResidueFamilyEstimates.oneInProof; positivity
  have hLogEqBy_223 : Real.log (∏ _α : (G × Fin κ) × Fin (r + 1), (q : ℝ)) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [Finset.prod_const, Real.log_pow, Finset.card_univ]
    refine le_trans ?_ hMBound_10
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hCoeffConditionFam_2 : ∀ v : ProjectiveLineCones.SpecAlgebraicClosureCarrier, FamilyOperations.CoeffCondition_3 (FamImpl.smul (Filter.padicIntDistinct v)
      (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : (G × Fin κ) × Fin (r + 1) => q') v 0 (famBox_5 r S.st.y)))
      ((unpairPair : ℝ) / ((Real.toNNReal (2 / 5 * h) : ℝ≥0) : ℝ)) (C₁ * r ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) := by
    intro v
    rw [hToNNRealEqCoeToNNReal_9]
    exact hI c hCIdentity_3 Θ B x w sc h η m r (G × Fin κ) g q q' unpairPair D R o ε U δ hS hSt hr1 hrm hmn integralNormalizationInProof hqqImpl logInProof_150 sqrtInProof_23
      unpairPair_7 hD0 hD1 hR1 ⟨⟨Classical.arbitrary G, ⟨0, by omega⟩⟩⟩ hONonneg_2 hPrimrecSuccIdentity hValueNonneg hU S v
  have hle : ∀ v : ProjectiveLineCones.SpecAlgebraicClosureCarrier, Le (CoefficientNets.zMod_51 (G := G) 𝓔 N)
      (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : (G × Fin κ) × Fin (r + 1) => q') v 0 (famBox_5 r S.st.y))
      (FamImpl.productSubmodules fun _ : G => FamilyOperations.distDistBound ((0 : ℕ) : ℝ≥0) id (Filter.famInProof (w := w) r v (Filter.matrixInProof_47 𝓔 N)))
      (ResidueFamilyEstimates.oneInProof sc 5 * √(Fintype.card ((G × Fin κ) × Fin (r + 1)) : ℝ)) := fun v =>
    FamilyOperations.actInProof (by
      have hl := CoefficientNets.RangeFactorizationToNatEqMaxTheory.zMod_124 hByIdentity v 𝓔 N _ Θ hinj heightLeFinrank hPowBound_4 realInProof_54 logInProof_150 hSt.ge 0
        (by simpa using hFrameIdentity_4) (by simpa using realInProof_70) hMBound_10 (famBox_5 r S.st.y)
      simpa only [Nat.cast_zero] using hl) (le_mul_of_one_le_right hUnfoldIdentity_22 hsq1)
  have hx := hupImpl G (fun _ => q') (fun v => ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : (G × Fin κ) × Fin (r + 1) => q') v 0
      (famBox_5 r S.st.y)) (fun _ => 0) (ResidueFamilyEstimates.oneInProof sc 5) (Real.log (∏ _α : (G × Fin κ) × Fin (r + 1), (q : ℝ))) _ 0
    hGT hLogEqBy_223 hΛ (fun _ => by simp only [Nat.cast_zero]; exact le_max_of_le_left hFrameIdentity_4) (fun _ => hPowBound_4)
    (fun v => ShiftedCoefficientFamilies.evalIdentity_53 (q' := fun _ : (G × Fin κ) × Fin (r + 1) => q') v 0 _ le_rfl) unpairPair
    (C₁ * r ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) hCoeffConditionFam_2 hle q₁ extInProof_11 extInProof_19 ζ hcellInProof
  have h2 := FamilyOperations.actSmul hx ((10 * r : ℝ≥0)⁻¹)
  have hr0 : (r : ℝ≥0) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have ha : (10 * r : ℝ≥0)⁻¹ * (5 * r + CoefficientNets.sumInProof_4 fun _ : ProjectiveLineCones.SpecAlgebraicClosureCarrier => ((0 : ℕ) : ℝ≥0)) = 1 / 2 := by
    simp only [CoefficientNets.sumInProof_4, Nat.cast_zero, mul_zero, Finset.sum_const_zero, add_zero]
    field_simp
    ring
  have hb : (10 * r : ℝ≥0)⁻¹ * (5 * r) = 1 / 2 := by
    field_simp
    ring
  have h3 := FamilyOperations.actInProof_2 h2 (PowLeRpowNatCastTheory.famSmul_4 _ _ _ _ _ ha hb _)
  rw [hClosureIdentity] at h3
  refine FamilyOperations.actInProof h3 ?_
  have ha0 : (0 : ℝ) ≤ (((10 * r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  have ha1Impl : (((10 * r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by
    rw [NNReal.coe_inv]
    push_cast
    apply inv_le_one_of_one_le₀
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    linarith
  exact hE C hCE c hMulLeJ sc Θ r ε₁ o _ _ hSt.ge hSt.pow_le hr1 hε0 hONonneg_2 (Nat.cast_nonneg _) ha0 ha1Impl

end ArtinLSeries.RampProfiles
