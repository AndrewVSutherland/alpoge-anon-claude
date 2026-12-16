module
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition2
public import P.ResidueBoxProfiles.RationalPointProperty.Chart
public import P.ResidueBoxFamilies.RationalPointProperty.AddRightEmbeddingValRev
public import P.ResidueBoxFamilies.RampProfiles.Matrix
public import P.ResidueBoxFamilies.RampProfiles.PowLeGam
public import P.GaloisPrimeEstimates.ScaleParameters.ExistsNeZeroMeasurableCondition
public import P.ResidueBoxFamilies.RationalPointProperty.ZModGtRestrict
public import P.ResidueBoxFamilies.UniformVariables.ActGt

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.CoefficientNets
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

theorem powBoundInProof_1876 {Θ T : ℝ} (hΘ : 1 ≤ Θ) {c k n : ℕ} (hn : 0 < n) (hk : k * n ≤ c)
    (h : Θ ^ c ≤ T) : Θ ^ k ≤ T ^ (1 / (n : ℝ)) := by
  have h0 : (0 : ℝ) ≤ Θ ^ k := by positivity
  have h1 : Θ ^ k = ((Θ ^ k) ^ n) ^ (1 / (n : ℝ)) := by
    rw [← Real.rpow_natCast (Θ ^ k) n, ← Real.rpow_mul h0, mul_one_div_cancel (by exact_mod_cast hn.ne'), Real.rpow_one]
  rw [h1]
  refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
  rw [← pow_mul]
  exact (pow_le_pow_right₀ hΘ hk).trans h

theorem mulLePow_143 {Θ : ℝ} (h : 100 ≤ Θ) :
    2 * Θ ≤ Θ ^ 2 ∧ Θ * (2 * Θ) ≤ Θ ^ 3 ∧ 2 * (Θ + Θ) ≤ Θ ^ 2 ∧ Θ * Θ ≤ Θ ^ 3 := by
  have h1 := mul_nonneg (sq_nonneg Θ) (sub_nonneg.2 h)
  exact ⟨by nlinarith, by nlinarith [sq_nonneg Θ], by nlinarith, by nlinarith [sq_nonneg Θ]⟩

theorem existsNeZeroUnpairPair (hTS : ArtinLSeriesCondition) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∃ C₀ C c : ℕ,
    ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c₀ sc g →
    SubringOrderExponentTestData c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ → ResidueFamilyEstimates.TendstoNhdsCondition sc →
    ∀ (ε Θ : ℝ) (m κ : ℕ), 0 < ε → ε ≤ 1 / 10 → g.η ≤ 1 / 10 → κ = ⌈ε⁻¹ ^ 2⌉₊ → 1 ≤ m → m ≤ sc.n →
      (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → ε⁻¹ ≤ Θ → sc.n * Real.log sc.Y ≤ Θ → 100 ≤ Θ → (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (ϖ : ℝ≥0) (i₀ kl hMap : ℕ), kl ≤ i₀ → i₀ + hMap ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → hMap = ⌈Real.log 2 / g.η⌉₊ →
      kl = ⌈Real.log ε⁻¹ / g.η⌉₊ →
    ∀ (G : Type) [Fintype G] [DecidableEq G] [Nonempty G] (q q' : ℕ) [NeZero q] [NeZero q']
      (Y : SpecAlgebraicClosureCarrier → FamImpl w (ArtinLSeriesCarrier_2 G κ m → ZMod q)) (ρ : SpecAlgebraicClosureCarrier → ℕ),
      (Fintype.card G : ℝ) ≤ sc.T → (∀ v, (ρ v : ℝ) ≤ Θ) → (q' : ℝ) ≤ q → Real.log q ≤ Θ →
      (Fintype.card (ArtinLSeriesCarrier_2 G κ m) : ℝ) ≤ Θ →
    ∀ (Rx : ℕ) (o : ℝ),
      (∀ i : Fin 3, FamilyOperations.CoeffCondition_3 (FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i))
        (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : ArtinLSeriesCarrier_2 G κ m => q') (artinLSeriesFilter_2 i) (ρ (artinLSeriesFilter_2 i) : ℝ≥0) (Y (artinLSeriesFilter_2 i)))) (Rx / ϖ) o) →
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (C : ℝ) ^ (2 * m) * ((κ : ℝ) * m) ^ (2 * C) * sc.T ^ (2 * c) ≤ q' →
      ((C : ℝ) / ε) ^ (2 * m) * sc.T ^ c ≤ N₁ →
    ∀ ζ : ∀ α : ArtinLSeriesCarrier_2 G κ m, NeZeroFamZModCellData w sc N₁ (icoIndicator_3 g i₀ kl hMap (α.1.2, α.2)), (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) →
      Le (zMod_2 (q := fun _ => N₁)) (famInProof_3 ϖ Rx fun v => ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : ArtinLSeriesCarrier_2 G κ m => q') v (ρ v : ℝ≥0) (Y v))
        (FamilyOperations.add (FamImpl.filterLocal (5 * m + sumInProof_4 fun v => (ρ v : ℝ≥0)))
          (FamImpl.smul (5 * m : ℝ≥0) (FamImpl.productSubmodules fun α => (ζ α).toFamImpl)))
        (C₀ * (C * m ^ 3 * √ε + ResidueFamilyEstimates.oneInProof sc 5 + o + ResidueFamilyEstimates.oneInProof sc 7) * √(Fintype.card (ArtinLSeriesCarrier_2 G κ m))) := by
  classical
  obtain ⟨c₀, hbaseInProof_3⟩ := hTS
  refine ⟨c₀, fun ce hce => ?_⟩
  obtain ⟨FinrankConditionHomogeneousCondition, TorsionValuationSubringCondition, gam_2, hT⟩ := hbaseInProof_3 ce hce
  obtain ⟨subringConditionYPairCondition, hGam_2, cN, hN⟩ := RampProfiles.PowLeRpowNatCastTheory.powLeGam TorsionValuationSubringCondition gam_2
  refine ⟨FinrankConditionHomogeneousCondition, max TorsionValuationSubringCondition ⌈subringConditionYPairCondition⌉₊, gam_2 + cN + TorsionValuationSubringCondition + 3000, ?_⟩
  intro w sc g invLeInv hStepIdentity_2 hExpLeMul_5 hPowEqPowLePowRight he hByIdentity ε Θ m κ hε0 hSubMemPow hη hκ hm1 hmn hMBound_6 hLe_51 hLe_78 rpowNonneg_5 hLe_50 realInProof_72 hPowBound_3 ϖ i₀ kl hMap
    existsDenCast hi₀ hϖ hLogIdentity_7 hKlEqLog G _ _ _ q q' _ _ Y ρ hGT hMvPolynomialIdentity_46 realInProof_54 logInProof_150 hMBound_10 Rx o hCoeffConditionFam N₁ _ hRpowLeRpowOfExponentLe_7 hleInProof_2 ζ hζ
  set C : ℕ := max TorsionValuationSubringCondition ⌈subringConditionYPairCondition⌉₊ with hCdef
  set c : ℕ := gam_2 + cN + TorsionValuationSubringCondition + 3000 with hCEqAdd
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hLeMaxLeftIdentity_19 : (TorsionValuationSubringCondition : ℝ) ≤ C := by exact_mod_cast le_max_left _ _
  have hLeCeilIdentity_10 : subringConditionYPairCondition ≤ (C : ℝ) := (Nat.le_ceil subringConditionYPairCondition).trans (by exact_mod_cast le_max_right _ _)
  have hAddBound_15 : (1 : ℝ) ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans hStepIdentity_2.2.2.1
  have logInProof_149 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hAddBound_15 coefficientNormInProof
  have hG1Impl : (1 : ℝ) ≤ sc.G := (one_le_pow₀ logInProof_149).trans hExpLeMul_5
  have hScIdentity_13 : SubringOrderExponentTestData gam_2 sc g sc.T := ZeroFreeHalfPlane.SubringOrderExponentTestData.oneLePowOneLeMulOfOneLeOfOneLe hStepIdentity_2 coefficientNormInProof (by omega)
  have hBaseEqPowLePowRight : (g.β * sc.T) ^ gam_2 ≤ sc.G := (pow_le_pow_right₀ logInProof_149 (by omega)).trans hExpLeMul_5
  have hGamEqPowLePowRight_2 : sc.G ^ gam_2 ≤ sc.ω.Λ := (pow_le_pow_right₀ hG1Impl (by omega)).trans hPowEqPowLePowRight
  have hLeSelfPowIdentity_2 : Θ ^ gam_2 ≤ sc.T := (pow_le_pow_right₀ hOneStrictBound_2 (by omega)).trans hPowBound_3
  have hOneStrictBound_3 : 1 ≤ κ := by
    rw [hκ]
    exact Nat.succ_le_of_lt (Nat.ceil_pos.2 (by positivity))
  have hOneLeIffNeZeroIdentity_5 : 1 ≤ N₁ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N₁)
  have hcast : ((κ * m : ℕ) : ℝ) ^ (2 * (C : ℝ)) = ((κ : ℝ) * m) ^ (2 * C) := by
    rw [show (2 * (C : ℝ)) = ((2 * C : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    push_cast
    ring
  obtain ⟨N, hN1, hPowEqLeCeil_3, hHle_5, hNB, hNatAbs, hHle_4⟩ := hN (C : ℝ) hLeCeilIdentity_10 c (by omega) sc.T ε κ m N₁ q' hTBound_2 hε0 hSubMemPow
    hm1 hOneStrictBound_3 hOneLeIffNeZeroIdentity_5 (by rw [hcast]; exact_mod_cast hRpowLeRpowOfExponentLe_7) (by exact_mod_cast hleInProof_2)
  haveI : NeZero N := ⟨by omega⟩
  have hLogBound_38 : Real.log N ≤ Θ := by
    have inlInr : (0 : ℝ) < N := by exact_mod_cast hN1
    exact (Real.log_le_log inlInr (hPowEqLeCeil_3.trans realInProof_54)).trans logInProof_150
  obtain ⟨𝓔, -, hinj, heightLeFinrank, hallImpl⟩ := hT w sc g invLeInv hScIdentity_13 hBaseEqPowLePowRight hGamEqPowLePowRight_2 he hByIdentity ε Θ m κ hε0 hSubMemPow hη hκ hm1 hmn hMBound_6
    hLe_51 hLe_78 rpowNonneg_5 hLe_50 (hLeMaxLeftIdentity_19.trans realInProof_72) hLeSelfPowIdentity_2 ϖ i₀ kl hMap existsDenCast hi₀ hϖ hLogIdentity_7 hKlEqLog N hHle_5 hLogBound_38
  have hexpImpl : (1 : ℝ) ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.hValuePos_2.le; positivity)
  have hValuationEqPowLtOne_2 : (2 / 5 : ℝ) ≤ ϖ := by
    have : (1 : ℝ) ≤ g.β * Real.exp (i₀ * g.η) := one_le_mul_of_one_le_of_one_le hAddBound_15 hexpImpl
    rw [hϖ]
    linarith
  have hPowEqBy_543 : Θ ^ TorsionValuationSubringCondition * 100 ≤ sc.T := by
    have h1 : Θ ^ TorsionValuationSubringCondition * Θ ≤ sc.T := by
      rw [← pow_succ]
      exact (pow_le_pow_right₀ hOneStrictBound_2 (by omega)).trans hPowBound_3
    have h2 : (0 : ℝ) ≤ Θ ^ TorsionValuationSubringCondition := by positivity
    exact (mul_le_mul_of_nonneg_left hLe_50 h2).trans h1
  have hValueNeZero_16 : (0 : ℝ) ≤ ϖ := ϖ.2
  have hLe_57 : 40 ≤ (ϖ : ℝ) * sc.T := by linarith [mul_le_mul hValuationEqPowLtOne_2 hTBound_2 (by norm_num) hValueNeZero_16]
  have hR1 : (ϖ : ℝ) * Θ ^ TorsionValuationSubringCondition ≤ (⌈(ϖ : ℝ) * Θ ^ TorsionValuationSubringCondition⌉₊ : ℕ) := Nat.le_ceil _
  have hR2Impl : ((⌈(ϖ : ℝ) * Θ ^ TorsionValuationSubringCondition⌉₊ : ℕ) : ℝ) ≤ ϖ * sc.T := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ ϖ * Θ ^ TorsionValuationSubringCondition by positivity)
    have h3 : (ϖ : ℝ) * (Θ ^ TorsionValuationSubringCondition * 100) ≤ ϖ * sc.T := mul_le_mul_of_nonneg_left hPowEqBy_543 hValueNeZero_16
    linarith [h1, h3, hLe_57]
  obtain ⟨-, -, -, hupImpl⟩ := hallImpl _ hR1 hR2Impl
  have hM1 : (1 : ℝ) ≤ √(Fintype.card (ArtinLSeriesCarrier_2 G κ m) : ℝ) := by
    haveI : Nonempty (Fin κ) := ⟨⟨0, by omega⟩⟩
    rw [Real.one_le_sqrt]
    exact_mod_cast Fintype.card_pos
  have hUnfoldIdentity_22 : (0 : ℝ) ≤ ResidueFamilyEstimates.oneInProof sc 5 := by unfold ResidueFamilyEstimates.oneInProof; positivity
  have hPowEqLeTrans : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have := powBoundInProof_1876 hOneStrictBound_2 (k := 3) (n := 1000) (by norm_num) (by omega) hPowBound_3
    convert this using 2 <;> norm_num
  have hTBound_3 : Θ ^ 2 ≤ sc.T ^ (1 / 100 : ℝ) := by
    have := powBoundInProof_1876 hOneStrictBound_2 (k := 2) (n := 100) (by norm_num) (by omega) hPowBound_3
    convert this using 2 <;> norm_num
  have hMulEqMulLeMulOfNonnegRight_2 : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ hOneStrictBound_2 (by omega)).trans hPowBound_3
  obtain ⟨hPowEqMulLeMulOfNonnegRight, hPowIdentity_389, hBCInProof, hPowLeT⟩ := mulLePow_143 hLe_50
  have hM : (Fintype.card (ArtinLSeriesCarrier_2 G κ m) : ℝ) * (2 * Θ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    ((mul_le_mul_of_nonneg_right hMBound_10 (by linarith)).trans hPowIdentity_389).trans hPowEqLeTrans
  have hr : ∀ v, (m : ℝ) + (ρ v : ℝ) ≤ sc.T := fun v => by linarith [hMvPolynomialIdentity_46 v]
  have hS : Real.log (∏ _α : ArtinLSeriesCarrier_2 G κ m, (q : ℝ)) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [Finset.prod_const, Real.log_pow, Finset.card_univ]
    refine le_trans ?_ hPowEqLeTrans
    have hAlgebraMapNeZero : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
    have h1 : (Fintype.card (ArtinLSeriesCarrier_2 G κ m) : ℝ) * Real.log q ≤ Θ * Θ := mul_le_mul hMBound_10 logInProof_150 hAlgebraMapNeZero (by linarith)
    linarith
  have hΛ : 2 * (Θ + Θ) ≤ sc.T ^ (1 / 100 : ℝ) := by linarith
  have hmodImpl : ∀ v, FamilyOperations.distLeAdd (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : ArtinLSeriesCarrier_2 G κ m => q') v (ρ v : ℝ≥0) (Y v))
      (Real.log (∏ _α : ArtinLSeriesCarrier_2 G κ m, (q : ℝ))) (2 * (Θ + Θ)) 0 := by
    intro v
    refine FamilyOperations.hXValueNonneg (ShiftedCoefficientFamilies.evalIdentity_53 (q' := fun _ : ArtinLSeriesCarrier_2 G κ m => q') v (ρ v : ℝ≥0) (Y v) le_rfl) ?_ le_rfl
    push_cast
    linarith [hMvPolynomialIdentity_46 v]
  have hle : ∀ v, Le (zMod_51 𝓔 N) (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : ArtinLSeriesCarrier_2 G κ m => q') v (ρ v : ℝ≥0) (Y v))
      (FamImpl.productSubmodules fun _ : G => FamilyOperations.distDistBound (ρ v : ℝ≥0) id (famInProof (w := w) m v (matrixInProof_47 𝓔 N)))
      (ResidueFamilyEstimates.oneInProof sc 5 * √(Fintype.card (ArtinLSeriesCarrier_2 G κ m) : ℝ)) := fun v =>
    FamilyOperations.actInProof (RangeFactorizationToNatEqMaxTheory.zMod_124 hByIdentity v 𝓔 N _ Θ hinj heightLeFinrank hNB realInProof_54 logInProof_150 hLe_50 (ρ v)
      (hMvPolynomialIdentity_46 v) (hr v) hM (Y v)) (le_mul_of_one_le_right hUnfoldIdentity_22 hM1)
  have hValueNonneg_23 : (0 : ℝ) ≤ 2 * (Θ + Θ) := by linarith
  let conditionInProof : SpecAlgebraicClosureCarrier → Prop := fun v => ∃ i : Fin 3, artinLSeriesFilter_2 i = v
  let x : SpecAlgebraicClosureCarrier → FamImpl w (∀ _ : ArtinLSeriesCarrier_2 G κ m, ZMod q') := fun v =>
    if conditionInProof v then ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : ArtinLSeriesCarrier_2 G κ m => q') v (ρ v : ℝ≥0) (Y v) else FamilyOperations.aevalIff
  have hxB : ∀ i : Fin 3, x (artinLSeriesFilter_2 i) =
      ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : ArtinLSeriesCarrier_2 G κ m => q') (artinLSeriesFilter_2 i) (ρ (artinLSeriesFilter_2 i) : ℝ≥0) (Y (artinLSeriesFilter_2 i)) :=
    fun i => if_pos ⟨i, rfl⟩
  have discriminantInProof_6 : ∀ v, FamilyOperations.distLeAdd (x v) (Real.log (∏ _α : ArtinLSeriesCarrier_2 G κ m, (q : ℝ))) (2 * (Θ + Θ)) 0 := by
    intro v
    by_cases hvImpl : conditionInProof v
    · have hxv : x v = ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : ArtinLSeriesCarrier_2 G κ m => q') v (ρ v : ℝ≥0) (Y v) := if_pos hvImpl
      rw [hxv]
      exact hmodImpl v
    · have hxv : x v = FamilyOperations.aevalIff := if_neg hvImpl
      rw [hxv]
      intro X X' _ _ τ _ _ _
      simp only [FamilyOperations.aevalIff, dist_self, zero_add]
      exact mul_nonneg hValueNonneg_23 (by unfold toFunToLex; positivity)
  have hle' : ∀ v, Le (zMod_51 𝓔 N) (x v)
      (FamImpl.productSubmodules fun _ : G => FamilyOperations.distDistBound (ρ v : ℝ≥0) id (famInProof (w := w) m v (matrixInProof_47 𝓔 N)))
      (ResidueFamilyEstimates.oneInProof sc 5 * √(Fintype.card (ArtinLSeriesCarrier_2 G κ m) : ℝ)) := by
    intro v
    by_cases hvImpl : conditionInProof v
    · have hxv : x v = ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : ArtinLSeriesCarrier_2 G κ m => q') v (ρ v : ℝ≥0) (Y v) := if_pos hvImpl
      rw [hxv]
      exact hle v
    · have hxv : x v = FamilyOperations.aevalIff := if_neg hvImpl
      rw [hxv]
      refine ⟨(hle v).1, fun A X _ => ?_⟩
      simp only [FamilyOperations.aevalIff, dist_self]
      exact mul_nonneg hUnfoldIdentity_22 (Real.sqrt_nonneg _)
  have hCoeffConditionEqBy_6 : ∀ v, FamilyOperations.CoeffCondition_3 (FamImpl.smul (padicIntDistinct v) (x v)) (Rx / ϖ) o := by
    intro v
    by_cases hvImpl : conditionInProof v
    · obtain ⟨i, rfl⟩ := hvImpl
      rw [hxB i]
      exact hCoeffConditionFam i
    · have hxv : x v = FamilyOperations.aevalIff := if_neg hvImpl
      rw [hxv]
      intro X hX
      obtain ⟨u, -, hu⟩ := hCoeffConditionFam 0 X hX
      refine ⟨0, ArithmeticProofFramework.ResidueGeometry.ExpectSumCommExpectConstTheory.negNonposTransLt (by positivity), ?_⟩
      have h0 : (FamImpl.smul (padicIntDistinct v) (FamilyOperations.aevalIff : FamImpl w (∀ _ : ArtinLSeriesCarrier_2 G κ m, ZMod q'))).Y X = 0 := by
        simp [FamImpl.smul, FamilyOperations.aevalIff]
      rw [h0, dist_self]
      exact dist_nonneg.trans hu
  have hx := hupImpl G (fun _ => q') x ρ (ResidueFamilyEstimates.oneInProof sc 5) (Real.log (∏ _α : ArtinLSeriesCarrier_2 G κ m, (q : ℝ))) (2 * (Θ + Θ)) 0
    hGT hS hΛ hMvPolynomialIdentity_46 (fun _ => hNB) discriminantInProof_6 Rx o hCoeffConditionEqBy_6 hle' N₁ hNatAbs hHle_4 ζ hζ
  have hInjBound : famInProof_3 ϖ Rx x = famInProof_3 ϖ Rx fun v => ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : ArtinLSeriesCarrier_2 G κ m => q') v (ρ v : ℝ≥0) (Y v) := by
    unfold famInProof_3
    simp only [hxB]
  rw [hInjBound] at hx
  refine FamilyOperations.actInProof hx ?_
  have h1 : (TorsionValuationSubringCondition : ℝ) * m ^ 3 * √ε ≤ (C : ℝ) * m ^ 3 * √ε := by gcongr
  have hM0Impl : (0 : ℝ) ≤ √(Fintype.card (ArtinLSeriesCarrier_2 G κ m) : ℝ) := Real.sqrt_nonneg _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) hM0Impl

end ArtinLSeries.CoefficientNets
