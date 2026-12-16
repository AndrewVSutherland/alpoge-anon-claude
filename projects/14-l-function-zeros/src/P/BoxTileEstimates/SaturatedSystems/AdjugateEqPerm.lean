module
public import P.BoxTileEstimates.SaturatedSystems.SysCore
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition2
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
import P.BoxTileEstimates.SaturatedSystems.ExistsLogExp4
import P.BoxTileEstimates.SaturatedSystems.ExistsLogExp2
import P.BoxTileEstimates.SaturatedSystems.OnePointNatCastApply
import P.BoxTileEstimates.SaturatedSystems.MulGeMatrix
import P.ResidueBoxProfiles.RampProfileBounds.OnePointZMod
import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
import P.ResidueBoxProfiles.RampProfileBounds.CoeffCondition
import P.GaloisPrimeEstimates.ScaleParameters.LogBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FullImpl
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

theorem powBoundInProof_1400 {Θ T m : ℝ} {c k : ℕ} (hΘ : 1 ≤ Θ) (hT : Θ ^ c ≤ T) (hm : 0 < m) (hk : (k : ℝ) * m ≤ c) :
    Θ ^ k ≤ T ^ (1 / m) := by
  have hFrameIdentity_4 : 0 ≤ Θ := by linarith
  have h1 : Θ ^ ((k : ℝ) * m) ≤ T := by
    calc Θ ^ ((k : ℝ) * m) ≤ Θ ^ (c : ℝ) := Real.rpow_le_rpow_of_exponent_le hΘ hk
      _ = Θ ^ c := Real.rpow_natCast Θ c
      _ ≤ T := hT
  calc Θ ^ k = (Θ ^ ((k : ℝ) * m)) ^ (1 / m) := by
        rw [← Real.rpow_mul hFrameIdentity_4, mul_assoc, mul_one_div_cancel hm.ne', mul_one, Real.rpow_natCast]
    _ ≤ T ^ (1 / m) := Real.rpow_le_rpow (Real.rpow_nonneg hFrameIdentity_4 _) h1 (one_div_pos.mpr hm).le

theorem powBoundInProof_1307 {T : ℝ} (hT : 1 ≤ T) {j : ℕ} (hj : j ≤ 7) :
    T ^ (-((1 / 3 : ℝ) ^ j)) ≤ T ^ (-(1 / 2187 : ℝ)) := by
  apply Real.rpow_le_rpow_of_exponent_le hT
  have h1 : (1 / 3 : ℝ) ^ 7 ≤ (1 / 3) ^ j := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
  have h6Impl : (1 / 3 : ℝ) ^ 7 = 1 / 2187 := by norm_num
  rw [neg_le_neg_iff]
  linarith

theorem submoduleMembership_2 (hTS : CoefficientNets.ArtinLSeriesCondition) (hdropHyp : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
    ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c₀ sc g →
    SubringOrderExponentTestData c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → ResidueFamilyEstimates.TendstoNhdsCondition sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r : ℕ), 1 ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.tendstoGtElimDistinct i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ R : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (q q' : ℕ) [NeZero q] [NeZero q'], (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q →
      Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) → (C : ℝ) ^ r * sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q' →
    ∀ (J : w.AtTopMeasureCondition sc q (rangeIndicator_2 g f)) (J' : ∀ l : Fin (r + 1), w.AtTopMeasureCondition sc q' (rangeIndicator_3 g f r l)),
      FamilyOperations.CondSuccCondition (famZMod_6 r 0 J q' ϖ R)
        (FamImpl.smul (10 * r : ℝ≥0) (FamImpl.productSubmodules fun α : Unit × Fin (r + 1) => (J' α.2).toNeZeroSubmoduleZModDigitsData.toFamImpl))
        (Θ ^ (-(A : ℝ))) := by
  obtain ⟨c₀, hc₀⟩ := MulLeMulOfNonnegLeftCeilMonoTheory.existsLogExp_6 hTS hdropHyp
  refine ⟨c₀, fun ce hce A => ?_⟩
  obtain ⟨C, c₁, hcomapImpl, hInsertNotMem⟩ := hc₀ ce hce (A + 1)
  refine ⟨C, c₁ + 3000 * (A + 10), ?_⟩
  intro w sc g invLeInv hStepIdentity_2 hExpLeMul_5 hByIdentity hPowEqPowLePowRight he Θ r hr1 hrn realInProof_61 hΘ hPowBound_3 logInProof_151 hNeZeroIffExists_11 hη ϖ i₀ hi₀ hLeTransIdentity_34 hϖ f hfnImpl hf R realInProof_107
    realInProof_110 q q' _ _ hqqImpl hlq rpowNeg_5 J J'
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hTBound_2
  have hT0Impl : 0 < sc.T := lt_of_lt_of_le (by norm_num) hTBound_2
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  have hFrameIdentity_4 : 0 < Θ := lt_of_lt_of_le (by norm_num) hΘ
  have hG1Impl : (1 : ℝ) ≤ sc.G := coefficientNormInProof.trans sc.maxBound
  have hc1 : c₁ ≤ c₁ + 3000 * (A + 10) := by omega
  have hT2Impl : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    refine powBoundInProof_1400 (m := 1000) hOneStrictBound_2 hPowBound_3 (by norm_num) ?_
    have : ((2 * 1000 : ℕ) : ℝ) ≤ ((c₁ + 3000 * (A + 10) : ℕ) : ℝ) := by
      exact_mod_cast (show 2 * 1000 ≤ c₁ + 3000 * (A + 10) by omega)
    push_cast at this ⊢
    linarith only [this]
  have hTBound_3 : 100 * Θ ≤ Θ ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hΘ hFrameIdentity_4.le
  have hu : sc.T ^ (-(1 / 2187 : ℝ)) ≤ (Θ ^ A)⁻¹ * (Θ ^ 5)⁻¹ := by
    have h := powBoundInProof_1400 (m := 2187) (k := A + 5) hOneStrictBound_2 hPowBound_3 (by norm_num) (by
      have : (((A + 5) * 2187 : ℕ) : ℝ) ≤ ((c₁ + 3000 * (A + 10) : ℕ) : ℝ) := by
        exact_mod_cast (show (A + 5) * 2187 ≤ c₁ + 3000 * (A + 10) by omega)
      push_cast at this ⊢
      linarith only [this])
    rw [Real.rpow_neg hT0Impl.le, ← mul_inv, ← pow_add]
    exact inv_anti₀ (pow_pos hFrameIdentity_4 _) h
  have hErrBound : ∀ j ≤ 7, ResidueFamilyEstimates.oneInProof sc j ≤ sc.T ^ (-(1 / 2187 : ℝ)) := fun j hj => powBoundInProof_1307 coefficientNormInProof hj
  have hx0 : 0 ≤ (Θ ^ A)⁻¹ := inv_nonneg.2 (pow_nonneg hFrameIdentity_4.le _)
  have hx1 : (Θ ^ A)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hOneStrictBound_2)
  have h5 : (Θ ^ 5)⁻¹ ≤ 1 / 10 ^ 10 := by
    rw [one_div]
    refine inv_anti₀ (by norm_num) ?_
    calc (10 : ℝ) ^ 10 = 100 ^ 5 := by norm_num
      _ ≤ Θ ^ 5 := pow_le_pow_left₀ (by norm_num) hΘ 5
  have hu' : sc.T ^ (-(1 / 2187 : ℝ)) ≤ (Θ ^ A)⁻¹ / 10 ^ 10 := by
    calc _ ≤ (Θ ^ A)⁻¹ * (Θ ^ 5)⁻¹ := hu
      _ ≤ (Θ ^ A)⁻¹ * (1 / 10 ^ 10) := mul_le_mul_of_nonneg_left h5 hx0
      _ = (Θ ^ A)⁻¹ / 10 ^ 10 := by ring
  have hxA : Θ ^ (-(A : ℝ)) = (Θ ^ A)⁻¹ := by rw [Real.rpow_neg hFrameIdentity_4.le, Real.rpow_natCast]
  have hPowEqBy_385 : Θ ^ (-((A + 1 : ℕ) : ℝ)) ≤ (Θ ^ A)⁻¹ / 100 := by
    rw [Real.rpow_neg hFrameIdentity_4.le, Real.rpow_natCast, pow_succ, mul_inv]
    have : Θ⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) hΘ
    calc (Θ ^ A)⁻¹ * Θ⁻¹ ≤ (Θ ^ A)⁻¹ * (1 / 100) := mul_le_mul_of_nonneg_left this hx0
      _ = (Θ ^ A)⁻¹ / 100 := by ring
  have hW' := hStepIdentity_2
  obtain ⟨_, hexpImpl, hPowBound_72, hLoBound_3, _, _, _, _⟩ := hW'
  have filterInProof_54 : 0 < g.β := g.hValuePos
  have hβ : sc.T ^ 2 ≤ g.β := (pow_le_pow_right₀ coefficientNormInProof (by omega)).trans hPowBound_72
  have hTT : 100 * sc.T ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hTBound_2 hT0Impl.le
  have hMulEqLeMulOfOneLeRight_7 : g.β ≤ g.β * sc.T := le_mul_of_one_le_right filterInProof_54.le coefficientNormInProof
  have hPowEqBy_4 : 10 ≤ g.β * sc.T := by linarith only [hMulEqLeMulOfOneLeRight_7, hβ, hTT, hTBound_2]
  have hBaseIdentity_4 : (1 : ℝ) ≤ g.β * sc.T := by linarith only [hPowEqBy_4]
  have hBaseIdentity_6 : g.β * sc.T ≤ (g.β * sc.T) ^ (c₁ + 3000 * (A + 10)) := le_self_pow₀ hBaseIdentity_4 (by omega)
  have hRpowNeg : (7 : ℝ) ≤ sc.lo := by linarith only [hLoBound_3, hBaseIdentity_6, hPowEqBy_4]
  have hILeK : i₀ ≤ g.K := by omega
  have hWithZeroIdentity : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.hValuePos_2.le)
  have hExpEqExpLeExp : Real.exp (i₀ * g.η) ≤ sc.T :=
    le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hILeK) g.hValuePos_2.le)) hexpImpl
  have effectiveForm_25 : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right filterInProof_54.le hWithZeroIdentity
  have hExpEqMulLeMulOfNonnegLeft : g.β * Real.exp (i₀ * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left hExpEqExpLeExp filterInProof_54.le
  have hLe_57 : sc.T ≤ (ϖ : ℝ) := by rw [hϖ]; linarith only [effectiveForm_25, hβ, hTT, hTBound_2]
  have realInProof_86 : (ϖ : ℝ) ≤ sc.G := by rw [hϖ]; linarith only [hExpEqMulLeMulOfNonnegLeft, hBaseIdentity_6, hExpLeMul_5, hBaseIdentity_4]
  have hNNRealIdentity_2 : (0 : ℝ) < ϖ := by linarith only [hLe_57, hT0Impl]
  have hValueNeZero_16 : 0 < ϖ := by exact_mod_cast hNNRealIdentity_2
  have hTBound_8 : sc.G ^ 2 ≤ (R : ℝ) / (ϖ : ℝ) := by
    rw [le_div_iff₀ hNNRealIdentity_2, mul_comm]; exact realInProof_107
  have hq1Impl : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hOneLeIffNeZeroIdentity_2 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
  have hLqNonneg : 0 ≤ Real.log q := Real.log_nonneg hq1Impl
  have hLogEqLogNonneg_50 : 0 ≤ Real.log q' := Real.log_nonneg hOneLeIffNeZeroIdentity_2
  have logInProof_150 : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith only [hlq, hLogEqLogNonneg_50]
  have hLogEqLogNatCastNonneg_5 : Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith only [hlq, hLqNonneg]
  have hQ1Impl : (3 : ℝ) ^ r * ((r : ℝ) + 1) * (q' : ℝ) * sc.T ^ 10 ≤ (q : ℝ) := by
    calc (3 : ℝ) ^ r * ((r : ℝ) + 1) * (q' : ℝ) * sc.T ^ 10 = (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
      _ ≤ (q : ℝ) := hqqImpl
  have hPowEqBy_51 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q' := by
    have hC : (1 : ℝ) ≤ (C : ℝ) ^ r := one_le_pow₀ (by exact_mod_cast hcomapImpl)
    have h2 : 10 * sc.T * g.β ≤ (g.β * sc.T) ^ (c₁ + 3000 * (A + 10)) := by
      have : (g.β * sc.T) ^ 2 ≤ (g.β * sc.T) ^ (c₁ + 3000 * (A + 10)) := pow_le_pow_right₀ hBaseIdentity_4 (by omega)
      have h10Impl : 10 * (g.β * sc.T) ≤ (g.β * sc.T) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hPowEqBy_4 (by linarith only [hBaseIdentity_4])
      linarith only [h10Impl, this]
    have h3 : 10 * sc.Y ^ sc.n * sc.T * g.β ≤ q' := by
      rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
      · have a1 := mul_le_mul_of_nonneg_left h2 hY
        have a2 : sc.Y ^ sc.n * (g.β * sc.T) ^ (c₁ + 3000 * (A + 10)) ≤
            (C : ℝ) ^ r * sc.Y ^ sc.n * (g.β * sc.T) ^ (c₁ + 3000 * (A + 10)) := by
          rw [mul_assoc]
          exact le_mul_of_one_le_left (mul_nonneg hY (pow_nonneg (by linarith) _)) hC
        linarith only [a1, a2, rpowNeg_5]
      · linarith only [mul_neg_of_neg_of_pos hY (mul_pos hT0Impl filterInProof_54), hOneLeIffNeZeroIdentity_2]
    have hNeDistinct : g.β ≠ 0 := filterInProof_54.ne'
    calc 10 * sc.Y ^ sc.n * sc.T = g.β⁻¹ * (10 * sc.Y ^ sc.n * sc.T * g.β) := by
          rw [inv_mul_eq_div, mul_div_assoc, div_self hNeDistinct, mul_one]
      _ ≤ g.β⁻¹ * q' := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 filterInProof_54.le)
      _ ≤ sc.τ * q' := mul_le_mul_of_nonneg_right invLeInv.1.2 (by linarith only [hOneLeIffNeZeroIdentity_2])
  set s3Impl := sc.T ^ (1 / 1000 : ℝ)
  have hcard : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ s3Impl := by
    rw [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin]; push_cast; linarith only [hT2Impl, hTBound_3, hΘ, realInProof_61]
  have realInProof_81 : ((3 : ℕ) : ℝ) ≤ s3Impl := by rw [Nat.cast_ofNat]; linarith only [hT2Impl, hTBound_3, hΘ]
  have hc3 : ∀ i : Fin 3, (padicIntDistinct (artinLSeriesFilter_2 i) : ℝ) + r + (artinLSeriesFull 0 (artinLSeriesFilter_2 i) : ℝ) ≤ s3Impl := by
    intro i; fin_cases i <;> simp [artinLSeriesFilter_2, padicIntDistinct, artinLSeriesFull] <;> linarith only [hT2Impl, hTBound_3, hΘ, realInProof_61]
  have hvImpl : ∀ (i : Fin 3) (u : ℤ), artinLSeriesFilter_2 i = some u → |u| ≤ 2 := by
    intro i u h; fin_cases i <;> simp [artinLSeriesFilter_2] at h <;> subst h <;> norm_num
  have hptImpl : FamilyOperations.GcdCondition (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by simp, fun v => by simp⟩
  have heightLeFinrank : (∀ i, (|(![0, 1, 2] : Fin 3 → ℤ) i| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧
      (|((1, 0) : ℤ × ℤ).1| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧ (|((1, 0) : ℤ × ℤ).2| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    refine ⟨fun i => ?_, ?_, ?_⟩
    · fin_cases i <;> simp <;> linarith only [hT2Impl, hTBound_3, hΘ]
    · simp <;> linarith only [hT2Impl, hTBound_3, hΘ]
    · simp <;> linarith only [hT2Impl, hTBound_3, hΘ]
  have hPowEqLeTrans_57 : sc.G ^ 100 ≤ sc.ω.Λ := le_trans (pow_le_pow_right₀ hG1Impl (by omega)) hPowEqPowLePowRight
  have hNormLeX := fun i : Fin 3 => ArtinLSeries.CutOutInWeightImpl.MeasureTheoryMonoTheory.coeffCondition_4
    (ShiftedCoefficientFamilies.coeffConditionFam (Q := fun _ : Unit × Fin (r + 1) => q) (Q' := fun _ : Unit × Fin (r + 1) => q')
      (g := fun _ => rangeIndicator_2 g f) hByIdentity (artinLSeriesFilter_2 i) (hvImpl i) (artinLSeriesFull 0 (artinLSeriesFilter_2 i)) (padicIntDistinct (artinLSeriesFilter_2 i)) (hc3 i)
      (fun _ => J) (fun _ => hPowEqBy_51) (fun _ => hlq) hcard) hTBound_8
  have hMulIdentity_496 : ((10 * r / 3 : ℝ≥0) : ℝ) ≤ s3Impl := by push_cast; linarith only [hT2Impl, hTBound_3, hΘ, realInProof_61]
  have hPrimrecSuccIdentity : ResidueFamilyEstimates.oneInProof sc 5 ≤ 1 / 100 := by linarith only [hErrBound 5 (by norm_num), hu', hx1]
  have evalInProof_33 := hInsertNotMem w sc g invLeInv (ZeroFreeHalfPlane.InvAntiLeMulOfOneLeRightTheory.coefficientNormOneLePow hStepIdentity_2 hc1)
    ((pow_le_pow_right₀ hBaseIdentity_4 hc1).trans hExpLeMul_5) hByIdentity ((pow_le_pow_right₀ hG1Impl hc1).trans hPowEqPowLePowRight) he Θ r hr1 hrn realInProof_61 hΘ
    ((pow_le_pow_right₀ hOneStrictBound_2 hc1).trans hPowBound_3) logInProof_151 hNeZeroIffExists_11 hη ϖ i₀ hi₀ hLeTransIdentity_34 hϖ f hfnImpl hf
  have valuationAlgebraMap_5 := ShiftedCoefficientFamilies.famGt_6 (Φ := Unit) (r := r) hByIdentity injectiveInProof_2 (by norm_num) realInProof_81 hptImpl heightLeFinrank ϖ hLe_57 realInProof_86 R
    realInProof_110 hPowEqLeTrans_57 artinLSeriesFilter_2 hvImpl (fun i => padicIntDistinct (artinLSeriesFilter_2 i)) (fun i => artinLSeriesFull 0 (artinLSeriesFilter_2 i)) hc3
    (g := fun _ _ => rangeIndicator_2 g f) (fun _ _ => J.of_applyInProof) (fun _ _ => J.le_one) hcard (Q := fun _ _ => q)
    (fun _ _ => logInProof_150) (fun _ _ => J) q' (fun _ _ => hQ1Impl) hPowEqBy_51 hPrimrecSuccIdentity hNormLeX (10 * r / 3 : ℝ≥0) hMulIdentity_496
    (a' := fun α => rangeIndicator_3 g f r α.2) (fun α => (J' α.2).of_applyInProof) (fun α => (J' α.2).le_one) (fun α => J' α.2)
    (3⁻¹ * Θ ^ (-((A + 1 : ℕ) : ℝ))) (by
      refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω evalInProof_33 (by linarith only [hPowEqBy_385, hx1]) fun P hP h E hE => ?_
      have h7 : 7 ≤ (P : ℕ) := by
        have : (7 : ℝ) ≤ (P : ℕ) := hRpowNeg.trans (sc.existsComputableEffectiveCase P hP).1
        exact_mod_cast this
      have hd := h E hE
      rw [MulLeMulOfNonnegLeftCeilMonoTheory.coreInProof_70 g f hfnImpl r 0 hValueNeZero_16 P h7 hE, ← MulLeMulOfNonnegLeftCeilMonoTheory.mulGeMatrix_2 (w := w) g f hr1 hfnImpl P hE] at hd
      have e1 : ∀ z : (w.core P).W'.M.F, (10 * r : ℝ≥0) • z = (3 : ℝ≥0) • ((10 * r / 3 : ℝ≥0) • z) := by
        intro z; rw [smul_smul]; congr 1; exact NNReal.eq (by push_cast; ring)
      have lamInProof_81 : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
      rw [e1, RadialMetricAction.distIdentity, lamInProof_81] at hd
      refine le_of_mul_le_mul_left ?_ (by norm_num : (0 : ℝ) < 3)
      exact hd.trans (le_of_eq (by ring)))
  intro X hX
  have h1 := FamilyOperations.CondSuccCondition.smul 3 valuationAlgebraMap_5 X hX
  have e2 : ((FamImpl.smul (10 * r : ℝ≥0) (FamImpl.productSubmodules fun α : Unit × Fin (r + 1) => (J' α.2).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y X) =
      (FamImpl.smul 3 (FamImpl.smul (10 * r / 3 : ℝ≥0) (FamImpl.productSubmodules fun α : Unit × Fin (r + 1) => (J' α.2).toNeZeroSubmoduleZModDigitsData.toFamImpl))).Y X := by
    show (10 * r : ℝ≥0) • _ = (3 : ℝ≥0) • ((10 * r / 3 : ℝ≥0) • _)
    rw [smul_smul]; congr 1; exact NNReal.eq (by push_cast; ring)
  rw [e2]
  refine h1.trans ?_
  have lamInProof_81 : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
  rw [hxA, lamInProof_81]
  linarith only [hPowEqBy_385, hErrBound 7 le_rfl, hErrBound 5 (by norm_num), hu', hx0]

theorem adjugateEqPerm (hTS : CoefficientNets.ArtinLSeriesCondition) (hdropHyp : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
    ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c₀ sc g →
    SubringOrderExponentTestData c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → ResidueFamilyEstimates.TendstoNhdsCondition sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r : ℕ), 1 ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ (U : Finset ℕ) (n' : ℕ), r ≤ n' → n' ≤ sc.n →
      (∀ i ∈ U, i < g.K ∧ g.tendstoGtElimDistinct i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ R : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (q q' : ℕ) [NeZero q] [NeZero q'], (∃ e' : ℕ, q' = 2 ^ e') → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q →
      Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) → (C : ℝ) ^ r * sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q' →
    ∀ (J : w.AtTopMeasureCondition sc q (rangeIndicator_2 g fun i => if i ∈ U then n' else 0))
      (J' : ∀ l : Fin (r + 1), w.AtTopMeasureCondition sc q' (filterIndicator g U r l)),
      FamilyOperations.CondSuccCondition (FamilyOperations.univCard (5 * r : ℝ≥0) (famZMod_6 r 0 J q' ϖ R))
        (FamImpl.smul (r : ℝ≥0) (FamImpl.productSubmodules fun α : Unit × Fin (r + 1) => (J' α.2).toNeZeroSubmoduleZModDigitsData.toFamImpl))
        (Θ ^ (-(A : ℝ))) :=
  MulLeMulOfNonnegLeftCeilMonoTheory.existsLogExp_7 hTS hdropHyp (submoduleMembership_2 hTS hdropHyp)

end ArtinLSeries.FullImpl
