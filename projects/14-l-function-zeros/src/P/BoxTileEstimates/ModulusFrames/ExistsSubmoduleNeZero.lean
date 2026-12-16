module
public import P.BoxTileEstimates.ModulusFrames.Frame
public import P.BoxTileEstimates.ModulusFrames.ZModGtSpanUniv
public import P.BoxTileEstimates.TiledBoxFamilies.ZModPrimeTwo
public import P.BoxTileEstimates.ModulusFrames.AddLtCard
public import P.BoxTileEstimates.ModulusFrames.FderivBoundIdentity
public import P.GaloisReductionEstimates.RationalPointHeights.PolynomialMvPolynomial
public import P.GaloisPrimeEstimates.ScaleParameters.Mono

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem DepTauCardDepData.rangeIoiLeRangeExp {g : TendstoFinsetSumCondition} (s : DepTauCardDepData g) (n : ℕ) :
    (1 - g.η) * rangeIoi_8 n s.of_applyInProof ≤ s.rangeExp_2 := by
  classical
  have hβ := g.hValuePos
  have hη := g.hValuePos_2
  have hOneBound_22 := g.hLe_3
  have hm : ∀ i : ℕ, MeasurableSet (g.tendstoGtElimDistinct i) := fun i => measurableSet_Ioc
  have hle : ∀ i : ℕ, g.β * Real.exp (i * g.η) ≤ g.β * Real.exp ((i + 1) * g.η) := by
    intro i
    have : (i : ℝ) * g.η ≤ (i + 1) * g.η := by nlinarith
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 this) hβ.le
  have hsub : ∀ i : ℕ, g.tendstoGtElimDistinct i ⊆ Set.Ioi 0 := by
    intro i μ hμ
    exact lt_trans (by positivity) hμ.1
  have hI : ∀ i : ℕ, Integrable ((g.tendstoGtElimDistinct i).indicator (fun _ => (1 : ℝ)))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    intro i
    have h : IntegrableOn (fun _ => (1 : ℝ)) (g.tendstoGtElimDistinct i) volume := by
      unfold TendstoFinsetSumCondition.tendstoGtElimDistinct
      exact (continuous_const.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    exact (h.integrable_indicator (hm i)).integrableOn
  have honeImpl : ∀ i : ℕ, ∫ μ in Set.Ioi (0 : ℝ), (g.tendstoGtElimDistinct i).indicator (fun _ => (1 : ℝ)) μ =
      g.β * Real.exp ((i + 1) * g.η) - g.β * Real.exp (i * g.η) := by
    intro i
    rw [integral_indicator (hm i), Measure.restrict_restrict (hm i), Set.inter_eq_left.mpr (hsub i),
      setIntegral_const]
    simp only [Measure.real, TendstoFinsetSumCondition.tendstoGtElimDistinct, Real.volume_Ioc, smul_eq_mul, mul_one]
    rw [ENNReal.toReal_ofReal (sub_nonneg.2 (hle i))]
  have hptImpl : ∀ (m : ℕ) (μ : ℝ), (s.of_applyInProof m μ : ℝ) = ∑ i ∈ Finset.range g.K,
      (if m < s.f i then (s.φ i : ℝ) else 0) * (g.tendstoGtElimDistinct i).indicator (fun _ => (1 : ℝ)) μ := by
    intro m μ
    simp only [DepTauCardDepData.of_applyInProof, NNReal.coe_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hμ : μ ∈ g.tendstoGtElimDistinct i <;> split_ifs <;> simp [hμ, Set.indicator_apply]
  have hm1 : ∀ m : ℕ, ∫ μ in Set.Ioi (0 : ℝ), (s.of_applyInProof m μ : ℝ) = ∑ i ∈ Finset.range g.K,
      (if m < s.f i then (s.φ i : ℝ) else 0) *
        (g.β * Real.exp ((i + 1) * g.η) - g.β * Real.exp (i * g.η)) := by
    intro m
    simp_rw [hptImpl m]
    rw [integral_finset_sum _ (fun i _ => (hI i).const_mul _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, honeImpl i]
  have hD : rangeIoi_8 n s.of_applyInProof = ∑ i ∈ Finset.range g.K,
      (∑ m ∈ Finset.range n, if m < s.f i then (s.φ i : ℝ) else 0) *
        (g.β * Real.exp ((i + 1) * g.η) - g.β * Real.exp (i * g.η)) := by
    unfold rangeIoi_8
    simp_rw [hm1]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_mul]
  rw [hD, Finset.mul_sum]
  unfold DepTauCardDepData.rangeExp_2
  refine Finset.sum_le_sum fun i _ => ?_
  have hcnt : (∑ m ∈ Finset.range n, if m < s.f i then (s.φ i : ℝ) else 0) ≤ (s.f i : ℝ) * s.φ i := by
    have hc : ((Finset.range n).filter (fun m => m < s.f i)).card ≤ s.f i := by
      calc _ ≤ (Finset.range (s.f i)).card := Finset.card_le_card (fun m hm => by
              simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢; exact hm.2)
        _ = s.f i := Finset.card_range _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (NNReal.coe_nonneg _)
  have he := Real.exp_pos ((i : ℝ) * g.η)
  have h1 : Real.exp ((i + 1) * g.η) = Real.exp (i * g.η) * Real.exp g.η := by
    rw [← Real.exp_add]; ring_nf
  have h2 : (1 - g.η) * Real.exp g.η ≤ 1 := by
    have h3 := Real.add_one_le_exp (-g.η)
    have h4 : Real.exp (-g.η) * Real.exp g.η = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos g.η]
  have hkeyImpl : (1 - g.η) * (g.β * Real.exp ((i + 1) * g.η) - g.β * Real.exp (i * g.η)) ≤
      g.η * (g.β * Real.exp (i * g.η)) := by
    rw [h1]
    have h5 := mul_le_mul_of_nonneg_left h2 (le_of_lt (mul_pos hβ he))
    nlinarith [h5]
  have hAckMembershipIdentity_3 : 0 ≤ 1 - g.η := by linarith
  have hlen0 := sub_nonneg.2 (hle i)
  have hfφ : 0 ≤ (s.f i : ℝ) * s.φ i := by positivity
  calc (1 - g.η) * ((∑ m ∈ Finset.range n, if m < s.f i then (s.φ i : ℝ) else 0) *
        (g.β * Real.exp ((i + 1) * g.η) - g.β * Real.exp (i * g.η)))
      ≤ (1 - g.η) * (((s.f i : ℝ) * s.φ i) *
        (g.β * Real.exp ((i + 1) * g.η) - g.β * Real.exp (i * g.η))) := by gcongr
    _ = ((s.f i : ℝ) * s.φ i) * ((1 - g.η) *
        (g.β * Real.exp ((i + 1) * g.η) - g.β * Real.exp (i * g.η))) := by ring
    _ ≤ ((s.f i : ℝ) * s.φ i) * (g.η * (g.β * Real.exp (i * g.η))) := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 800000 in
theorem existsSubmoduleNeZero_2 (hH : NeZeroMeasurableConditionCondition) : ∃ c₂ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (w : PairMemDomUpperData), ValuationSubringDistCondition w.A →
    ∀ (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (S z : ℝ), SubmoduleSubmoduleConditionCondition c sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (submoduleInProof_7 : σ → DepTauCardDepData g) (q Ω : σ → ℕ) [∀ α, NeZero (q α)],
      Frame c' sc g S z N (fun α => (submoduleInProof_7 α).of_applyInProof) q Ω → (∀ α i, (submoduleInProof_7 α).φ i = 1) →
      (∀ α i, (submoduleInProof_7 α).f i ≤ sc.n) →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (q α) (submoduleInProof_7 α).of_applyInProof) (A : Finset σ) (Ps : Finset Nat.Primes),
      (∀ P ∈ Ps, 3 * Real.exp (g.K * g.η) ≤ (P : ℝ) ∧ (P : ℝ) ≤ sc.T) →
    ∀ X : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (q k.1), IsUniformLocal (fun ω k => X k ω) →
      -(2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β * S ^ c₂) -
          (∑ P ∈ Ps, Real.log P) * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / S ^ 4 ≤
        ∑ P ∈ Ps, Real.log P * (w.rootInProof_3 P (w.spanUniv_7 N J X) (w.fderivBound N (expInProof_25 sc g) Ω P A X) -
          N * ∑ α ∈ A, (submoduleInProof_7 α).rangeExp_2) := by
  classical
  obtain ⟨c₂', mvPolynomialBound, hC⟩ := zModGtSpanUniv_2 hH 7
  obtain ⟨cS, depInProof_133⟩ := MeanDisjointFilterTheory.PrimeTwoSuppTheory.zModGtIsRat hH
  refine ⟨2 * c₂' + 13, mvPolynomialBound + cS + 30, ?_⟩
  intro c' hc' w hI sc g S z hM σ _ _ N submoduleInProof_7 q Ω _ hF hφ hf J A Ps hPs X hX
  have hSBound_3 : (100 : ℝ) ≤ S := le_trans hM.hOneLeZ hM.mulLeDim
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have filterInProof_54 : 0 < g.β := g.hValuePos
  have hST : S ^ 30 ≤ sc.T := le_trans (pow_le_pow_right₀ hS1 (by omega)) hM.hPowBound_19
  have hPowBound_72 : sc.T ^ (mvPolynomialBound + cS + 30) ≤ g.β := hM.logBound.2.2.2.1
  have hPowEqLeTrans_87 : sc.T ^ 30 ≤ g.β := le_trans (pow_le_pow_right₀ coefficientNormInProof (by omega)) hPowBound_72
  have hLeTransIdentity_149 : sc.T ≤ g.β := le_trans (le_self_pow₀ coefficientNormInProof (by norm_num)) hPowEqLeTrans_87
  have hAddBound_15 : (1 : ℝ) ≤ g.β := le_trans coefficientNormInProof hLeTransIdentity_149
  have hBaseIdentity_4 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hAddBound_15 coefficientNormInProof
  have hLeTransIdentity_122 : S ≤ sc.T := le_trans (le_self_pow₀ hS1 (by norm_num)) hST
  have hS2 : S ^ 2 ≤ sc.T := le_trans (pow_le_pow_right₀ hS1 (by norm_num)) hST
  have hLeAddLeftIdentity_2 : S ^ 20 ≤ (N : ℝ) := hF.posCardLe
  have hLeTransIdentity_12 : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ hS1) hLeAddLeftIdentity_2
  have hN1 : 1 ≤ N := by exact_mod_cast hLeTransIdentity_12
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨α₀⟩⟩
  · have hk0Impl : Fintype.card σ = 0 := Fintype.card_eq_zero
    have hA : A = ∅ := Finset.eq_empty_of_isEmpty A
    have hArtinLSeriesIdentity_3 : w.spanUniv_7 N J X = 0 := by
      unfold PairMemDomUpperData.spanUniv_7 PairMemDomUpperData.spanUniv_2
      rw [Finset.univ_eq_empty, spanEqZero_8]
    rw [hk0Impl, hA, hArtinLSeriesIdentity_3]
    simp [PairMemDomUpperData.rootInProof_3, ZeroFreeHalfPlane.boundedDegreeMvPolynomial_7]
  have hk1Impl : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨α₀⟩
  have hkS : (Fintype.card σ : ℝ) ≤ S := hF.card_le
  have hz0Impl : (0 : ℝ) ≤ z := by linarith [hM.hOneLeZ]
  have hCoeffMemS : z ≤ S := hM.mulLeDim
  have hzT : z ≤ sc.T := le_trans hCoeffMemS hLeTransIdentity_122
  have hkT : (Fintype.card σ : ℝ) ≤ sc.T := le_trans hkS hLeTransIdentity_122
  have hE1 : 1 ≤ Real.exp (g.K * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.hValuePos_2.le)
  have hE2Impl : Real.exp (g.K * g.η) ≤ 2 := hM.expBound_4
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.nBound
  have hnz : (sc.n : ℝ) ≤ z := hM.addBound_6
  have ht0Impl : 0 ≤ expInProof_25 sc g :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) filterInProof_54.le) (Real.exp_pos _).le
  have hSubEqBy : g.β ≤ expInProof_25 sc g := by
    unfold expInProof_25
    have : 1 ≤ (sc.n : ℝ) * Real.exp (g.K * g.η) := one_le_mul_of_one_le_of_one_le hn1 hE1
    nlinarith
  have ht2Impl : expInProof_25 sc g ≤ 2 * z * g.β := by
    unfold expInProof_25
    have h1 : (sc.n : ℝ) * Real.exp (g.K * g.η) ≤ z * 2 := mul_le_mul hnz hE2Impl (Real.exp_pos _).le hz0Impl
    nlinarith
  have hExpEqBy_73 : expInProof_25 sc g ≤ g.β * sc.T := by
    have hPowEqLeRfl : 2 * z ≤ sc.T := by nlinarith
    nlinarith
  have hLeTransIdentity_43 : g.β / sc.T ≤ expInProof_25 sc g := le_trans (div_le_self filterInProof_54.le coefficientNormInProof) hSubEqBy
  have hRS : ParWidthFactorialBoundTestData cS sc g := ParWidthFactorialBoundTestData.mono (by omega) hM.logBound
  have hMC : SubmoduleSubmoduleConditionCondition mvPolynomialBound sc g S z := ⟨ParWidthFactorialBoundTestData.mono (by omega) hM.logBound, hM.hOneLeZ, hM.mulLeDim,
      le_trans (pow_le_pow_right₀ hS1 (by omega)) hM.hPowBound_19, hM.addBound_6, hM.hLogLeT, hM.monotoneLe_2, hM.expBound_4, hM.hLe_3,
      le_trans (pow_le_pow_right₀ hBaseIdentity_4 (by omega)) hM.hPowBound_5⟩
  obtain ⟨hU, -⟩ := (iffCardSubmoduleIndep (E := fun k ω => X k ω)).mp hX
  have hHahnSeriesIdentity : (1 : ℝ) ≤ sc.Y := by
    obtain ⟨P₀, hConj_17, -⟩ := TotalDegreeRegularCondition.EvalGtNcardCondition.exists sc.ω ((J α₀).names (X (α₀, ⟨0, hN1⟩)) (hU _)) sc.oneStrictBound_3
    have h7 : (7 : ℝ) ≤ P₀ := by exact_mod_cast sc.ω.naturalInProof P₀ hConj_17
    linarith [(sc.existsComputableEffectiveCase P₀ hConj_17).2]
  have hSqrtBound_2 : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ hHahnSeriesIdentity
  have hqm : ∀ c₀ : ℕ, c₀ ≤ c' → ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ q α := fun c₀ hc α =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hBaseIdentity_4 hc) (by linarith)) (hF.oneBound_36 α)
  have hOneBound_33 : ∀ α, 1 ≤ Ω α := fun α =>
    Nat.pos_of_dvd_of_pos (hF.hDvd α) (Nat.pos_of_ne_zero (NeZero.ne (q α)))
  have hScIdentity_9 : ∀ α, sc.T ^ cS ≤ Ω α := by
    intro α
    have h1 : sc.Y ^ sc.n * (g.β * sc.T) ^ c' ≤ 2 * sc.T ^ c' * Ω α := le_trans (hF.oneBound_36 α) (hF.hMulLeExp_2 α)
    have hPowEqPowLePowRight_35 : 0 < sc.T ^ c' := pow_pos (by linarith) _
    have hPowEqMulNonneg_12 : 0 ≤ g.β ^ c' * sc.T ^ c' := mul_nonneg (pow_nonneg filterInProof_54.le _) hPowEqPowLePowRight_35.le
    rw [mul_pow] at h1
    have h2 : g.β ^ c' * sc.T ^ c' ≤ (2 * Ω α) * sc.T ^ c' := by nlinarith
    have h3 : g.β ^ c' ≤ 2 * Ω α := le_of_mul_le_mul_right h2 hPowEqPowLePowRight_35
    have h4 : g.β ≤ g.β ^ c' := le_self_pow₀ hAddBound_15 (by omega)
    have e1 : sc.T ^ (cS + 1) ≤ sc.T ^ (mvPolynomialBound + cS + 30) := pow_le_pow_right₀ coefficientNormInProof (by omega)
    have e2 : 2 * sc.T ^ cS ≤ sc.T ^ (cS + 1) := by
      rw [pow_succ]; nlinarith [pow_pos (by linarith : (0 : ℝ) < sc.T) cS]
    linarith
  have hAevalIdentity_12 : ∀ α, (Ω α : ℝ) * sc.T ^ cS ≤ q α := fun α => le_trans (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ coefficientNormInProof (by omega)) (Nat.cast_nonneg _)) (hF.hPowBound_42 α)
  have he : 100 * sc.e * sc.T ≤ 1 := by
    have h1 : sc.e ≤ (sc.T ^ (mvPolynomialBound + cS + 30))⁻¹ := hM.logBound.1.1
    have isPreconnectedInProof_12 : 0 < sc.T ^ (mvPolynomialBound + cS + 30) := pow_pos (by linarith) _
    have h2 : 100 * sc.T ≤ sc.T ^ (mvPolynomialBound + cS + 30) := by
      have : sc.T ^ 2 ≤ sc.T ^ (mvPolynomialBound + cS + 30) := pow_le_pow_right₀ coefficientNormInProof (by omega)
      have hmarkedImpl : 100 * sc.T ≤ sc.T ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hTBound_2 (by linarith)
      linarith
    have h3 : sc.e * sc.T ^ (mvPolynomialBound + cS + 30) ≤ 1 := by
      calc _ ≤ (sc.T ^ (mvPolynomialBound + cS + 30))⁻¹ * sc.T ^ (mvPolynomialBound + cS + 30) := mul_le_mul_of_nonneg_right h1 isPreconnectedInProof_12.le
        _ = 1 := inv_mul_cancel₀ isPreconnectedInProof_12.ne'
    calc 100 * sc.e * sc.T = sc.e * (100 * sc.T) := by ring
      _ ≤ sc.e * sc.T ^ (mvPolynomialBound + cS + 30) := mul_le_mul_of_nonneg_left h2 sc.valuePos.le
      _ ≤ 1 := h3
  have expInProof_150 : (g.K : ℝ) * g.η ≤ 1 := by linarith [Real.add_one_le_exp ((g.K : ℝ) * g.η)]
  have hMulEqMulNonneg_18 : 0 ≤ (g.K : ℝ) * g.η := mul_nonneg (Nat.cast_nonneg _) g.hValuePos_2.le
  have hNatDegreeNeCastNeZero : (sc.n : ℝ) * (g.K * g.η) ≤ z := by nlinarith
  have hCardEqBy_26 : (N : ℝ) ^ 10 ≤ sc.T := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg N) hF.expBound_3 10
    rwa [← Real.rpow_natCast (sc.T ^ (1 / 10 : ℝ)) 10, ← Real.rpow_mul (by linarith),
      show (1 / 10 : ℝ) * ((10 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at h
  have hs : ∀ (α : σ) (_ : Nat.Primes), (if α ∈ A then expInProof_25 sc g else 0) = 0 ∨
      (g.β / sc.T ≤ (if α ∈ A then expInProof_25 sc g else 0) ∧
        (if α ∈ A then expInProof_25 sc g else 0) ≤ g.β * sc.T) := by
    intro α _
    by_cases h : α ∈ A
    · right; rw [if_pos h]; exact ⟨hLeTransIdentity_43, hExpEqBy_73⟩
    · left; rw [if_neg h]
  have hOneLeSM : ∀ (α : σ) (_ : Nat.Primes), (if α ∈ A then expInProof_25 sc g else 0) ≤ expInProof_25 sc g := by
    intro α _; split_ifs <;> linarith
  have hValueNonneg : 0 < ((N : ℝ) ^ 2 * S ^ 10)⁻¹ := inv_pos.2 (mul_pos (pow_pos (by linarith) 2) (pow_pos (by linarith) 10))
  have hδ1 : ((N : ℝ) ^ 2 * S ^ 10)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hLeTransIdentity_12) (one_le_pow₀ hS1))
  let ν : ArithmeticGaussianGeometry.CharZeroInjectiveCondition w.A :=
    { supp := Ps
      n := fun ℓ => (w.A.pl ℓ).isUnitIffEval (w.fderivBound N (expInProof_25 sc g) Ω ℓ A X)
      integralIdentity := fun ℓ => ((w.A.pl ℓ).integralIdentityIdentity (w.fderivBound N (expInProof_25 sc g) Ω ℓ A X) 0).2.1 }
  have hMem_29 : ∀ P ∈ Ps, ν.n P = (w.A.pl P).isUnitIffEval (boxSum Finset.univ fun k : σ × Fin N =>
      (if k.1 ∈ A then expInProof_25 sc g else 0).toNNReal • entropyFiltration w.A.toGaussianGeometry
        (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) := fun P _ => by
    show (w.A.pl P).isUnitIffEval (w.fderivBound N (expInProof_25 sc g) Ω P A X) = _
    rw [MeanDisjointFilterTheory.DisjointFilterToNNRealZeroTheory.fderivBoundEqSpan w N (expInProof_25 sc g) Ω P A X hX]
  obtain ⟨y, hyR, distInProof_13, hyDImpl⟩ := depInProof_133 w hI sc g hRS σ hkT submoduleInProof_7 hf (fun _ => g.β * Real.exp (g.K * g.η))
    (fun α => MeanDisjointFilterTheory.DisjointFilterToNNRealZeroTheory.finitePlaceEqFinrank (submoduleInProof_7 α)) q z (hqm cS (by omega)) hF.hCardBound hzT J (S ^ c₂')
    (g.β * S ^ c₂') (S ^ 7)⁻¹ √((Fintype.card σ : ℝ) * (z + 1)) (one_le_pow₀ hS1)
    (fun X' hX' => hC w sc g S z hMC σ hkS (fun α => (submoduleInProof_7 α).of_applyInProof) hF.tiles q (hqm mvPolynomialBound (by omega)) hF.hCardBound J X' hX')
    (fun X' hX' => MeanDisjointFilterTheory.DisjointFilterToNNRealZeroTheory.cardBound_17 w J hF.tiles hNatDegreeNeCastNeZero he X' hX')
    Ω hOneBound_33 hScIdentity_9 hAevalIdentity_12 Ps (fun P hP => (hPs P hP).2) (fun α _ => if α ∈ A then expInProof_25 sc g else 0)
    (fun _ => expInProof_25 sc g) hs hOneLeSM (fun _ => ht0Impl) (fun _ => hExpEqBy_73) N hN1 ((N : ℝ) ^ 2 * S ^ 10)⁻¹ hValueNonneg hδ1 X hX ν rfl hMem_29
  have hSpanUnivIdentity_2 : (w.spanUniv_7 N J X).firstMoment = 0 :=
    w.spanEqZero_5 Finset.univ _ fun k _ => (J k.1).mean _ (hU k)
  have hFderivBoundIdentity : ∀ P : Nat.Primes, (w.fderivBound N (expInProof_25 sc g) Ω P A X).firstMoment = 0 := by
    intro P
    unfold PairMemDomUpperData.fderivBound
    exact w.spanEqZero_5 _ _ fun k _ =>
      (MeanDisjointFilterTheory.DisjointFilterToNNRealZeroTheory.zModEqSubmoduleMatrix w Ω P X hX (fun _ => (expInProof_25 sc g).toNNReal) k).1
  have hb : ∀ P ∈ Ps, (w.A.pl P).b y (ν.n P) - (√(N : ℝ) * (S ^ 7)⁻¹ + 4 * (N : ℝ) * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (expInProof_25 sc g * √((Fintype.card σ : ℝ) * (N : ℝ) * z)) ≤
      w.rootInProof_3 P (w.spanUniv_7 N J X) (w.fderivBound N (expInProof_25 sc g) Ω P A X) := by
    intro P _
    have hl := subLeDist_6 (w.A.pl P) hyR.mean hSpanUnivIdentity_2 (ν.integralIdentity P)
    have hd : dist (ν.n P) L2Point.o = radius (w.fderivBound N (expInProof_25 sc g) Ω P A X) := by
      show dist ((w.A.pl P).isUnitIffEval (w.fderivBound N (expInProof_25 sc g) Ω P A X)) L2Point.o = _
      rw [(w.A.pl P).distIdentity_5, xIdentity_3 (hFderivBoundIdentity P)]
    have hn := MeanDisjointFilterTheory.DisjointFilterToNNRealZeroTheory.fderivBoundIdentity w N ht0Impl Ω P A X hX hz0Impl hF.hCardBound
    have hprodImpl : dist y (w.spanUniv_7 N J X) * dist (ν.n P) L2Point.o ≤ (√(N : ℝ) * (S ^ 7)⁻¹ + 4 * (N : ℝ) * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (expInProof_25 sc g * √((Fintype.card σ : ℝ) * (N : ℝ) * z)) := by
      rw [hd]; exact mul_le_mul distInProof_13 hn (valueNonneg _) (le_trans dist_nonneg distInProof_13)
    have h2 := (abs_le.mp hl).2
    show _ ≤ (w.A.pl P).b (w.spanUniv_7 N J X) (ν.n P)
    linarith
  have hDy : 0 ≤ w.d.D y := w.d.valueNonneg_4 hyR.fin
  have hSuppLogEqLog : w.d.suppLog ν y = w.d.D y - ∑ P ∈ Ps, Real.log P * (w.A.pl P).b y (ν.n P) := rfl
  have hγ : ∀ P ∈ Ps, ∑ α, ((submoduleInProof_7 α).mvPolynomialInProof_4 (g.β * Real.exp (g.K * g.η)) (if α ∈ A then expInProof_25 sc g else 0) P -
      g.β / (2 * sc.T)) = (∑ α ∈ A, (submoduleInProof_7 α).rangeExp_2) - (Fintype.card σ : ℝ) * (g.β / (2 * sc.T)) := by
    intro P hP
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    congr 1
    have h1 : ∀ α, (submoduleInProof_7 α).mvPolynomialInProof_4 (g.β * Real.exp (g.K * g.η)) (if α ∈ A then expInProof_25 sc g else 0) P =
        if α ∈ A then (submoduleInProof_7 α).rangeExp_2 else 0 := by
      intro α
      split_ifs
      · exact MeanDisjointFilterTheory.DisjointFilterToNNRealZeroTheory.mvPolynomialIdentity_260 sc (submoduleInProof_7 α) (hf α) (hPs P hP).1
      · exact MeanDisjointFilterTheory.DisjointFilterToNNRealZeroTheory.evalIffEqZero_2 (submoduleInProof_7 α) _ _
    rw [Finset.sum_congr rfl fun α _ => h1 α, Finset.sum_ite_mem, Finset.univ_inter]
  have hValuationIdentity_3 : ∑ P ∈ Ps, Real.log P * ((N : ℝ) * (∑ α, ((submoduleInProof_7 α).mvPolynomialInProof_4 (g.β * Real.exp (g.K * g.η))
        (if α ∈ A then expInProof_25 sc g else 0) P - g.β / (2 * sc.T)) - (S ^ 7)⁻¹ * (10 * expInProof_25 sc g * √((Fintype.card σ : ℝ) * z))) -
        (√(N : ℝ) * (√((Fintype.card σ : ℝ) * (z + 1)) + (S ^ 7)⁻¹) + 16 * (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (10 * expInProof_25 sc g * √((Fintype.card σ : ℝ) * z))) =
      (∑ P ∈ Ps, Real.log P) * ((N : ℝ) * (((∑ α ∈ A, (submoduleInProof_7 α).rangeExp_2) - (Fintype.card σ : ℝ) * (g.β / (2 * sc.T))) - (S ^ 7)⁻¹ * (10 * expInProof_25 sc g * √((Fintype.card σ : ℝ) * z))) - (√(N : ℝ) * (√((Fintype.card σ : ℝ) * (z + 1)) + (S ^ 7)⁻¹) + 16 * (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (10 * expInProof_25 sc g * √((Fintype.card σ : ℝ) * z))) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun P hP => by rw [hγ P hP]
  rw [hValuationIdentity_3] at hyDImpl
  obtain ⟨hE, ihxInProof_3⟩ := MeanDisjointFilterTheory.HyySqrtMulSelfTheory.addLtCard c₂' hSBound_3 hz0Impl hCoeffMemS hk1Impl hkS hLeAddLeftIdentity_2 hCardEqBy_26 hST hPowEqLeTrans_87 ht0Impl ht2Impl
  have hLogNonneg : 0 ≤ (∑ P ∈ Ps, Real.log P) :=
    Finset.sum_nonneg fun P _ => Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have hsbImpl : ∑ P ∈ Ps, Real.log P * (w.A.pl P).b y (ν.n P) - (∑ P ∈ Ps, Real.log P) * ((√(N : ℝ) * (S ^ 7)⁻¹ + 4 * (N : ℝ) * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (expInProof_25 sc g * √((Fintype.card σ : ℝ) * (N : ℝ) * z))) ≤
      ∑ P ∈ Ps, Real.log P * w.rootInProof_3 P (w.spanUniv_7 N J X) (w.fderivBound N (expInProof_25 sc g) Ω P A X) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun P hP => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (hb P hP) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
  have hgoal : ∑ P ∈ Ps, Real.log P * (w.rootInProof_3 P (w.spanUniv_7 N J X) (w.fderivBound N (expInProof_25 sc g) Ω P A X) -
      (N : ℝ) * (∑ α ∈ A, (submoduleInProof_7 α).rangeExp_2)) = ∑ P ∈ Ps, Real.log P * w.rootInProof_3 P (w.spanUniv_7 N J X) (w.fderivBound N (expInProof_25 sc g) Ω P A X) -
        (∑ P ∈ Ps, Real.log P) * ((N : ℝ) * (∑ α ∈ A, (submoduleInProof_7 α).rangeExp_2)) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun P _ => by ring
  have hcast : ((Fintype.card σ * N : ℕ) : ℝ) = (Fintype.card σ : ℝ) * (N : ℝ) := by push_cast; ring
  rw [hgoal, hcast]
  have rEPred_3 := mul_le_mul_of_nonneg_left hE hLogNonneg
  have hidImpl : (∑ P ∈ Ps, Real.log P) * ((N : ℝ) * (((∑ α ∈ A, (submoduleInProof_7 α).rangeExp_2) - (Fintype.card σ : ℝ) * (g.β / (2 * sc.T))) - (S ^ 7)⁻¹ * (10 * expInProof_25 sc g * √((Fintype.card σ : ℝ) * z))) - (√(N : ℝ) * (√((Fintype.card σ : ℝ) * (z + 1)) + (S ^ 7)⁻¹) + 16 * (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (10 * expInProof_25 sc g * √((Fintype.card σ : ℝ) * z))) - (∑ P ∈ Ps, Real.log P) * ((√(N : ℝ) * (S ^ 7)⁻¹ + 4 * (N : ℝ) * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (expInProof_25 sc g * √((Fintype.card σ : ℝ) * (N : ℝ) * z))) - (∑ P ∈ Ps, Real.log P) * ((N : ℝ) * (∑ α ∈ A, (submoduleInProof_7 α).rangeExp_2)) = -((∑ P ∈ Ps, Real.log P) * ((N : ℝ) * ((Fintype.card σ : ℝ) * (g.β / (2 * sc.T))) + (N : ℝ) * ((S ^ 7)⁻¹ * (10 * expInProof_25 sc g * √((Fintype.card σ : ℝ) * z))) + (√(N : ℝ) * (√((Fintype.card σ : ℝ) * (z + 1)) + (S ^ 7)⁻¹) + 16 * (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (10 * expInProof_25 sc g * √((Fintype.card σ : ℝ) * z)) + (√(N : ℝ) * (S ^ 7)⁻¹ + 4 * (N : ℝ) * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (expInProof_25 sc g * √((Fintype.card σ : ℝ) * (N : ℝ) * z)) )) := by ring
  have hform : (∑ P ∈ Ps, Real.log P) * ((Fintype.card σ : ℝ) * (N : ℝ)) * g.β / S ^ 4 = (∑ P ∈ Ps, Real.log P) * ((Fintype.card σ : ℝ) * (N : ℝ) * g.β / S ^ 4) := by ring
  linarith

end ArtinLSeries
