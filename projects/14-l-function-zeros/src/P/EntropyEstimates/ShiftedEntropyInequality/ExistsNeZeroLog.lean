module

public import P.EntropyEstimates.ShiftedEntropyInequality.ScInvAnti
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.EntropyEstimates.ShiftedEntropyInequality.ExistsNeZeroLog2
public import P.GaloisReductionEstimates.PrimeDigitCones.MoveIsRat
public import P.EntropyEstimates.ShiftedEntropyInequality.PadicAlgClMono

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.InvLeCommSqrtEqRpowTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

private theorem leTransSumLeSum {m : ℕ} {K K' : ℝ} (hK : K' ≤ K) {Q : Fin (m + 1) → ℕ} (h : UnivFilterCondition_2 K Q) :
    UnivFilterCondition_2 K' Q := by
  intro i
  refine le_trans (Finset.sum_le_sum fun l _ => ?_) (h i)
  have : (0 : ℝ) ≤ ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l := by positivity
  exact mul_le_mul_of_nonneg_left hK this

private theorem sqrtBound_4 {G m σ : ℝ} (hG : 10 ^ 4 ≤ G) (realInProof_59 : m ≤ G) (hσ : 1 ≤ σ)
    (hPowBound_95 : σ ≤ 3 * G ^ 3) :
    G ^ 10 + 20 * (5 * m) * σ * (1 + Real.log (σ / (1 / (2 * G ^ 10)))) + 2 * (1 / (8 * (2 * G ^ 10)))
      ≤ 2 * G ^ 10 := by
  have hG0Impl : 0 < G := by linarith
  have hG1Impl : (1 : ℝ) ≤ G := by linarith
  have hPowEqLeTrans_13 : 0 < G ^ 10 := by positivity
  have hx : σ / (1 / (2 * G ^ 10)) = σ * (2 * G ^ 10) := by field_simp
  have hx0 : 0 < σ * (2 * G ^ 10) := by positivity
  have hLamIdentity_2 : σ * (2 * G ^ 10) ≤ G ^ 14 := by
    have h1 : σ * (2 * G ^ 10) ≤ 3 * G ^ 3 * (2 * G ^ 10) := mul_le_mul_of_nonneg_right hPowBound_95 (by positivity)
    have h2 : 3 * G ^ 3 * (2 * G ^ 10) = 6 * G ^ 13 := by ring
    have h3 : 6 * G ^ 13 ≤ G * G ^ 13 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h4 : G * G ^ 13 = G ^ 14 := by ring
    linarith
  have differentiableOnEqExp : Real.log (σ / (1 / (2 * G ^ 10))) ≤ 14 * G := by
    rw [hx]
    calc Real.log (σ * (2 * G ^ 10)) ≤ Real.log (G ^ 14) := Real.log_le_log hx0 hLamIdentity_2
      _ = 14 * Real.log G := by rw [Real.log_pow]; norm_num
      _ ≤ 14 * G := by linarith [Real.log_le_sub_one_of_pos hG0Impl]
  have hLogNonneg : 0 ≤ Real.log (σ / (1 / (2 * G ^ 10))) := by
    rw [hx]; apply Real.log_nonneg
    exact one_le_mul_of_one_le_of_one_le hσ (by have := one_le_pow₀ (n := 10) hG1Impl; linarith)
  have hA : 20 * (5 * m) * σ ≤ 300 * G ^ 4 := by
    have : m * σ ≤ G * (3 * G ^ 3) := mul_le_mul realInProof_59 hPowBound_95 (by linarith) hG0Impl.le
    nlinarith
  have hB : 20 * (5 * m) * σ * (1 + Real.log (σ / (1 / (2 * G ^ 10)))) ≤ 300 * G ^ 4 * (15 * G) := by
    apply mul_le_mul hA (by linarith) (by linarith) (by positivity)
  have mvPolynomialInProof_45 : (10 : ℝ) ^ 20 ≤ G ^ 5 := by
    have := pow_le_pow_left₀ (by norm_num) hG 5
    norm_num at this ⊢; linarith
  have hC : 300 * G ^ 4 * (15 * G) ≤ G ^ 10 / 2 := by
    have e1 : 300 * G ^ 4 * (15 * G) = 4500 * G ^ 5 := by ring
    have e2 : G ^ 10 = G ^ 5 * G ^ 5 := by ring
    rw [e1, e2]; nlinarith
  have hD : 2 * (1 / (8 * (2 * G ^ 10))) ≤ G ^ 10 / 2 := by
    have : 2 * (1 / (8 * (2 * G ^ 10))) ≤ 1 := by
      rw [div_eq_mul_inv]; have : (8 * (2 * G ^ 10))⁻¹ ≤ 1 / 2 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    nlinarith
  linarith

private theorem exceptionalLeLogHeight {G : ℝ} (hG : 10 ^ 4 ≤ G) :
    G ^ 10 + (2 * G ^ 10) ^ 6 * Real.log ((2 * G ^ 10) ^ 8) ≤ G ^ 64 := by
  have hG0Impl : 0 < G := by linarith
  have hG1Impl : (1 : ℝ) ≤ G := by linarith
  have h2 : 2 * G ^ 10 ≤ G ^ 11 := by
    have : 2 * G ^ 10 ≤ G * G ^ 10 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have e : G * G ^ 10 = G ^ 11 := by ring
    linarith
  have differentiableOnEqExp : Real.log ((2 * G ^ 10) ^ 8) ≤ 88 * G := by
    rw [Real.log_pow]
    have : Real.log (2 * G ^ 10) ≤ Real.log (G ^ 11) := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at this
    have hl := Real.log_le_sub_one_of_pos hG0Impl
    push_cast at this ⊢
    nlinarith
  have hp : (2 * G ^ 10) ^ 6 = 64 * G ^ 60 := by ring
  have hp0 : 0 ≤ (2 * G ^ 10) ^ 6 := by positivity
  have hG3 : (10 : ℝ) ^ 12 ≤ G ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hG 3
    norm_num at this ⊢; linarith
  calc G ^ 10 + (2 * G ^ 10) ^ 6 * Real.log ((2 * G ^ 10) ^ 8)
      ≤ G ^ 10 + 64 * G ^ 60 * (88 * G) := by rw [hp] at hp0 ⊢; nlinarith
    _ ≤ G ^ 64 := by
      have e1 : G ^ 64 = G ^ 61 * G ^ 3 := by ring
      have e2 : G ^ 10 ≤ G ^ 61 := pow_le_pow_right₀ hG1Impl (by norm_num)
      have e3Impl : 0 ≤ G ^ 61 := by positivity
      have e4 : 64 * G ^ 60 * (88 * G) = 5632 * G ^ 61 := by ring
      rw [e1, e4]; nlinarith

private theorem numberFieldNonneg {T G m : ℝ} (hT : 10 ^ 8 ≤ T) (hIndepGt : T ≤ G) (hMulLeT : m ≤ T) :
    100 / T + 5 * m * (1 / (2 * G ^ 10)) + 3 * (1 / (8 * (2 * G ^ 10))) ≤ T ^ (-((1 / 3 : ℝ) ^ 4)) := by
  have hT0Impl : 0 < T := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have hG1Impl : (1 : ℝ) ≤ G := by linarith
  have hPowEqLeTrans_13 : T ^ 3 ≤ G ^ 10 := by
    have h1 : T ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ hT0Impl.le hIndepGt 3
    have h2 : G ^ 3 ≤ G ^ 10 := pow_le_pow_right₀ hG1Impl (by norm_num)
    linarith
  have coefficientNormMvPolynomial : 5 * T ^ 2 ≤ T ^ 3 := by
    have e : T ^ 3 = T * T ^ 2 := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hPowEqBy_418 : m * T ≤ T ^ 2 := by
    have e : T ^ 2 = T * T := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right hMulLeT hT0Impl.le
  have a1 : 5 * m * (1 / (2 * G ^ 10)) ≤ 1 / T := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) hT0Impl]
    nlinarith
  have a2 : 3 * (1 / (8 * (2 * G ^ 10))) ≤ 1 / T := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) hT0Impl]
    nlinarith
  have h1 : T ^ (-(1 / 2 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 4)) :=
    Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have h2 : T ^ (-(1 / 2 : ℝ)) = (Real.sqrt T)⁻¹ := by
    rw [Real.rpow_neg hT0Impl.le, ← Real.sqrt_eq_rpow]
  set t := Real.sqrt T with htdef
  have httImpl : t * t = T := Real.mul_self_sqrt hT0Impl.le
  have ht0Impl : 0 < t := Real.sqrt_pos.mpr hT0Impl
  have ht : 102 ≤ t := by nlinarith
  have h3 : 100 / T + 1 / T + 1 / T ≤ t⁻¹ := by
    have e : 100 / T + 1 / T + 1 / T = 102 / T := by ring
    rw [e, ← httImpl, div_le_iff₀ (by positivity)]
    field_simp
    linarith
  linarith

theorem existsNeZeroLog_16 : ∃ c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), padicAlgCl c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ κ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (ϖ : ℝ≥0) (R' : ℕ), sc.T ≤ ϖ → (ϖ : ℝ) ≤ g.β * sc.T → (ϖ : ℝ) * sc.G ^ 2 ≤ R' →
      (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], UnivFilterCondition_2 ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (K : ∀ i, w.AtTopMeasureCondition sc (Q i) a) (B : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q), IsUniformLocal B →
      w.IsHomogeneousSubalgebraCondition ((famInProof_10 (κ := κ) ϖ R' K).Y B) (sc.G ^ 64) (sc.G ^ 64) (ResidueFamilyEstimates.oneInProof sc 4) := by
  obtain ⟨c₀, hc₀⟩ := ArtinLSeries.Filter.MeasureTheoryBigOperatorsTheory_2.existsNeZeroLog_3
  refine ⟨c₀ + 13000, ?_⟩
  intro w sc g hMaxEqBy_2 Θ hΘ hPowBound_3 κ m hm hMBound_6 hLe_51 ϖ R' hLe_57 hScEqBy_2 realInProof_107 realInProof_110 Q _ hQ hLogEqMulLeMulOfNonnegLeft a K B hB
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hIndepGt : sc.T ≤ sc.G := sc.maxBound
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  have hPowEqPowLePowRight_150 : Θ ^ c₀ ≤ sc.T := (pow_le_pow_right₀ hOneStrictBound_2 (by omega)).trans hPowBound_3
  have hderivPowAt : (10 : ℝ) ^ 8 ≤ sc.T := by
    have h1 : Θ ^ 4 ≤ Θ ^ (c₀ + 13000) := pow_le_pow_right₀ hOneStrictBound_2 (by omega)
    have h2 : (100 : ℝ) ^ 4 ≤ Θ ^ 4 := pow_le_pow_left₀ (by norm_num) hΘ 4
    norm_num at h2 ⊢; linarith
  have subgroupInProof_13 : (10 : ℝ) ^ 4 ≤ sc.G := by linarith
  have hG0Impl : 0 < sc.G := by linarith
  have hG1Impl : (1 : ℝ) ≤ sc.G := by linarith
  have hByIdentity_514 : Θ ≤ sc.T := by
    have : Θ ≤ Θ ^ (c₀ + 13000) := le_self_pow₀ hOneStrictBound_2 (by omega)
    linarith
  have hMonoIdentity_50 : padicAlgCl c₀ sc g := hMaxEqBy_2.mono (by omega)
  have hPowIdentity_101 : UnivFilterCondition_2 ((g.β * sc.T) ^ c₀) Q :=
    leTransSumLeSum (pow_le_pow_right₀ hMaxEqBy_2.oneLeMul (by omega)) hQ
  obtain ⟨hA, -⟩ := hc₀ w sc g hMonoIdentity_50 Θ hΘ hPowEqPowLePowRight_150 κ m hm hMBound_6 hLe_51 ϖ R' hLe_57 hScEqBy_2 realInProof_107 realInProof_110 Q hPowIdentity_101 hLogEqMulLeMulOfNonnegLeft a K B hB
  set G := sc.G with hGdef
  set S₁ : ℝ := 2 * G ^ 10 with hS₁
  set σ : ℝ := 1 + (κ : ℝ) * ((m : ℝ) + 1) * sc.T ^ (1 / 1000 : ℝ) with hRoots_5
  have hL0Impl : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hT0Impl.le _
  have hLogBound_47 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ sc.T) (by norm_num : (1 / 1000 : ℝ) ≤ 1)
    simpa using this
  have hσ1 : 1 ≤ σ := by have : (0 : ℝ) ≤ (κ : ℝ) * ((m : ℝ) + 1) * sc.T ^ (1 / 1000 : ℝ) := by positivity
                         linarith
  have hPowBound_95 : σ ≤ 3 * G ^ 3 := by
    have hk : (κ : ℝ) ≤ sc.T := hLe_51.trans hByIdentity_514
    have hm1 : (m : ℝ) + 1 ≤ 2 * sc.T := by linarith
    have h1 : (κ : ℝ) * ((m : ℝ) + 1) * sc.T ^ (1 / 1000 : ℝ) ≤ sc.T * (2 * sc.T) * sc.T := by
      apply mul_le_mul (mul_le_mul hk hm1 (by positivity) hT0Impl.le) hLogBound_47 hL0Impl (by positivity)
    have h2 : sc.T * (2 * sc.T) * sc.T ≤ 2 * G ^ 3 := by
      have : sc.T ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ hT0Impl.le hIndepGt 3
      nlinarith
    have h3 : (1 : ℝ) ≤ G ^ 3 := one_le_pow₀ hG1Impl
    linarith
  have hcard : Real.log (Fintype.card (AffineHeightSubfieldCondition (κ := κ) Q)) ≤ σ ^ 2 := by
    have h1 : (Fintype.card (AffineHeightSubfieldCondition (κ := κ) Q) : ℝ) = ∏ α : matrixInProof_2 κ m, (Q α.2 : ℝ) := by
      simp [AffineHeightSubfieldCondition, Fintype.card_pi, ZMod.card]
    rw [h1, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (Q α.2))]
    have h2 : ∑ α : matrixInProof_2 κ m, Real.log (Q α.2) ≤ ∑ _α : matrixInProof_2 κ m, sc.T ^ (1 / 1000 : ℝ) :=
      Finset.sum_le_sum fun α _ => (hLogEqMulLeMulOfNonnegLeft α.2).trans (by linarith)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul] at h2
    push_cast at h2
    nlinarith
  have hS0 : 0 < S₁ := by positivity
  have liftInProof_38 : G ≤ G ^ 3 := le_self_pow₀ hG1Impl (by norm_num)
  have hG3 : (10 : ℝ) ^ 12 ≤ G ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) subgroupInProof_13 3
    norm_num at this ⊢; linarith
  have hPowEqBy_414 : 4 * G ^ 3 ≤ G ^ 10 := by
    have e : G ^ 10 = G ^ 7 * G ^ 3 := by ring
    have h7 : G ≤ G ^ 7 := le_self_pow₀ hG1Impl (by norm_num)
    rw [e]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have frameInProof_11 : 8 * G ^ 3 ≤ S₁ := by rw [hS₁]; linarith
  have hr : FamilyOperations.OneDivLeOneDivOfLeCoeNonnegTheory.ParWidthFactorialBoundTestData (S₁ ^ 8) S₁ (1 / S₁) := by
    refine ⟨?_, le_rfl, ?_, ?_, ⟨sc.ω, ?_⟩⟩
    · linarith
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    · rw [div_le_one (by positivity)]; linarith
    · have h1 : S₁ ^ 8 ≤ G ^ 81 := by
        have e : G ^ 81 = G * (G ^ 10) ^ 8 := by ring
        have e2 : S₁ ^ 8 = 2 ^ 8 * (G ^ 10) ^ 8 := by rw [hS₁]; ring
        rw [e, e2]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h2 : (S₁ ^ 8) ^ 140 ≤ (G ^ 81) ^ 140 := pow_le_pow_left₀ (by positivity) h1 140
      have h3 : (G ^ 81) ^ 140 ≤ G ^ (c₀ + 13000) := by
        rw [← pow_mul]; exact pow_le_pow_right₀ hG1Impl (by omega)
      exact h2.trans (h3.trans hMaxEqBy_2.hPowBound)
  have hθ : ((5 * (m : ℝ≥0) : ℝ≥0) : ℝ) ≤ S₁ := by
    push_cast
    have : (m : ℝ) ≤ G := hMBound_6.trans (hByIdentity_514.trans hIndepGt)
    linarith
  have realInProof_59 : (m : ℝ) ≤ G := hMBound_6.trans (hByIdentity_514.trans hIndepGt)
  have hR := sqrtBound_4 subgroupInProof_13 realInProof_59 hσ1 hPowBound_95
  have key := FamilyOperations.OneDivLeOneDivOfLeCoeNonnegTheory.logInProof_43 hr (η := 1 / (8 * S₁)) le_rfl
    (by rw [div_le_one (by positivity)]; linarith) hB
    ((famInProof_3 ϖ R' fun v => famInProof_7 (κ := κ) K v).fix B hB) (5 * (m : ℝ≥0)) hθ hσ1 (by linarith) hcard hA
    (by push_cast; linarith)
    (by have : G ^ 10 ≤ S₁ ^ 8 / 4 := by
          have e : S₁ ^ 8 / 4 = 64 * (G ^ 10) ^ 8 := by rw [hS₁]; ring
          rw [e]; nlinarith [one_le_pow₀ (n := 10) hG1Impl, one_le_pow₀ (n := 7) (one_le_pow₀ (n := 10) hG1Impl),
            (by ring : (G ^ 10) ^ 8 = G ^ 10 * (G ^ 10) ^ 7)]
        exact this)
  refine PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono w key ?_ ?_ ?_
  · push_cast
    have : S₁ ≤ G ^ 64 := by
      have e : G ^ 64 = G ^ 54 * G ^ 10 := by ring
      have hLogEqLogLeSubOneOfPos : G ≤ G ^ 54 := le_self_pow₀ hG1Impl (by norm_num)
      rw [hS₁, e]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  · exact exceptionalLeLogHeight subgroupInProof_13
  · push_cast
    exact numberFieldNonneg hderivPowAt hIndepGt (hMBound_6.trans hByIdentity_514)

end ArtinLSeries.Filter.InvLeCommSqrtEqRpowTheory
