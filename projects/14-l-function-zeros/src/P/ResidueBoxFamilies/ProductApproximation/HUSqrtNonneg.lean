module

public import P.ResidueBoxFamilies.OrderReduction.OrderReductionHypotheses
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxFamilies.OrderReduction.PadicAlgCl
public import P.ResidueBoxFamilies.UniformVariables.ActGt

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxShearEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

theorem padicAlgCl.mono {c c' : ℕ} {Θ : ℝ} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {M : ℕ} (hc : c ≤ c') (hE : padicAlgCl c' Θ sc h η M) :
    padicAlgCl c Θ sc h η M := by
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hE.subfieldIdentity_2.1
  have h10Impl : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
  have hExpBound_10 : (10 : ℝ) ≤ sc.T := h10Impl.trans hT
  have coefficientNormInProof : 1 ≤ sc.T := le_trans (by norm_num) hExpBound_10
  have hT0Impl : 0 < sc.T := lt_of_lt_of_le (by norm_num) hExpBound_10
  have coefficientNormMvPolynomial : Real.exp 1 ≤ sc.T := (Real.exp_one_lt_d9.trans (by norm_num)).le.trans hExpBound_10
  have hΘ : 1 ≤ Θ := by
    have h1 : Real.log (Real.exp 1) ≤ Real.log sc.T := Real.log_le_log (Real.exp_pos 1) coefficientNormMvPolynomial
    rw [Real.log_exp] at h1
    exact h1.trans hE.logBound_22
  have hh : 1 ≤ h := (one_le_pow₀ coefficientNormInProof).trans hE.maxBound
  have hhT : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hh coefficientNormInProof
  have hG : 1 ≤ sc.G := (one_le_pow₀ hhT).trans hE.hPowBound_5
  have hinv : (sc.T ^ c')⁻¹ ≤ (sc.T ^ c)⁻¹ := inv_anti₀ (pow_pos hT0Impl c) (pow_le_pow_right₀ coefficientNormInProof hc)
  refine ⟨hE.subfieldIdentity_2, ?_, hE.hLe_13, ?_, ?_, hE.realInProof_7, ?_, hE.powBoundInProof_17, ?_, ?_, ?_, hE.hCardLePow, hE.hValuePos_2, ?_, hE.logBound_22,
    hE.hLogBound_13, hE.hLogBound_7, hE.hPowBound_8, ?_⟩
  · exact hE.addLeLog.trans hinv
  · exact (pow_le_pow_right₀ hhT hc).trans hE.mulBoundInProof_2
  · exact (pow_le_pow_right₀ hhT hc).trans hE.hPowBound
  · intro P hP
    obtain ⟨h1, h2⟩ := hE.thin P hP
    exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_left (by linarith only [hinv]) (Nat.cast_nonneg _))⟩
  · exact (pow_le_pow_right₀ hhT hc).trans hE.hPowBound_5
  · exact (pow_le_pow_right₀ hΘ hc).trans hE.hPowBound_10
  · exact (pow_le_pow_right₀ coefficientNormInProof hc).trans hE.maxBound
  · exact hE.hLe_3.trans (Real.rpow_le_rpow_of_exponent_le hΘ (neg_le_neg (Nat.cast_le.2 hc)))
  · exact (pow_le_pow_right₀ hG hc).trans hE.hPowBound_16

theorem mvPolynomialInProof_2.existsMvPolynomial {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {P P' : σ → MatrixInProof} {q : σ → ℕ} [∀ α, NeZero (q α)] {D R o ε : ℝ} (hP : P = P')
    (s : mvPolynomialInProof_2 w sc h η P q D R o ε) : ∃ s' : mvPolynomialInProof_2 w sc h η P' q D R o ε, s'.y = s.y := by
  subst hP
  exact ⟨s, rfl⟩

theorem NumberFieldFinrankCondition_9.mono {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U U' zc : ℝ} (hU : U ≤ U')
    (hS : NumberFieldFinrankCondition_9 w sc h η m k₀ k₁ lo U' zc) : NumberFieldFinrankCondition_9 w sc h η m k₀ k₁ lo U zc := by
  intro P hP
  obtain ⟨h1, h2⟩ := hS P hP
  exact ⟨fun Q _ hlo hU' => h1 Q hlo (hU'.trans hU), fun q _ hz hU' => h2 q hz (hU'.trans hU)⟩

theorem artinLSeries_80 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ] [DecidableEq σ]
    {p : σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {y : FamImpl w (Box q)} {lo U U' δ : ℝ}
    (hU : U' ≤ U) (h : ResidueFamilyEstimates.AlgebraMapCondition_2 sc p y lo U δ) : ResidueFamilyEstimates.AlgebraMapCondition_2 sc p y lo U' δ := by
  intro Q _ hQ differentiableOnEqExp J
  exact h Q hQ (fun α => ⟨(differentiableOnEqExp α).1, (differentiableOnEqExp α).2.trans hU⟩) J

theorem powLeMul_41 {N : ℕ} {Y : ℝ} (hN : ∃ j : ℕ, N = 2 ^ j) (hY : 1 ≤ Y) (hNLePow_3 : Y ≤ N) :
    ∃ d : ℕ, d ∣ N ∧ (∃ i : ℕ, d = 2 ^ i) ∧ Y * d ≤ N ∧ (N : ℝ) ≤ 2 * Y * d := by
  obtain ⟨j, rfl⟩ := hN
  classical
  have hArithmeticIdentity_8 : Y ≤ (2 : ℝ) ^ j := by exact_mod_cast hNLePow_3
  have hex : ∃ k : ℕ, Y ≤ (2 : ℝ) ^ k := ⟨j, hArithmeticIdentity_8⟩
  set k := Nat.find hex with hk
  have hValuationEqBy_4 : Y ≤ (2 : ℝ) ^ k := Nat.find_spec hex
  have hkj : k ≤ j := Nat.find_min' hex hArithmeticIdentity_8
  have hk2Impl : (2 : ℝ) ^ k ≤ 2 * Y := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0, pow_zero]
      linarith
    · obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hlt : ¬ Y ≤ (2 : ℝ) ^ k' := Nat.find_min hex (by omega)
      push_neg at hlt
      rw [hk', pow_succ]
      linarith
  have hsplit : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ k * ((2 ^ (j - k) : ℕ) : ℝ) := by
    push_cast
    rw [← pow_add, Nat.add_sub_cancel' hkj]
  refine ⟨2 ^ (j - k), pow_dvd_pow 2 (Nat.sub_le j k), ⟨j - k, rfl⟩, ?_, ?_⟩
  · rw [hsplit]
    exact mul_le_mul_of_nonneg_right hValuationEqBy_4 (by positivity)
  · rw [hsplit]
    exact mul_le_mul_of_nonneg_right hk2Impl (by positivity)

theorem tsubLeTsubRightTsubLeSelf {σ : Type} {P : σ → MatrixInProof} {m : ℕ} {k₀ k₁ : ℤ} (θ : ℝ≥0) (hP : ∀ α, (P α).SubringLamCondition m k₀ k₁) (α : σ) :
    (matrixInProof_194 θ P α).SubringLamCondition m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP α
  refine ⟨fun k a b hab => tsub_le_tsub_right (h1 k hab) θ, fun j k => tsub_le_self.trans (h2 j k),
    fun j k hj => by simp [matrixInProof_194, h3 j k hj], fun j k hNeInProof => h4 j k ?_⟩
  intro h0
  apply hNeInProof
  simp [matrixInProof_194, h0]

theorem mvPolynomialInProof_2.mono {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → MatrixInProof}
    {q : σ → ℕ} [∀ α, NeZero (q α)] {D R o ε D' R' o' ε' : ℝ} (hD : D ≤ D') (hR : R ≤ R') (ho : o ≤ o')
    (hε : ε ≤ ε') (s : mvPolynomialInProof_2 w sc h η P q D R o ε) : ∃ s' : mvPolynomialInProof_2 w sc h η P q D' R' o' ε', s'.y = s.y := by
  exact ⟨⟨s.ζ, s.good, s.y, rationalPoint s.rat hR hD ho, fun X hX =>
    (s.isOpenMemTarget X hX).trans (mul_le_mul_of_nonneg_right hε (Real.sqrt_nonneg _))⟩, rfl⟩

theorem artinLSeriesAct {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ] [DecidableEq σ]
    {p : σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {y : FamImpl w (Box q)} {lo U U' δ δ' : ℝ}
    (hU : U' ≤ U) (hδ : δ ≤ δ') (h : ResidueFamilyEstimates.AlgebraMapCondition_2 sc p y lo U δ) : ResidueFamilyEstimates.AlgebraMapCondition_2 sc p y lo U' δ' := by
  intro Q _ hQ differentiableOnEqExp J
  exact ArtinLSeries.FamilyOperations.actInProof (h Q hQ (fun α => ⟨(differentiableOnEqExp α).1, (differentiableOnEqExp α).2.trans hU⟩) J)
    (mul_le_mul_of_nonneg_right hδ (Real.sqrt_nonneg _))

theorem matrixLogBound {σ Pl rInProof_4 : Type} [Fintype σ] [Fintype Pl] {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ}
    {e : InjectiveElimCondition Pl rInProof_4 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {a k c c' : ℕ} {Θ lam ε ϖ : ℝ} {t : ℝ≥0} (hc : c ≤ c')
    (hΘ : 1 ≤ Θ) (hlam : 0 ≤ lam) (hε : 0 ≤ ε) (hϖ : 0 ≤ ϖ) (hh : 0 ≤ h) :
    matrixLog_4 sc h η m k₀ k₁ e f A a k c Θ lam ε ϖ t ≤ matrixLog_4 sc h η m k₀ k₁ e f A a k c' Θ lam ε ϖ t := by
  unfold matrixLog_4
  have hT : 100 ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  have ho : 0 ≤ o₁ sc := by
    unfold o₁ ResidueFamilyEstimates.oneInProof
    exact Real.rpow_nonneg hT0Impl.le _
  have hLe_72 : 0 ≤ η ^ (1 / 4 : ℝ) := by
    rcases le_or_gt 0 η with h0 | h0
    · exact Real.rpow_nonneg h0 _
    · rw [Real.rpow_def_of_neg h0]
      refine mul_nonneg (Real.exp_pos _).le (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).le <;> linarith [Real.pi_pos]
  have hs1 := Real.sqrt_nonneg ϖ
  have hs2Impl := Real.sqrt_nonneg (o₁ sc)
  have hEquivIdentity := Real.sqrt_nonneg (k * lam * h * ϖ)
  have ht : (0 : ℝ) ≤ t := t.2
  have hr : 0 ≤ sc.T ^ (-(1 / 300 : ℝ)) := Real.rpow_nonneg hT0Impl.le _
  have hm1 := mul_nonneg hlam (show 0 ≤ ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc) by linarith)
  have hm2Impl := mul_nonneg (add_nonneg hlam hh) hr
  have hB : 0 ≤ lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + t + Real.sqrt (k * lam * h * ϖ) +
      (lam + h) * sc.T ^ (-(1 / 300 : ℝ)) := by linarith
  have hPowLeT : Θ ^ c ≤ Θ ^ c' := pow_le_pow_right₀ hΘ hc
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPowLeT (Nat.cast_nonneg (Fintype.card σ))) hB
  linarith

theorem mulBoundInProof_76 {sc : UltrafilterTendstoAtTopRepData} (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) {realInProof_39 : ℝ} (h : realInProof_39 ≤ (sc.T)⁻¹) : 300 * realInProof_39 ≤ o₁ sc := by
  have coefficientNormInProof : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have h10Impl : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
  have hExpBound_10 : (10 : ℝ) ≤ sc.T := h10Impl.trans coefficientNormInProof
  have hT0Impl : 0 < sc.T := lt_of_lt_of_le (by norm_num) hExpBound_10
  have hLeTransIdentity_103 : 1 ≤ sc.T := le_trans (by norm_num) hExpBound_10
  have hHUInProof : (90000 : ℝ) ≤ sc.T :=
    (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 5 ≤ 5000))).trans coefficientNormInProof
  have hsq : (300 : ℝ) ≤ Real.sqrt sc.T := by nlinarith only [Real.sq_sqrt hT0Impl.le, Real.sqrt_nonneg sc.T, hHUInProof]
  have h1 : (300 : ℝ) ≤ sc.T ^ ((242 : ℝ) / 243) := by
    rw [Real.sqrt_eq_rpow] at hsq
    exact hsq.trans (Real.rpow_le_rpow_of_exponent_le hLeTransIdentity_103 (by norm_num))
  have h2 : o₁ sc = sc.T ^ ((242 : ℝ) / 243) * sc.T⁻¹ := by
    unfold o₁ ResidueFamilyEstimates.oneInProof
    rw [← Real.rpow_neg_one, ← Real.rpow_add hT0Impl]
    norm_num
  calc 300 * realInProof_39 ≤ 300 * sc.T⁻¹ := by linarith only [h]
    _ ≤ sc.T ^ ((242 : ℝ) / 243) * sc.T⁻¹  := mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 hT0Impl.le)
    _ = o₁ sc := h2.symm
end ArtinLSeries.BoxShearEstimates
