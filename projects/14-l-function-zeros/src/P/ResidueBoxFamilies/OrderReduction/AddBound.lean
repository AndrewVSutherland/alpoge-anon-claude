module

public import P.ResidueBoxFamilies.OrderReduction.BoxNatCastZmodVal

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ZeroTsubMinLeMinRightTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates
theorem logPos_32 {x lo : ℝ} (hx : 1 ≤ x) :
    ∃ Q : ℕ, 0 < Q ∧ x ≤ Q ∧ lo ≤ Real.log Q ∧ Real.log Q ≤ max (Real.log x) lo + Real.log 2 := by
  set M := max x (Real.exp lo) with hM
  have hM1 : 1 ≤ M := le_trans hx (le_max_left _ _)
  have hM0Impl : 0 < M := by linarith
  refine ⟨⌈M⌉₊, Nat.ceil_pos.mpr hM0Impl, (le_max_left _ _).trans (Nat.le_ceil _), ?_, ?_⟩
  · have hQ : Real.exp lo ≤ (⌈M⌉₊ : ℝ) := (le_max_right _ _).trans (Nat.le_ceil _)
    have := Real.log_le_log (Real.exp_pos lo) hQ
    rwa [Real.log_exp] at this
  · have hc : (⌈M⌉₊ : ℝ) ≤ 2 * M := by
      have := Nat.ceil_lt_add_one hM0Impl.le
      linarith
    have hc0 : (0 : ℝ) < ⌈M⌉₊ := by exact_mod_cast Nat.ceil_pos.mpr hM0Impl
    have hMDivisibility_2 : Real.log M ≤ max (Real.log x) lo := by
      rcases le_total x (Real.exp lo) with h | h
      · rw [hM, max_eq_right h, Real.log_exp]; exact le_max_right _ _
      · rw [hM, max_eq_left h]; exact le_max_left _ _
    calc Real.log (⌈M⌉₊ : ℝ) ≤ Real.log (2 * M) := Real.log_le_log hc0 hc
      _ = Real.log 2 + Real.log M := Real.log_mul (by norm_num) hM0Impl.ne'
      _ ≤ max (Real.log x) lo + Real.log 2 := by linarith

theorem logBound_269 {S₁ s : ℝ} (hS : 10 ^ 9 ≤ S₁) (hs : 0 ≤ s) (hs2Impl : s ^ 2 ≤ S₁) :
    100 * s * Real.log S₁ ≤ S₁ / 2 := by
  have hS0 : 0 < S₁ := by linarith
  set u := Real.sqrt S₁ with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hIdealGtElim : u ^ 2 = S₁ := Real.sq_sqrt hS0.le
  have hsuImpl : s ≤ u := by
    have := Real.sqrt_le_sqrt hs2Impl
    rwa [Real.sqrt_sq hs] at this
  have hu1 : 31622 ≤ u := by nlinarith
  have differentiableOnEqExp : Real.log S₁ = 2 * Real.log u := by
    rw [← hIdealGtElim, Real.log_pow]; push_cast; ring
  have hl2Impl := Real.log_two_lt_d9
  have hlu : Real.log u ≤ 10 * Real.log 2 + (u / 1024 - 1) := by
    have hu' : 0 < u / 1024 := by positivity
    have h1 := Real.log_le_sub_one_of_pos hu'
    have e : Real.log u = Real.log 1024 + Real.log (u / 1024) := by
      rw [← Real.log_mul (by norm_num) hu'.ne']; congr 1; ring
    have e2 : Real.log (1024 : ℝ) = 10 * Real.log 2 := by
      rw [show (1024 : ℝ) = 2 ^ 10 by norm_num, Real.log_pow]; push_cast; ring
    linarith
  have hValueNonneg_92 : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  have hPowEqLeTrans_16 : 400 * Real.log u ≤ u := by linarith
  rw [differentiableOnEqExp]
  nlinarith [mul_le_mul_of_nonneg_right hsuImpl hValueNonneg_92, mul_le_mul_of_nonneg_left hPowEqLeTrans_16 hu0]

theorem logBound_435 {S₁ realInProof_39 s θ : ℝ} (hS : 10 ^ 9 ≤ S₁) (hδ : 1 / S₁ ≤ realInProof_39) (hδ1 : realInProof_39 ≤ 1)
    (hs1 : 1 ≤ s) (hsS : s ≤ S₁) (hθ : θ ≤ 1) :
    20 * θ * s * (1 + Real.log (s / realInProof_39)) + 1 ≤ 100 * s * Real.log S₁ := by
  have hS0 : 0 < S₁ := by linarith
  have hValueNonneg : 0 < realInProof_39 := lt_of_lt_of_le (by positivity) hδ
  have hs0 : 0 < s := by linarith
  have hL1Impl : 1 ≤ Real.log S₁ := by
    have he : Real.exp 1 ≤ S₁ := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have logInProof_155 : Real.log s ≤ Real.log S₁ := Real.log_le_log hs0 hsS
  have hLogEqBy_309 : -Real.log S₁ ≤ Real.log realInProof_39 := by
    have := Real.log_le_log (by positivity) hδ
    rw [one_div, Real.log_inv] at this
    exact this
  have hsdImpl : Real.log (s / realInProof_39) = Real.log s - Real.log realInProof_39 := Real.log_div hs0.ne' hValueNonneg.ne'
  have hL0Impl : 0 ≤ 1 + Real.log (s / realInProof_39) := by
    have h1 : 1 ≤ s / realInProof_39 := (one_le_div hValueNonneg).mpr (hδ1.trans hs1)
    have := Real.log_nonneg h1
    linarith
  have hValueNonneg_33 : 1 + Real.log (s / realInProof_39) ≤ 1 + 2 * Real.log S₁ := by rw [hsdImpl]; linarith
  have h1 : θ * (s * (1 + Real.log (s / realInProof_39))) ≤ s * (1 + Real.log (s / realInProof_39)) := by
    rcases le_total 0 θ with h0 | h0
    · exact mul_le_of_le_one_left (mul_nonneg hs0.le hL0Impl) hθ
    · have : θ * (s * (1 + Real.log (s / realInProof_39))) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0 (mul_nonneg hs0.le hL0Impl)
      linarith [mul_nonneg hs0.le hL0Impl]
  have h2 : s * (1 + Real.log (s / realInProof_39)) ≤ s * (1 + 2 * Real.log S₁) := mul_le_mul_of_nonneg_left hValueNonneg_33 hs0.le
  have h3 : s ≤ s * Real.log S₁ := le_mul_of_one_le_right hs0.le hL1Impl
  have e : 20 * θ * s * (1 + Real.log (s / realInProof_39)) = 20 * (θ * (s * (1 + Real.log (s / realInProof_39)))) := by ring
  have e2 : s * (1 + 2 * Real.log S₁) = s + 2 * (s * Real.log S₁) := by ring
  have e3Impl : 100 * s * Real.log S₁ = 100 * (s * Real.log S₁) := by ring
  rw [e, e3Impl]
  linarith

theorem matrixGtMin_2 {P : MatrixInProof} {m : ℕ} {k₀ k₁ : ℤ} (θ : ℝ≥0) (hok : P.SubringLamCondition m k₀ k₁) :
    MatrixInProof.SubringLamCondition (fun j k => min (P j k) θ) m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hok
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k i j hij
    exact min_le_min_right _ (h1 k hij)
  · intro j k
    exact (min_le_left _ _).trans (h2 j k)
  · intro j k hj
    simp only [h3 j k hj]
    exact min_eq_left ((zero_le : (0 : ℝ≥0) ≤ θ))
  · intro j k hNeInProof
    apply h4 j k
    intro h0
    apply hNeInProof
    simp only [h0]
    exact min_eq_left ((zero_le : (0 : ℝ≥0) ≤ θ))

theorem matrixGtMin {P : MatrixInProof} {m : ℕ} {k₀ k₁ : ℤ} (θ : ℝ≥0) (hok : P.SubringLamCondition m k₀ k₁) :
    MatrixInProof.SubringLamCondition (fun j k => (1 / 2 : ℝ≥0) * (P j k + min (P j k) θ)) m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hok
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k i j hij
    exact mul_le_mul_of_nonneg_left (add_le_add (h1 k hij) (min_le_min_right _ (h1 k hij))) zero_le
  · intro j k
    have hp := h2 j k
    have hm : min (P j k) θ ≤ 1 := (min_le_left _ _).trans hp
    calc (1 / 2 : ℝ≥0) * (P j k + min (P j k) θ) ≤ 1 / 2 * (1 + 1) := by gcongr
      _ = 1 := by norm_num
  · intro j k hj
    simp [h3 j k hj]
  · intro j k hNeInProof
    apply h4 j k
    intro h0
    apply hNeInProof
    simp [h0]

theorem matrixEqOfApply_3 (P : MatrixInProof) (h η : ℝ) (θ : ℝ≥0) :
    MatrixInProof.of_applyInProof (fun j k => P j k - θ) h η = fun j μ => P.of_applyInProof h η j μ - θ := by
  funext j μ
  simp only [MatrixInProof.of_applyInProof]
  split_ifs
  · rfl
  · exact (zero_tsub θ).symm

theorem matrixEqMin_13 (P : MatrixInProof) (h η : ℝ) (θ : ℝ≥0) :
    MatrixInProof.of_applyInProof (fun j k => min (P j k) θ) h η = fun j μ => min (P.of_applyInProof h η j μ) θ := by
  funext j μ
  simp only [MatrixInProof.of_applyInProof]
  split_ifs
  · rfl
  · exact (min_eq_left ((zero_le : (0 : ℝ≥0) ≤ θ))).symm

theorem matrixEqOfApply (P : MatrixInProof) (h η : ℝ) (θ : ℝ≥0) :
    MatrixInProof.of_applyInProof (fun j k => (1 / 2 : ℝ≥0) * (P j k + min (P j k) θ)) h η =
      (1 / 2 : ℝ≥0) • (P.of_applyInProof h η + fun j μ => min (P.of_applyInProof h η j μ) θ) := by
  funext j μ
  simp only [MatrixInProof.of_applyInProof, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  split_ifs
  · rfl
  · simp

theorem analyticAtBound {sc : UltrafilterTendstoAtTopRepData} (coefficientNormInProof : 1 ≤ sc.T) {i j : ℕ} (hij : i ≤ j) : ResidueFamilyEstimates.oneInProof sc i ≤ ResidueFamilyEstimates.oneInProof sc j := by
  unfold ResidueFamilyEstimates.oneInProof
  apply Real.rpow_le_rpow_of_exponent_le coefficientNormInProof
  have : (1 / 3 : ℝ) ^ j ≤ (1 / 3) ^ i := pow_le_pow_of_le_one (by norm_num) (by norm_num) hij
  linarith

theorem logLeCard_2 {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)] {z : ℝ}
    (hqz : ∀ α, Real.log (q α) ≤ z) : Real.log (Fintype.card (ArtinLSeries.BoxShearEstimates.Box q)) ≤ Fintype.card σ * z := by
  have hpos : ∀ α, (q α : ℝ) ≠ 0 := fun α => by exact_mod_cast NeZero.ne (q α)
  simp only [ArtinLSeries.BoxShearEstimates.Box, Fintype.card_pi, ZMod.card]
  push_cast
  rw [Real.log_prod (fun α _ => hpos α)]
  calc ∑ α, Real.log (q α) ≤ ∑ _α : σ, z := Finset.sum_le_sum fun α _ => hqz α
    _ = Fintype.card σ * z := by simp

theorem addBound_572 {sc : UltrafilterTendstoAtTopRepData} (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) : ResidueFamilyEstimates.oneInProof sc 3 + ResidueFamilyEstimates.oneInProof sc 1 ≤ ResidueFamilyEstimates.oneInProof sc 5 := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have h13 : ResidueFamilyEstimates.oneInProof sc 1 ≤ ResidueFamilyEstimates.oneInProof sc 3 := analyticAtBound coefficientNormInProof (by norm_num)
  set x := sc.T ^ ((8 : ℝ) / 243) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx2 : 2 ≤ x := by
    have hSubalgebraEqPowNonneg : x ^ (243 : ℕ) = sc.T ^ (8 : ℕ) := by
      rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]; norm_num
    by_contra hlt0
    have hlt : x < 2 := lt_of_not_ge hlt0
    have h1 : x ^ (243 : ℕ) < 2 ^ (243 : ℕ) := pow_lt_pow_left₀ hlt hx0 (by norm_num)
    have h2 : sc.T ≤ sc.T ^ (8 : ℕ) := le_self_pow₀ coefficientNormInProof (by norm_num)
    have h3 : (2 : ℝ) ^ (243 : ℕ) ≤ 10 ^ 5000 :=
      calc (2 : ℝ) ^ (243 : ℕ) ≤ 10 ^ (243 : ℕ) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h4 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
    have h5 : sc.T ^ (8 : ℕ) < sc.T ^ (8 : ℕ) :=
      calc sc.T ^ (8 : ℕ) = x ^ (243 : ℕ) := hSubalgebraEqPowNonneg.symm
        _ < 2 ^ (243 : ℕ) := h1
        _ ≤ 10 ^ 5000 := h3
        _ ≤ sc.T := h4
        _ ≤ sc.T ^ (8 : ℕ) := h2
    exact lt_irrefl _ h5
  have e5 : ResidueFamilyEstimates.oneInProof sc 5 = x * ResidueFamilyEstimates.oneInProof sc 3 := by
    unfold ResidueFamilyEstimates.oneInProof
    rw [hx, ← Real.rpow_add hT0Impl]
    norm_num
  have h3 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 3 := by unfold ResidueFamilyEstimates.oneInProof; positivity
  rw [e5]
  nlinarith

end ArtinLSeries.ZeroTsubMinLeMinRightTheory
