import P.ResidueGeometry.PrimeErrorTerms.PrimesErr

noncomputable section
namespace Arithmetic.E.PairMemDomUpperData

theorem powLeExp_22 (u : ℝ) (hu : 0 ≤ u) : u ^ 2 ≤ Real.exp u := by
  have h1 : u ≤ Real.exp (u / 2) := by
    have := Real.quadratic_le_exp_of_nonneg (x := u / 2) (by linarith)
    nlinarith [sq_nonneg (u - 2)]
  have h2 : Real.exp u = Real.exp (u / 2) ^ 2 := by
    rw [sq, ← Real.exp_add, add_halves]
  rw [h2]
  exact pow_le_pow_left₀ hu h1 2

theorem powLeExp_13 (t : ℝ) (K : ℕ) (hK : (K : ℝ) ^ 2 ≤ t) : t ^ K ≤ Real.exp t := by
  have ht0Impl : 0 ≤ t := le_trans (sq_nonneg _) hK
  rcases Nat.eq_zero_or_pos K with h0 | hpos
  · rw [h0, pow_zero]
    exact Real.one_le_exp ht0Impl
  · have hk : (1 : ℝ) ≤ K := by exact_mod_cast hpos
    have hk0Impl : (0 : ℝ) < K := by linarith
    have hku : (K : ℝ) * (t / K) = t := by field_simp
    have hu : (K : ℝ) ≤ t / K := by
      rw [le_div_iff₀ hk0Impl]; nlinarith
    have hu0 : 0 ≤ t / K := by linarith
    calc t ^ K = ((K : ℝ) * (t / K)) ^ K := by rw [hku]
      _ ≤ ((t / K) ^ 2) ^ K := pow_le_pow_left₀ (by positivity) (by nlinarith) K
      _ ≤ (Real.exp (t / K)) ^ K := pow_le_pow_left₀ (by positivity) (powLeExp_22 _ hu0) K
      _ = Real.exp t := by rw [← Real.exp_nat_mul, hku]

theorem logBound_176 : (1 : ℝ) ≤ Real.log 3 := by
  have he : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9
    norm_num at this ⊢
    linarith
  have := Real.log_le_log (Real.exp_pos 1) he
  rwa [Real.log_exp] at this

theorem unfoldLtOfLtOfLe_2 : SubmodulePowerSeriesCondition := by
  intro M n J hJImpl
  have hR3 : (3 : ℝ) ^ SubmoduleCondition_16 M n ≤ J := by
    have h := hJImpl
    unfold submoduleInProof_72 at h
    push_cast at h
    exact h
  have hIdealEqBy : 0 < J := lt_of_lt_of_le (by positivity) hR3
  have hLogIdentity_5 := logBound_176
  have hSubmoduleConditionEqMaxSubmodule : (SubmoduleCondition_16 M n : ℝ) = (maxSubmodule M n : ℝ) ^ 2 + 10 ^ 6 * ((maxInProof_2 M n : ℝ) + 1) ^ 3 + (maxInProof_13 M n : ℝ)
      + 11 * (n : ℝ) + 20 + 10 ^ 30 := by
    simp only [SubmoduleCondition_16]; push_cast; ring
  have normAddLe : (SubmoduleCondition_16 M n : ℝ) ≤ Real.log J := by
    have h1 : Real.log ((3 : ℝ) ^ SubmoduleCondition_16 M n) ≤ Real.log J := Real.log_le_log (by positivity) hR3
    rw [Real.log_pow] at h1
    have : (0 : ℝ) ≤ SubmoduleCondition_16 M n := Nat.cast_nonneg _
    nlinarith
  have hJt : J = Real.exp (Real.log J) := (Real.exp_log hIdealEqBy).symm
  have hK2 : (0 : ℝ) ≤ (maxSubmodule M n : ℝ) ^ 2 := by positivity
  have hMBound : (0 : ℝ) ≤ 10 ^ 6 * ((maxInProof_2 M n : ℝ) + 1) ^ 3 := by positivity
  have hC0Impl : (0 : ℝ) ≤ (maxInProof_13 M n : ℝ) := Nat.cast_nonneg _
  have hn0Impl : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hT0Impl : powerSeries ≤ Real.log J := by unfold powerSeries; linarith
  have hAlgebraMapNeMapNeZero_2 : (10 : ℝ) ^ 30 ≤ Real.log J := hT0Impl
  have ht1Impl : (1 : ℝ) ≤ Real.log J := by linarith
  have hExpEqExpLeExp : Real.log J ^ maxSubmodule M n ≤ J := by
    rw [hJt, Real.log_exp]
    exact powLeExp_13 _ _ (by linarith)
  have hmono : ∀ a : ℕ, a ≤ maxSubmodule M n → Real.log J ^ a ≤ J := fun a ha =>
    le_trans (pow_le_pow_right₀ ht1Impl ha) hExpEqExpLeExp
  have hbc : rootsInProof_2 M n * cW n ≤ maxSubmodule M n := by unfold maxSubmodule; omega
  have hCK : maxInProof_13 M n ≤ maxSubmodule M n := by unfold maxSubmodule; omega
  have hValueEqZero_18 : 10 * (rootsInProof_2 M n + 30) ≤ maxSubmodule M n := by unfold maxSubmodule; omega
  refine ⟨hT0Impl, by linarith, hmono _ hbc, fun c₀ hc₀ => ?_⟩
  have hByIdentity_5 : (20 : ℝ) ≤ J := by
    have := Real.add_one_le_exp (Real.log J)
    rw [← hJt] at this
    linarith
  have hb20 : 20 ≤ rootsInProof_2 M n := by
    have h1 : 1 ≤ 1755 ^ n := Nat.one_le_pow _ _ (by norm_num)
    have h2 : 10 ≤ maxInProof_2 M n := le_trans (le_max_right n 10) (le_max_left _ _)
    unfold rootsInProof_2; omega
  have monicInProof_38 : (M : ℝ) ≤ (maxInProof_2 M n : ℝ) := by exact_mod_cast le_max_right (max n 10) M
  have hx0 : (0 : ℝ) ≤ (maxInProof_2 M n : ℝ) := Nat.cast_nonneg _
  have hmxImpl : (maxInProof_2 M n : ℝ) ≤ 10 ^ 6 * ((maxInProof_2 M n : ℝ) + 1) ^ 3 := by
    nlinarith [pow_nonneg hx0 3, sq_nonneg (maxInProof_2 M n : ℝ)]
  have httImpl : Real.log J ≤ Real.log J ^ 2 := by nlinarith
  exact ⟨le_rfl, hByIdentity_5, hb20, ⟨by linarith, by linarith, by linarith⟩, hmono _ hCK, hmono _ hValueEqZero_18⟩

end Arithmetic.E.PairMemDomUpperData
