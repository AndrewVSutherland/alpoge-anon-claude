import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData

noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

open NumberField Module

private theorem powIdentity_110 {J : ℝ} (hJImpl : 0 ≤ J) (k : ℕ) :
    J ^ ((k : ℝ) / 20) = (J ^ (1 / 20 : ℝ)) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hJImpl]
  congr 1
  ring

private theorem indicatorIdentityBound_3 (F : Type) [Field F] [NumberField F] (Ω : ValuationIdentityElimCondition F) :
    Ω.r ≤ indicatorIdentity_2 F := by
  have h1 : finrank ℚ F ≤ 2 ^ Nat.clog 2 (finrank ℚ F) := Nat.le_pow_clog (by norm_num) _
  have h2 : 2 ^ Ω.r ≤ 2 ^ (Nat.clog 2 (finrank ℚ F) + 2) := by
    calc 2 ^ Ω.r ≤ 4 * finrank ℚ F := Ω.card
      _ ≤ 4 * 2 ^ Nat.clog 2 (finrank ℚ F) := Nat.mul_le_mul_left 4 h1
      _ = 2 ^ (Nat.clog 2 (finrank ℚ F) + 2) := by ring
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h2

theorem hQPowLePowLeft : ArithmeticAllDegreesFormCondition_21 := by
  intro A n S₀ S b C Q V U p j₀ J t G Ω h
  obtain ⟨hc₀, -, -, hlam, -, isLtInProof_6, hMaxBound_2, hη⟩ := h.above.eq
  have hb : 20 ≤ b := h.factorialBound.hBBound
  have subIff_4 : 11 * (n : ℝ) + 20 ≤ t := h.factorialBound.hLe_6.2.1
  have hLogIdentity_12 : (20 : ℝ) ≤ t := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have ht1Impl : (1 : ℝ) ≤ t := by linarith
  have hByIdentity_5 : (20 : ℝ) ≤ J := h.factorialBound.powBoundInProof_9
  have hJ0Impl : (0 : ℝ) < J := by linarith
  have hp : t ^ (10 * (b + 30)) ≤ J := h.factorialBound.hPowLeJ
  have hLamIdentity_12 : (S.lam : ℝ) = (S₀.lam : ℝ) := by rw [hlam]
  have hl1Impl : t ^ b ≤ (S.lam : ℝ) := by rw [hLamIdentity_12, h.num.lam]; exact Nat.le_ceil _
  have hl2Impl : (S.lam : ℝ) ≤ t ^ (b + 1) := by
    have hc : (S.lam : ℝ) < t ^ b + 1 := by
      rw [hLamIdentity_12, h.num.lam]; exact Nat.ceil_lt_add_one (by positivity)
    have hm : t ^ b * 2 ≤ t ^ b * t := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e : t ^ (b + 1) = t ^ b * t := pow_succ t b
    nlinarith [one_le_pow₀ (n := b) ht1Impl]
  set c : ℝ := J ^ (1 / 20 : ℝ)
  have hc0 : 0 ≤ c := by positivity
  have hpowImpl (k : ℕ) (e : ℝ) (he : e = (k : ℝ) / 20) : J ^ e = c ^ k := by
    rw [he, powIdentity_110 hJ0Impl.le]
  have hJcImpl : J = c ^ 20 := by
    rw [← hpowImpl 20 1 (by norm_num), Real.rpow_one]
  have hx : t ^ (b + 30) ≤ c ^ 2 := by
    have h1 : (t ^ (b + 30)) ^ 10 ≤ (c ^ 2) ^ 10 :=
      calc (t ^ (b + 30)) ^ 10 = t ^ (10 * (b + 30)) := by ring
        _ ≤ J := hp
        _ = (c ^ 2) ^ 10 := by rw [hJcImpl]; ring
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h1
  have hc2Impl : 4000 ≤ c ^ 2 := by
    have h3 : (20 : ℝ) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by norm_num) hLogIdentity_12 3
    have h4 : t ^ 3 ≤ t ^ (b + 30) := pow_le_pow_right₀ ht1Impl (by omega)
    linarith
  have hc1 : 2 ≤ c := by nlinarith
  have hPowEqBy_106 : (S.ratFuncSubmodule : ℝ) ≤ c ^ 5 := by
    rw [isLtInProof_6, h.num.ratFuncSubmodule, ← hpowImpl 5 (1 / 4) (by norm_num)]
    exact Nat.floor_le (by positivity)
  have hPowEqBy_128 : c ^ 4 ≤ (S.ratFuncSubmodule : ℝ) := by
    have hf := Nat.lt_floor_add_one (c ^ 5)
    rw [← hpowImpl 5 (1 / 4) (by norm_num), ← h.num.ratFuncSubmodule, ← isLtInProof_6, hpowImpl 5 (1 / 4) (by norm_num)] at hf
    have h4 : 1 ≤ c ^ 4 := one_le_pow₀ (by linarith)
    have e : c ^ 5 = c ^ 4 * c := pow_succ c 4
    nlinarith
  have hmgImpl : S.lamBinEntropy ≤ c ^ 12 := by
    have hsq : (S.ratFuncSubmodule : ℝ) ^ 2 ≤ (c ^ 5) ^ 2 := pow_le_pow_left₀ (by positivity) hPowEqBy_106 2
    have e : c ^ 12 = (c ^ 5) ^ 2 * c ^ 2 := by ring
    rw [SubReadSurjReadData.lamBinEntropy, hc₀, e]
    nlinarith [mul_le_mul_of_nonneg_left hc2Impl (by positivity : (0 : ℝ) ≤ (c ^ 5) ^ 2)]
  have hLeTransIdentity_16 : 0 ≤ S.lamBinEntropy := by rw [SubReadSurjReadData.lamBinEntropy, hc₀]; positivity
  have hPowEqBy_140 : S.lamBinEntropy ≤ J ^ 3 := by
    rw [hJcImpl, ← pow_mul]
    exact hmgImpl.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hByIdentity_26 : (S.ratFuncSubmodule : ℝ) ≤ J := by
    rw [hJcImpl]; exact hPowEqBy_106.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hn : 0 < n := h.par.hLe_4.2.1
  have hcountImpl (r : ℕ) (hr : r ≤ 40 * n * indicatorIdentity_2 A.F) : Q ^ 100 * V * (r + 1) ≤ U := by
    have h1 : 1 ≤ (p + 1) ^ n := Nat.one_le_pow n (p + 1) (Nat.succ_pos p)
    have h2 : r + 1 ≤ (r + 1) ^ n := Nat.le_self_pow hn.ne' _
    calc Q ^ 100 * V * (r + 1) = Q ^ 100 * V * (1 * (r + 1)) := by ring
      _ ≤ Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
      _ ≤ U := h.par.count r hr
  have hQV : 1 ≤ Q ^ 100 * V :=
    Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (pow_ne_zero _ (by have := h.par.hLe_4.1; omega))
      (by have := h.par.hLe_4.2.2.2.1; omega))
  refine ⟨(pow_le_pow_right₀ ht1Impl hb).trans hl1Impl, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    subIff_4⟩
  ·
    rw [hpowImpl 2 (1 / 10) (by norm_num)]
    have hm : (S.lam : ℝ) * t ^ 29 ≤ t ^ (b + 1) * t ^ 29 :=
      mul_le_mul_of_nonneg_right hl2Impl (by positivity)
    have e : t ^ (b + 1) * t ^ 29 = t ^ (b + 30) := by ring
    linarith
  ·
    have hle : J ≤ Real.exp t :=
      calc J = Real.exp (Real.log J) := (Real.exp_log hJ0Impl).symm
        _ ≤ Real.exp t := Real.exp_le_exp.2 h.factorialBound.logBound_7
    rw [Real.exp_neg]
    exact inv_anti₀ hJ0Impl hle
  ·
    simpa using hcountImpl 0 (Nat.zero_le _)
  ·
    calc G.r + 1 ≤ Q ^ 100 * V * (G.r + 1) := Nat.le_mul_of_pos_left _ hQV
      _ ≤ U := hcountImpl G.r G.r_le
  ·
    exact (indicatorIdentityBound_3 A.F Ω).trans h.par.degree.1
  ·
    rw [hpowImpl 12 (3 / 5) (by norm_num)]
    exact hmgImpl
  ·
    rw [SubReadSurjReadData.lamBinEntropy_2, hMaxBound_2, hη, h.num.TrdegOverCondition, h.num.η]
    positivity
  ·
    rw [SubReadSurjReadData.lamBinEntropy_2, hMaxBound_2, hη, h.num.TrdegOverCondition, h.num.η, inv_pow, div_inv_eq_mul]
    have e : 24 * J ^ 5 = 12 * (J ^ 3 + J ^ 3) * J ^ 2 := by ring
    rw [e]
    gcongr
  ·
    rw [SubReadSurjReadData.algebraicIndependentEqZero, hη, h.num.η]
    have addBound_7 : 8 * t ^ 2 ≤ J := by
      have h3 : t ^ 3 ≤ J := (pow_le_pow_right₀ ht1Impl (by omega)).trans hp
      have e : t ^ 3 = t ^ 2 * t := pow_succ t 2
      nlinarith [mul_le_mul_of_nonneg_left hLogIdentity_12 (by positivity : (0 : ℝ) ≤ t ^ 2)]
    have h' : 8 * (S.ratFuncSubmodule : ℝ) * J⁻¹ ^ 2 ≤ (1 / t) ^ 2 :=
      calc 8 * (S.ratFuncSubmodule : ℝ) * J⁻¹ ^ 2 ≤ 8 * J * J⁻¹ ^ 2 := by gcongr
        _ = 8 / J := by field_simp
        _ ≤ (1 / t) ^ 2 := by
          rw [div_pow, one_pow, div_le_div_iff₀ hJ0Impl (by positivity)]
          linarith
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / t)]
    exact Real.sqrt_le_sqrt h'
  ·
    have h1 := h.above.card
    have h2 := h.num.card
    have h3 : cfInProof A.F ≤ J := by
      obtain ⟨hdiff, hfl, hsum⟩ := h.par.size.2
      have hToBlocksEqSym : 0 ≤ indicatorIdentity_3 A.F n := by unfold indicatorIdentity_3; positivity
      have hQ : (1 : ℝ) ≤ (Q : ℝ) ^ 100 :=
        one_le_pow₀ (by exact_mod_cast (by have := h.par.hLe_4.1; omega : 1 ≤ Q))
      by_cases hs : 0 ≤ logInProof_4 A.F + logFinrank_2 A.F + indicatorIdentity_3 A.F n
      · nlinarith
      · linarith
    have hPowEqLeSelfPow_3 : J ≤ J ^ 8 := le_self_pow₀ (by linarith) (by norm_num)
    have e : J ^ 9 = J ^ 8 * J := pow_succ J 8
    nlinarith [mul_le_mul_of_nonneg_left hByIdentity_5 (by positivity : (0 : ℝ) ≤ J ^ 8)]
  ·
    rw [hpowImpl 4 (1 / 5) (by norm_num)]
    exact hPowEqBy_128
  ·
    rw [hpowImpl 5 (1 / 4) (by norm_num)]
    exact hPowEqBy_106

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
