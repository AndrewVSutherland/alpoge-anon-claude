import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryEstimates.PrimeResidueTransfer.ArithmeticArithmeticFilter
import P.GaussianGeometryMethod.RandomIntegerVariables.ArithmeticElimInr2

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

end

section

open NumberField

namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

private theorem valueNonneg_153 (F : Type) [Field F] [NumberField F] : 0 ≤ cfInProof F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

private theorem finsuppLeCard {n Q V a b : ℕ} (hn : 0 < n) (hNLeQ : n ≤ Q) (hQ : 100 ≤ Q) (hV : 1 ≤ V)
    (ha : 1 ≤ a) : 100 * n ^ 2 * (6 * n * a + 1) * b ≤ Q ^ 100 * V * (a * b) := by
  have h1 : n ^ 2 ≤ n ^ 3 * a := by
    calc n ^ 2 = n ^ 2 * 1 * 1 := by ring
      _ ≤ n ^ 2 * n * a := Nat.mul_le_mul (Nat.mul_le_mul_left _ hn) ha
      _ = n ^ 3 * a := by ring
  have h2 : 700 * n ^ 3 ≤ Q ^ 100 * V := by
    calc 700 * n ^ 3 ≤ Q ^ 2 * Q ^ 3 := Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_left hNLeQ 3)
      _ = Q ^ 5 := by ring
      _ ≤ Q ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ hV
  calc 100 * n ^ 2 * (6 * n * a + 1) * b ≤ 700 * n ^ 3 * a * b := by
        apply Nat.mul_le_mul_right
        nlinarith
    _ ≤ Q ^ 100 * V * a * b := by
        apply Nat.mul_le_mul_right
        exact Nat.mul_le_mul_right _ h2
    _ = Q ^ 100 * V * (a * b) := by ring

theorem hcountPar : CardConditionCondition_8 := by
  intro logNonneg_4 finrankInProof_26 baseInProof_25 hInt A n S₀ S b C Q V U p j₀ J t G Ω h
  obtain ⟨-, -, -, ⟨hLogNonneg_6, hrUImpl, -⟩, -⟩ := logNonneg_4 h
  obtain ⟨⟨hQ, hn, hNLeQ, hV, htU⟩, ⟨-, hpU, -⟩, hcountImpl, -, ⟨hH, hds, hFLNePolynomial, hJX⟩, ⟨-, htJ, -⟩⟩ := h.par
  have hc := hcountImpl G.r G.r_le
  have hcnt : 100 * n ^ 2 * (6 * n * (p + 1) ^ n + 1) * (G.r + 1) ^ n ≤ U :=
    (finsuppLeCard hn hNLeQ hQ (by omega) (Nat.one_le_pow _ _ (Nat.succ_pos p))).trans hc
  have hc₀ : 6 * n * (p + 1) ^ n ≤ U := by
    refine le_trans ?_ hcnt
    calc 6 * n * (p + 1) ^ n ≤ 6 * n * (p + 1) ^ n + 1 := Nat.le_succ _
      _ ≤ 100 * n ^ 2 * (6 * n * (p + 1) ^ n + 1) := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ 100 * n ^ 2 * (6 * n * (p + 1) ^ n + 1) * (G.r + 1) ^ n :=
        Nat.le_mul_of_pos_right _ (by positivity)
  have extInProof : (1 : ℝ) ≤ U := by
    have : 1 ≤ Q ^ 100 * V := Nat.one_le_iff_ne_zero.2 (by positivity)
    exact_mod_cast this.trans hLogNonneg_6
  have hSigma : (100 : ℝ) ≤ U := by
    have : 100 ≤ Q ^ 100 * V :=
      calc 100 ≤ Q := hQ
        _ ≤ Q ^ 100 := Nat.le_self_pow (by norm_num) _
        _ ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ (by omega)
    exact_mod_cast this.trans hLogNonneg_6
  have hPowEqPowLePowRight_76 : (U : ℝ) ^ 4 ≤ t := (pow_le_pow_right₀ extInProof (by norm_num)).trans htU
  have hUt : (U : ℝ) ≤ t := (le_self_pow₀ extInProof (by norm_num)).trans hPowEqPowLePowRight_76
  have ht : (100 : ℝ) ≤ t := hSigma.trans hUt
  have hK : 4 ≤ E.WidthExponentTheory.maxInProof_5 n * 530 := by
    unfold E.WidthExponentTheory.maxInProof_5
    omega
  have hPowEqPowLePowRight_64 : t ^ 4 ≤ J := (pow_le_pow_right₀ (by linarith) hK).trans htJ
  have hFLNeMonic : 0 ≤ logFinrank_2 A.F := (valueNonneg_153 A.F).trans hFLNePolynomial
  have hT0Impl : 0 ≤ indicatorIdentity_3 A.F n := by unfold indicatorIdentity_3; positivity
  have hQ1Impl : (1 : ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have hParIdentity : (8 : ℝ) ≤ V := by exact_mod_cast hV
  have hJ0Impl : 0 ≤ J := (by positivity : (0 : ℝ) ≤ t ^ 4).trans hPowEqPowLePowRight_64
  have hMulIdentity_104 : 0 ≤ (V : ℝ) * J := by positivity
  refine ⟨⟨hH, hT0Impl, ?_, hds⟩, ⟨?_, hcnt⟩, baseInProof_25 h _ ?_, fun i hi => ?_⟩
  ·
    have hPowEqLeTrans_12 : (n : ℝ) ^ 5 ≤ (Q : ℝ) ^ 5 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hNLeQ) 5
    have hPowEqOneLePow_5 : 2 * (Q : ℝ) ^ 5 ≤ (Q : ℝ) ^ 100 := by
      have h1 : (Q : ℝ) ^ 5 * 2 ≤ (Q : ℝ) ^ 5 * (Q : ℝ) ^ 95 := by
        gcongr
        calc (2 : ℝ) ≤ 100 := by norm_num
          _ ≤ (Q : ℝ) := by exact_mod_cast hQ
          _ ≤ (Q : ℝ) ^ 95 := le_self_pow₀ hQ1Impl (by norm_num)
      calc 2 * (Q : ℝ) ^ 5 = (Q : ℝ) ^ 5 * 2 := by ring
        _ ≤ (Q : ℝ) ^ 5 * (Q : ℝ) ^ 95 := h1
        _ = (Q : ℝ) ^ 100 := by ring
    have hPowEqOneLePow_53 : (1 : ℝ) ≤ (Q : ℝ) ^ 5 := one_le_pow₀ hQ1Impl
    have hX : 0 ≤ logInProof_4 A.F + logFinrank_2 A.F + indicatorIdentity_3 A.F n := by positivity
    have h1 : (n : ℝ) ^ 5 * logInProof_4 A.F + logFinrank_2 A.F + 2 * indicatorIdentity_3 A.F n ≤
        2 * (Q : ℝ) ^ 5 * (logInProof_4 A.F + logFinrank_2 A.F + indicatorIdentity_3 A.F n) := by
      nlinarith [mul_le_mul_of_nonneg_right hPowEqLeTrans_12 hds]
    have h2 : 2 * (Q : ℝ) ^ 5 * (logInProof_4 A.F + logFinrank_2 A.F + indicatorIdentity_3 A.F n) ≤ J :=
      (mul_le_mul_of_nonneg_right hPowEqOneLePow_5 hX).trans hJX
    change 4 * ((n : ℝ) ^ 5 * logInProof_4 A.F + logFinrank_2 A.F + 2 * indicatorIdentity_3 A.F n) ≤ (V : ℝ) * J
    nlinarith
  ·
    change 2 * 2 ^ G.r + 2 ≤ 2 ^ (U + 2)
    have h1 : 2 ^ (G.r + 1) ≤ 2 ^ U := Nat.pow_le_pow_right (by norm_num) hrUImpl
    have h2 : 1 ≤ 2 ^ U := Nat.one_le_two_pow
    rw [pow_succ] at h1
    rw [pow_add]
    omega
  ·
    unfold insertRange
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  ·
    have hℓ := G.weight
    have hir : (i : ℝ) ≤ G.r := by exact_mod_cast hi
    have hrUImpl_2 : (G.r : ℝ) + 1 ≤ U := by exact_mod_cast hrUImpl
    have hp : (2 : ℝ) ^ p ≤ 8 * (U : ℝ) ^ 4 := by exact_mod_cast hpU
    have hi0Impl : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    have hMulEqMulLeMulOfNonnegLeft_2 : G.ℓ * i ≤ G.ℓ * G.r := mul_le_mul_of_nonneg_left hir hℓ.1
    have ht2Impl : 0 ≤ t ^ 2 := by positivity
    have hti : t ^ 2 * i ≤ t ^ 2 * t := mul_le_mul_of_nonneg_left (by linarith) ht2Impl
    have hptImpl : (2 : ℝ) ^ p * (10 * t ^ 2) ≤ 80 * t ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_right (hp.trans (by linarith : 8 * (U : ℝ) ^ 4 ≤ 8 * t)) ht2Impl]
    have addBound_7 : 100 * t ^ 3 ≤ t ^ 4 := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ t) 3]
    have hVJ : 8 * J ≤ (V : ℝ) * J := mul_le_mul_of_nonneg_right hParIdentity hJ0Impl
    have hprodImpl : 0 ≤ (G.ℓ + 4 * t ^ 2) * i :=
      mul_nonneg (by linarith [hℓ.1]) hi0Impl
    refine hInt (expLogFinrank S V U J t) (finrankInProof_26 h) p _ ?_ hc₀ ?_ ?_ fun z' hz' => baseInProof_25 h z' ?_
    · change 2 ≤ 2 ^ (U + 2)
      have : 1 ≤ 2 ^ U := Nat.one_le_two_pow
      rw [pow_add]
      omega
    · change (2 : ℝ) ^ p * (10 * t ^ 2) ≤ (V : ℝ) * J - (G.ℓ + 4 * t ^ 2) * i
      nlinarith
    · change (V : ℝ) * J - (G.ℓ + 4 * t ^ 2) * i ≤ 2 * ((V : ℝ) * J)
      linarith
    · unfold insertRange
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le hi), hz'⟩))

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField

private theorem sumBound_57 {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (a : Fin n → ℝ≥0) :
    Ultralimits.eNNRealLeMetric n κ a ≤ n * κ * ∑ j, (a j : ℝ) := by
  unfold Ultralimits.eNNRealLeMetric
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have ha : (0 : ℝ) ≤ a j := (a j).2
  nlinarith [mul_nonneg (mul_nonneg ha hκ) (sub_nonneg.2 hj)]

private theorem filterLeCard_3 (sigmaInProof_5 : NumberFieldPrimesCondition) {A : SubmoduleMaskElimMaskData} (W : Finset A.PrImpl)
    (B : Finset Nat.Primes) : ((W.filter fun P => P.1 ∈ B).card : ℝ) ≤ B.card * A.dim := by
  classical
  have key : (W.filter fun P => P.1 ∈ B).card ≤ B.card * Module.finrank ℚ A.F := by
    have hmaps : ((W.filter fun P => P.1 ∈ B : Finset A.PrImpl) : Set A.PrImpl).MapsTo Sigma.fst B :=
      fun P hP => (Finset.mem_filter.1 (Finset.mem_coe.1 hP)).2
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc ∑ q ∈ B, ((W.filter fun P => P.1 ∈ B).filter fun P => P.1 = q).card
        ≤ ∑ _q ∈ B, Module.finrank ℚ A.F := Finset.sum_le_sum fun q _ => ?_
      _ = B.card * Module.finrank ℚ A.F := by rw [Finset.sum_const, smul_eq_mul]
    have hinj : Function.Injective (Sigma.mk q : _ → A.PrImpl) := sigma_mk_injective
    refine le_trans (Finset.card_le_card (t := (W.preimage (Sigma.mk q)
      (hinj.injOn)).map ⟨Sigma.mk q, hinj⟩) ?_) ?_
    · rintro ⟨q', τ⟩ hx
      simp only [Finset.mem_filter] at hx
      obtain ⟨⟨hW, -⟩, rfl⟩ := hx
      exact Finset.mem_map_of_mem _ (Finset.mem_preimage.2 hW)
    · rw [Finset.card_map]
      exact (sigmaInProof_5 A.F).1 q _
  unfold SubmoduleMaskElimMaskData.dim
  exact_mod_cast key

private theorem expLePow_11 {t J : ℝ} (hJImpl : 100 ≤ J) (hexpImpl : Real.exp (-t) ≤ J⁻¹) :
    100 * Real.exp (-10 * t) ≤ J ^ (-1 / 3 : ℝ) := by
  have hIdealEqBy : 0 < J := by linarith
  have hInvNonnegIdentity_5 : 0 ≤ J⁻¹ := inv_nonneg.2 hIdealEqBy.le
  have hJi : J⁻¹ ≤ 1 / 100 := by
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hJImpl
  have e1 : Real.exp (-10 * t) = Real.exp (-t) ^ 10 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have e2 : Real.exp (-t) ^ 10 ≤ J⁻¹ ^ 10 := pow_le_pow_left₀ (Real.exp_pos _).le hexpImpl 10
  have e3Impl : 100 * J⁻¹ ^ 10 ≤ J⁻¹ :=
    calc 100 * J⁻¹ ^ 10 = 100 * (J⁻¹ * J⁻¹ ^ 9) := by ring
      _ ≤ 100 * (J⁻¹ * (1 / 100) ^ 9) := by gcongr
      _ ≤ J⁻¹ := by linarith
  have e4 : J⁻¹ ≤ J ^ (-1 / 3 : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [e1]
  linarith

private theorem powBoundInProof_120 {J : ℝ} (hJImpl : 4 ≤ J) : J ^ 5 ≤ J ^ (11 / 2 : ℝ) / 2 := by
  have hIdealEqBy : 0 < J := by linarith
  have hsJImpl : 2 ≤ √J := (Real.le_sqrt (by norm_num) hIdealEqBy.le).2 (by linarith)
  have e : J ^ (11 / 2 : ℝ) = J ^ 5 * √J := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add hIdealEqBy]
    congr 1
    norm_num
  rw [e]
  nlinarith [pow_pos hIdealEqBy 5]

private theorem numberFieldNonneg {t U n : ℝ} (hU : 100 ≤ U) (hMulLeU_2 : 10 * n ≤ U) (hUt : U ^ 60 ≤ t) :
    4 / t ^ 3 + 2 / t ^ 4 + √(2 * n) / t ^ 2 ≤ 1 / (2 * U ^ 5) := by
  have hInfinitePlaceIdentity_2 : 0 < U := by linarith
  have extInProof : 1 ≤ U := by linarith
  have ht1Impl : 1 ≤ t := (one_le_pow₀ extInProof).trans hUt
  have htposImpl : 0 < t := by linarith
  have hsq : √(2 * n) ≤ U :=
    Real.sqrt_le_iff.2
      ⟨hInfinitePlaceIdentity_2.le, (show 2 * n ≤ U by linarith).trans (le_self_pow₀ extInProof (by norm_num))⟩
  have e1 : 4 / t ^ 3 ≤ 4 / t :=
    div_le_div_of_nonneg_left (by norm_num) htposImpl (le_self_pow₀ ht1Impl (by norm_num))
  have e2 : 2 / t ^ 4 ≤ 2 / t :=
    div_le_div_of_nonneg_left (by norm_num) htposImpl (le_self_pow₀ ht1Impl (by norm_num))
  have e3Impl : √(2 * n) / t ^ 2 ≤ U / t :=
    div_le_div₀ hInfinitePlaceIdentity_2.le hsq htposImpl (le_self_pow₀ ht1Impl (by norm_num))
  have hPowEqLeSelfPow_43 : (4 : ℝ) ≤ U ^ 54 := by linarith [le_self_pow₀ extInProof (by norm_num : 54 ≠ 0)]
  have h5 : 0 < U ^ 5 := pow_pos hInfinitePlaceIdentity_2 5
  have f1 : (6 + U) * (2 * U ^ 5) ≤ 4 * U ^ 6 := by
    have e : U ^ 6 = U * U ^ 5 := by ring
    rw [e]
    nlinarith
  have f2 : 4 * U ^ 6 ≤ U ^ 60 :=
    calc 4 * U ^ 6 ≤ U ^ 54 * U ^ 6 := mul_le_mul_of_nonneg_right hPowEqLeSelfPow_43 (by positivity)
      _ = U ^ 60 := by ring
  have e4 : (6 + U) / t ≤ 1 / (2 * U ^ 5) := by
    rw [div_le_div_iff₀ htposImpl (by positivity)]
    linarith
  have e5 : 4 / t + 2 / t + U / t = (6 + U) / t := by ring
  linarith

private theorem exceptionalLeLogHeight {t U n κ l J V z M : ℝ} (hU : 100 ≤ U) (hMulLeU_2 : 10 * n ≤ U) (hUt : U ≤ t)
    (hValueNonneg_22 : 0 ≤ κ) (hκ : κ ≤ 2 / 5 * l ^ 2) (hJImpl : 0 ≤ J) (hV : 1 ≤ V) (hz0Impl : 0 ≤ z)
    (hzUImpl : z ≤ V * J / U ^ 4) (hM : M ≤ n * κ * z) :
    (1 + 3 / √t) * M + l ^ 2 * J / t ^ 13 ≤ l ^ 2 * (V * J) / U ^ 3 / 2 := by
  have hInfinitePlaceIdentity_2 : 0 < U := by linarith
  have ht1Impl : 1 ≤ t := by linarith
  have htposImpl : 0 < t := by linarith
  have hVJ : l ^ 2 * J / t ^ 13 ≤ l ^ 2 * (V * J) / t ^ 13 := by
    gcongr
    nlinarith
  suffices h : (1 + 3 / √t) * M + l ^ 2 * (V * J) / t ^ 13 ≤ l ^ 2 * (V * J) / U ^ 3 / 2 by linarith
  have hJImpl : 0 ≤ V * J := by positivity
  set X : ℝ := l ^ 2 * (V * J) with hX
  have hClosedBallMembership : 0 ≤ X := by positivity
  have hY0Impl : 0 ≤ X / U ^ 3 := by positivity
  have hNNRealEqBy : 3 ≤ √t := (Real.le_sqrt (by norm_num) htposImpl.le).2 (by linarith)
  have hLogIdentity_29 : 0 ≤ 1 + 3 / √t := by positivity
  have hfac : 1 + 3 / √t ≤ 2 := by
    have : 3 / √t ≤ 1 := (div_le_one (by linarith)).2 hNNRealEqBy
    linarith
  have hCoefBound : n * κ * z ≤ 1 / 25 * (X / U ^ 3) :=
    calc n * κ * z ≤ (U / 10 * (2 / 5 * l ^ 2)) * (V * J / U ^ 4) :=
          mul_le_mul (mul_le_mul (by linarith) hκ hValueNonneg_22 (by positivity)) hzUImpl hz0Impl (by positivity)
      _ = 1 / 25 * (X / U ^ 3) := by rw [hX]; field_simp; ring
  have hLamEqZeroLe : 50 * U ^ 3 ≤ t ^ 13 :=
    calc 50 * U ^ 3 ≤ U * U ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = U ^ 4 := by ring
      _ ≤ t ^ 4 := pow_le_pow_left₀ hInfinitePlaceIdentity_2.le hUt 4
      _ ≤ t ^ 13 := pow_le_pow_right₀ ht1Impl (by norm_num)
  have hMonomialIdentity_2 : X / t ^ 13 ≤ 1 / 50 * (X / U ^ 3) :=
    calc X / t ^ 13 ≤ X / (50 * U ^ 3) := div_le_div_of_nonneg_left hClosedBallMembership (by positivity) hLamEqZeroLe
      _ = 1 / 50 * (X / U ^ 3) := by ring
  have h1 : (1 + 3 / √t) * M ≤ (1 + 3 / √t) * (1 / 25 * (X / U ^ 3)) :=
    mul_le_mul_of_nonneg_left (hM.trans hCoefBound) hLogIdentity_29
  have h2 : (1 + 3 / √t) * (1 / 25 * (X / U ^ 3)) ≤ 2 * (1 / 25 * (X / U ^ 3)) :=
    mul_le_mul_of_nonneg_right hfac (by positivity)
  linarith

theorem dsimpPar : ArithmeticAllDegreesFormCondition_51 := by
  classical
  intro sigmaInProof_5 realInProof_89 logNonneg_4 A n S₀ S b C Q V U p j₀ J t G Ω hpre z hz j Z hZImpl
  dsimp only [expLogFinrank, LiftData.h, LiftData.ε]
  obtain ⟨-, -, hexpImpl, ⟨hLogNonneg_6, -, -⟩, -, -, -, -, -, -, -, -⟩ := logNonneg_4 hpre
  obtain ⟨hzt, -, hzUImpl⟩ := (realInProof_89 A.F n Q V U p j₀ J t G hpre.par).1 z hz
  obtain ⟨hParIdentity_2, -, hNLeQ, hParIdentity, hUt⟩ := hpre.par.hLe_4
  have mvPowerSeriesPderiv_2 : Q ^ 100 ≤ U := (Nat.le_mul_of_pos_right _ (by omega)).trans hLogNonneg_6
  have hMulLeU_2 : 10 * n ≤ U :=
    calc 10 * n ≤ Q * Q := Nat.mul_le_mul (by omega) hNLeQ
      _ = Q ^ 2 := (sq Q).symm
      _ ≤ Q ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ U := mvPowerSeriesPderiv_2
  have hleInProof : Q ≤ Q ^ 100 := Nat.le_self_pow (by norm_num) Q
  have hSigma : (100 : ℝ) ≤ U := by exact_mod_cast (show 100 ≤ U by omega)
  have extInProof : (1 : ℝ) ≤ U := by linarith
  have hMulIdentity_199 : 10 * (n : ℝ) ≤ U := by exact_mod_cast hMulLeU_2
  have hLeSelfPowIdentity_12 : (U : ℝ) ≤ t := (le_self_pow₀ extInProof (by norm_num)).trans hUt
  have ht1Impl : (1 : ℝ) ≤ t := by linarith
  have hKW : E.WidthExponentTheory.maxInProof_5 n * 530 ≠ 0 := by unfold E.WidthExponentTheory.maxInProof_5; omega
  have htJ : t ≤ J := (le_self_pow₀ ht1Impl hKW).trans hpre.par.level.2.1
  have hSigma_2 : (100 : ℝ) ≤ J := by linarith
  have hIdealEqBy : (0 : ℝ) < J := by linarith
  set a : Unit × Fin n → ℝ≥0 := Pi.single ((), j) 1 with ha
  have hsum : ∑ x, (a x : ℝ) = 1 := by
    rw [← NNReal.coe_sum, ha, Finset.sum_pi_single']
    simp
  have hcnImpl : (Fintype.card Unit : ℝ) * n ≤ t ^ 7 := by
    rw [Fintype.card_unit, Nat.cast_one, one_mul]
    exact (show (n : ℝ) ≤ t by linarith).trans (le_self_pow₀ ht1Impl (by norm_num))
  have hst : ∑ x, (a x : ℝ) ≤ t ^ 3 := by rw [hsum]; exact one_le_pow₀ ht1Impl
  have hSizesIdentity : z ∈ S₀.sizes := by rw [hpre.sizes]; exact hz
  obtain ⟨y₀, onePointData, cInProof_3, -, hD, hunitInProof_4⟩ := E.InlCondition.arithmeticArithmeticFilter.2 S₀ b C J t Z (fun _ => z) 0 a hpre.num
    hpre.factorialBound (fun _ => ⟨hSizesIdentity, E.arithmeticElimInr.2.1 Z _ 0 hZImpl ()⟩) (Real.rpow_nonneg hIdealEqBy.le _) hcnImpl hst
  obtain ⟨hHDBGt_2, hHDBGt, hD'⟩ := S.bGt.box.ext y₀ _ onePointData cInProof_3
  have hlam : S.lam = S₀.lam := hpre.above.eq.2.2.2.1
  refine ⟨A.B.derivationInProof_8 y₀, _, ⟨hHDBGt_2, hHDBGt, hD'.trans ?_⟩, ?_⟩
  · rw [hlam]
    have hz0Impl : 0 ≤ z := (sq_nonneg t).trans hzt
    have hENNRealGt : ∑ α : Unit, Ultralimits.eNNRealLeMetric n S₀.κ (fun j' => a (α, j')) * z ≤ n * S₀.κ * z := by
      rw [Fintype.sum_unique]
      have h1 : ∑ j', (a ((default : Unit), j') : ℝ) = 1 := by
        rw [← hsum, Fintype.sum_prod_type, Fintype.sum_unique fun x : Unit => ∑ y, (a (x, y) : ℝ)]
      have h2 := sumBound_57 S₀.hValueNonneg_3 (fun j' => a ((default : Unit), j'))
      rw [h1, mul_one] at h2
      exact mul_le_mul_of_nonneg_right h2 hz0Impl
    have hV1 : (1 : ℝ) ≤ V := by exact_mod_cast (show 1 ≤ V by omega)
    exact hD.trans (exceptionalLeLogHeight hSigma hMulIdentity_199 hLeSelfPowIdentity_12 S₀.hValueNonneg_3
      (hpre.num.zilberPinkHeightsIdentity.2.1.trans hpre.num.zilberPinkHeightsIdentity.2.2.2) hIdealEqBy.le hV1 hz0Impl hzUImpl hENNRealGt)
  · obtain ⟨B, hBcard, hB⟩ := hunitInProof_4
    refine ⟨S.W.filter fun P => P.1 ∈ B, ?_, fun P hP logHeightInProof_8 => ⟨?_, fun H hH => ?_⟩⟩
    · have hdim : (0 : ℝ) ≤ A.dim := zero_le_one.trans A.one_le_dim
      calc ((S.W.filter fun P => P.1 ∈ B).card : ℝ) ≤ B.card * A.dim :=
            filterLeCard_3 sigmaInProof_5 S.W B
        _ ≤ J ^ 5 * A.dim := mul_le_mul_of_nonneg_right hBcard hdim
        _ ≤ J ^ (11 / 2 : ℝ) / 2 * A.dim :=
            mul_le_mul_of_nonneg_right (powBoundInProof_120 (by linarith)) hdim
    · unfold MatrixCondition_2 OrthonormalCondition
      rw [linearIndependent_unique_iff]
      intro h
      have h1 := congrFun h ()
      simp at h1
    · have hP₀ : P.1 ∈ S₀.W := hpre.above.mem P hP
      have hMemInsertOfMemIdentity : P.1 ∉ B := fun h => logHeightInProof_8 (Finset.mem_filter.2 ⟨hP, h⟩)
      have hZModConditionIdentity : E.ZModCondition ((P.1 : ℕ) ^ n) Z H (J ^ (-1 / 3 : ℝ)) :=
        ⟨hH.1, hH.2.trans (expLePow_11 hSigma_2 hexpImpl)⟩
      have h1 : dist (A.A₀.reduceFiltration P.1 y₀) (S₀.ζ P.1 H a) ≤
          S₀.lam * (4 * ∑ x, (a x : ℝ) / t ^ 3 + (1 + ∑ x, (a x : ℝ)) / t ^ 4) :=
        hB P.1 hP₀ hMemInsertOfMemIdentity H hZModConditionIdentity
      have h2 : dist (S₀.ζ' P.1 H a) (S₀.ζ P.1 H a) ≤ S₀.eXImpl * ∑ x, (a x : ℝ) :=
        S₀.isOpenMemTarget P.1 hP₀ H a hH.1
      have hptImpl : S.mvPolynomialEqAeval (fun _ _ => (1 : A.idealMvPowerSeries)) a P H = S₀.ζ' P.1 H a := by
        have hmat : (Matrix.of fun (_ : Unit) (_ : Unit) => P.2 (1 : A.idealMvPowerSeries)) = 1 := by
          ext
          simp
        rw [SubReadSurjReadData.mvPolynomialEqAeval, hmat, (S.cont P hP).matrixNeZero.base H a hH.1, hpre.above.zeta]
      rw [SubmoduleMaskElimMaskData.resIdentity_27, hptImpl, hlam]
      have h1Impl : dist (A.A₀.reduceFiltration P.1 y₀) (S₀.ζ P.1 H a) ≤ S₀.lam * (4 / t ^ 3 + 2 / t ^ 4) :=
        h1.trans_eq (by rw [← Finset.sum_div, hsum]; ring)
      rw [hsum, mul_one] at h2
      have hX : S₀.eXImpl ≤ √(2 * n) * S₀.lam / t ^ 2 := hpre.num.eXImpl.2
      have hL0Impl : (0 : ℝ) ≤ S₀.lam := S₀.lam.2
      have key := mul_le_mul_of_nonneg_left (numberFieldNonneg hSigma hMulIdentity_199 hUt) hL0Impl
      have e : (S₀.lam : ℝ) * (4 / t ^ 3 + 2 / t ^ 4 + √(2 * (n : ℝ)) / t ^ 2) =
          S₀.lam * (4 / t ^ 3 + 2 / t ^ 4) + √(2 * n) * S₀.lam / t ^ 2 := by ring
      have e' : (S₀.lam : ℝ) * (1 / (2 * (U : ℝ) ^ 5)) = S₀.lam / (U : ℝ) ^ 5 / 2 := by ring
      have h3 := dist_triangle (A.A₀.reduceFiltration P.1 y₀) (S₀.ζ P.1 H a) (S₀.ζ' P.1 H a)
      rw [dist_comm (S₀.ζ P.1 H a)] at h3
      linarith only [h1Impl, h2, hX, key, e, e', h3]

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

end
