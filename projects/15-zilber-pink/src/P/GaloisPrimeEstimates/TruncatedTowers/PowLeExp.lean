module
public import P.GaloisPrimeEstimates.TruncatedTowers.TowerConstantsLeMul
public import P.GaloisPrimeEstimates.ScaleParameters.ScIdentity
public import P.GaloisPrimeEstimates.ScaleParameters.CardBound
public import P.BoxTileEstimates.PrimePowerDigitExpansions.AddEqLog
public import P.BoxTileEstimates.PrimePowerDigitExpansions.IsRatLeSqrt
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.PowLeMatrix
public import P.GaloisPrimeEstimates.ScaleParameters.CardBoundLeRfl
public import P.GaloisPrimeEstimates.PrimeDigitElements.MulLePow
import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction


set_option maxHeartbeats 800000 in
theorem powLeExp_7 (hH : NeZeroMeasurableConditionCondition) (c₁ : ℕ) : ∃ c : ℕ, ∀ (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g →
    ∀ (q₀ : Nat.Primes), ((q₀ : ℕ) : ℝ) ≤ sc.T → ∀ (Lp : ℕ) (t : TowerConstantsImpl g Lp), t.n ≤ sc.n → 0 < t.n →
    Real.exp (Lp * g.η) ≤ ((q₀ : ℕ) : ℝ) * (1 - 1 / sc.T) → ∀ k : ℕ,
    sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ ((q₀ : ℕ) : ℝ) ^ k → ((q₀ : ℕ) : ℝ) ^ k ≤ Real.exp sc.T →
    ∃ (sc' : UltrafilterTendstoAtTopRepData) (L : PrimesSubmoduleZModTopData) (G₀ e₀ ε₀ κ : ℝ)
      (submoduleSubmoduleZMod : ∀ r k, w.NeZeroSubmoduleZModDigitsData sc'.ω (L.submoduleInProof_18 k) sc'.n (t.trunc r).of_applyInProof G₀ G₀ e₀ sc'.τ ε₀)
      (Jm : ∀ r k, w.NeZeroSubmoduleZModDigitsData sc'.ω (L.M k) sc'.n (t.trunc r).of_applyInProof G₀ G₀ e₀ sc'.τ ε₀),
      L.SignIdentityWittVectorCondition c₁ sc' g t G₀ e₀ ε₀ ∧ L.q₀ = q₀ ∧ L.n = t.n ∧ 2 * L.b * L.n + L.b₀ = k ∧
      sc'.T = sc.T ^ 20 ∧ sc.T ^ 8 ≤ (L.N : ℝ) ∧ (L.N : ℝ) ≤ 2 * sc.T ^ 8 ∧ sc.T ^ 20 ≤ g.β ∧
      sc'.e ≤ (sc'.T ^ 2)⁻¹ ∧ 0 ≤ κ ∧ 16 * (L.n : ℝ) * κ * sc.T ≤ 1 ∧ 40 * sc'.e * √sc'.T ≤ 1 / (2 * sc.T) ∧
      sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧ sc.T ≤ sc'.T ∧ sc.e ≤ sc'.e ∧ sc.G ≤ sc'.G ∧
      sc'.τ ≤ sc.τ ∧ 10 * sc'.Y ^ sc'.n ≤ sc'.τ * (L.M 0 : ℝ) ∧
      (∀ r k (X : MixedSampleSpace → ZMod (L.submoduleInProof_18 k)), IsUniformLocal X → radius ((submoduleSubmoduleZMod r k).Y X) ≤ 2 * √sc.T) ∧
      (∀ (Γ : Type) (Z : MixedSampleSpace → Γ), Loc Z → H Z ≤ sc.T → ∀ r k (X : MixedSampleSpace → ZMod (L.M k)), IsUniformLocal X →
        -κ ≤ conePairing (entropyFiltration w.A.toGaussianGeometry Z) ((Jm r k).Y X)) ∧
      ∃ J' : w.AtTopMeasureCondition sc' (L.M 0) (t.trunc L.n).of_applyInProof, J'.Y = (Jm L.n 0).Y := by
  obtain ⟨cH, hF⟩ := cardBound_6 hH
  obtain ⟨C, hC⟩ : ∃ C, C = c₁ + 2 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 20 * C + 5 := ⟨_, rfl⟩
  obtain ⟨aH, haHImpl⟩ : ∃ aH, aH = a * cH := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = aH + c₁ := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = aH + a + 25 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1000 * (C₂ + d + aH + 2 * a + C + 5) := ⟨_, rfl⟩
  refine ⟨c, ?_⟩
  have hPowIdentity_34 : 200 * (C₂ + 5) ≤ c := by omega
  intro w sc g hR q₀ hq₀ Lp t subIff_4 htposImpl hIcoInclusion k prodMulDistribHprod hCardEqHY
  obtain ⟨⟨he, hArithmeticActionMemSubmodule⟩, hK, expInProof_150, hPowBound_72, hlo, hΛ, hScInProof_29, consValFinOne, hOneIdentity_12⟩ := hR
  have hTBound_2 : 100 ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : 1 ≤ sc.T := by linarith
  obtain ⟨hPowEqLeSelfPow_7, hCoefficientNorm_2, coefficientNormInProof_3, coefficientNormMvPolynomial⟩ := PowLePowRightLeSelfPowTheory.mulLePow_34 hTBound_2
  have hT0Impl : 0 < sc.T := by linarith
  have hAddBound_15 : 1 ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans hPowBound_72
  have filterInProof_54 : 0 < g.β := by linarith
  have logInProof_149 : 1 ≤ g.β * sc.T := by nlinarith
  have hMaxIdentity : ∀ m, m ≤ c → sc.T ^ m ≤ g.β := fun m hm => (pow_le_pow_right₀ coefficientNormInProof hm).trans hPowBound_72
  have hPowEqPowLePowRight_21 : ∀ m, m ≤ c → (g.β * sc.T) ^ m ≤ (g.β * sc.T) ^ c := fun m hm => pow_le_pow_right₀ logInProof_149 hm
  have hPowEqLeMulOfOneLeRight := PowLePowRightLeSelfPowTheory.notNonemptyIffEqEmptySumEmptyLe sc
  have hHahnSeriesIdentity : 1 ≤ sc.Y := by linarith [hPowEqLeMulOfOneLeRight.2]
  have hLogBound_39 : (sc.n : ℝ) ≤ sc.T := PowLePowRightLeSelfPowTheory.logLe_3 sc
  have hCastLeIdentity_5 : (t.n : ℝ) ≤ sc.T := (Nat.cast_le.2 subIff_4).trans hLogBound_39
  have hEqInProof_37 : sc.T ≤ sc.T ^ a := le_self_pow₀ coefficientNormInProof (by omega)
  have hPowEqLeTrans_4 : sc.T ≤ sc.T ^ 20 := le_self_pow₀ coefficientNormInProof (by norm_num)
  have hq1Impl : (1 : ℝ) ≤ ((q₀ : ℕ) : ℝ) := by exact_mod_cast q₀.2.one_lt.le
  have hT2Impl : sc.T ^ 2 ≤ sc.T ^ 20 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
  obtain ⟨b, b₀, b₁, hb1, hb₁, hb₀, valuationEqOneIffNotMem, hk, hu, hCardEqDivLeIff, submoduleZMod_7, hSubmoduleMatrixIdentity_13, hsize⟩ :=
    addEqLog C₂ q₀ (n := t.n) (n₁ := sc.n) (k := k) (T := sc.T ^ 20) (τ := g.β⁻¹) (Y := sc.Y)
      (β := g.β) subIff_4 (by linarith) (hq₀.trans hPowEqLeTrans_4) (by positivity) (inv_le_one_of_one_le₀ hAddBound_15) hAddBound_15 le_rfl hHahnSeriesIdentity
      (by
        have h1 : g.β * sc.T ^ 20 ≤ (g.β * sc.T) ^ 20 := PowLePowRightLeSelfPowTheory.powBoundInProof_25 hAddBound_15 hT0Impl.le (by norm_num)
        have h2 : 20 * (10 * (C₂ + 5) * (t.n + 1)) ≤ c * (sc.n + 1) := by
          have := Nat.mul_le_mul hPowIdentity_34 (Nat.succ_le_succ subIff_4)
          linarith
        refine le_trans ?_ prodMulDistribHprod
        gcongr sc.Y ^ sc.n * ?_
        calc (g.β * sc.T ^ 20) ^ (10 * (C₂ + 5) * (t.n + 1))
            ≤ ((g.β * sc.T) ^ 20) ^ (10 * (C₂ + 5) * (t.n + 1)) := by gcongr
          _ = (g.β * sc.T) ^ (20 * (10 * (C₂ + 5) * (t.n + 1))) := by rw [← pow_mul]
          _ ≤ (g.β * sc.T) ^ (c * (sc.n + 1)) := pow_le_pow_right₀ logInProof_149 h2)
      (by
        rw [show 2 * k * (sc.n + 2) = k * (2 * (sc.n + 2)) by ring, pow_mul]
        calc (((q₀ : ℕ) : ℝ) ^ k) ^ (2 * (sc.n + 2)) ≤ (Real.exp sc.T) ^ (2 * (sc.n + 2)) := by gcongr
          _ = Real.exp (((2 * (sc.n + 2) : ℕ) : ℝ) * sc.T) := by rw [← Real.exp_nat_mul]
          _ ≤ Real.exp (sc.T ^ 20) := by
            refine Real.exp_le_exp.2 ?_
            push_cast
            have h3 : 2 * ((sc.n : ℝ) + 2) ≤ 3 * sc.T := by linarith
            calc 2 * ((sc.n : ℝ) + 2) * sc.T ≤ 3 * sc.T * sc.T := mul_le_mul_of_nonneg_right h3 hT0Impl.le
              _ = 3 * sc.T ^ 2 := by ring
              _ ≤ sc.T ^ 20 := by nlinarith [sq_nonneg sc.T])
  obtain ⟨L, hLamIdentity_4, hLbImpl, hHlocNoeth_2, hHlocNoeth, hOneLeLog_2, hlocNoeth, -⟩ := PrimesSubmoduleZModTopData.isRatLeSqrt q₀ b b₀ b₁ t.n ⌈sc.T ^ 8⌉₊ hb1 hb₁
    hb₀ valuationEqOneIffNotMem (fun _ : MixedSampleSpace => ()) (AbsSubLeExpectEqSumDivCardTheory.locGtC ())
  have hqm : ∀ m m' : ℕ, m ≤ m' → ((q₀ : ℕ) : ℝ) ^ m ≤ ((q₀ : ℕ) : ℝ) ^ m' := fun m m' h =>
    pow_le_pow_right₀ hq1Impl h
  have hPowEqBy_162 : ∀ m, b₁ ≤ m → sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ ((q₀ : ℕ) : ℝ) ^ m := by
    intro m hm
    have h1 : g.β * sc.T ^ a ≤ (g.β * sc.T ^ 20) ^ a := by
      rw [mul_pow]
      gcongr
      exact le_self_pow₀ hAddBound_15 (by omega)
    have h2 : (g.β * sc.T ^ a) ^ cH ≤ (g.β * sc.T ^ 20) ^ C₂ := by
      have h3 : 1 ≤ g.β * sc.T ^ 20 := one_le_mul_of_one_le_of_one_le hAddBound_15 (coefficientNormInProof.trans hPowEqLeTrans_4)
      calc (g.β * sc.T ^ a) ^ cH ≤ ((g.β * sc.T ^ 20) ^ a) ^ cH := by gcongr
        _ = (g.β * sc.T ^ 20) ^ aH := by rw [← pow_mul, haHImpl]
        _ ≤ (g.β * sc.T ^ 20) ^ C₂ := pow_le_pow_right₀ h3 (by omega)
    calc sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ C₂ := by gcongr
      _ ≤ ((q₀ : ℕ) : ℝ) ^ b₁ := hSubmoduleMatrixIdentity_13
      _ ≤ ((q₀ : ℕ) : ℝ) ^ m := hqm _ _ hm
  have hExpIdentity_65 : ∀ m, m ≤ k → ((q₀ : ℕ) : ℝ) ^ m ≤ Real.exp sc.T := fun m hm => (hqm _ _ hm).trans hCardEqHY
  have hScInProof_10 : b₁ ≤ b₀ := by omega
  have integerInProof_15 : ∀ j, sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ ((L.submoduleInProof_18 j : ℕ) : ℝ) ∧
      ((L.submoduleInProof_18 j : ℕ) : ℝ) ≤ Real.exp sc.T := by
    intro j
    simp only [PrimesSubmoduleZModTopData.submoduleInProof_18, Nat.cast_pow, hLamIdentity_4, hLbImpl, hHlocNoeth_2, hOneLeLog_2]
    refine ⟨hPowEqBy_162 _ (by omega), hExpIdentity_65 _ ?_⟩
    rw [← hk]
    have h1 : 2 * b * (t.n - j - 1) ≤ 2 * b * (t.n - 1) := Nat.mul_le_mul_left _ (by omega)
    have h2 : b + 2 * b * (t.n - 1) ≤ 2 * b * t.n := by
      obtain ⟨m, hm⟩ : ∃ m, t.n = m + 1 := ⟨t.n - 1, by omega⟩
      rw [hm, Nat.add_sub_cancel]
      ring_nf
      omega
    omega
  have hM : ∀ j, sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ ((L.M j : ℕ) : ℝ) ∧
      ((L.M j : ℕ) : ℝ) ≤ Real.exp sc.T := by
    intro j
    simp only [PrimesSubmoduleZModTopData.M, Nat.cast_pow, hLamIdentity_4, hLbImpl, hHlocNoeth_2, hOneLeLog_2]
    refine ⟨hPowEqBy_162 _ (by omega), hExpIdentity_65 _ ?_⟩
    rw [← hk]
    have h1 : 2 * b * (t.n - j) ≤ 2 * b * t.n := Nat.mul_le_mul_left _ (by omega)
    omega
  have hM0Impl : ((L.M 0 : ℕ) : ℝ) = ((q₀ : ℕ) : ℝ) ^ k := by
    simp only [PrimesSubmoduleZModTopData.M, Nat.cast_pow, hLamIdentity_4, hLbImpl, hHlocNoeth_2, hOneLeLog_2, Nat.sub_zero, hk]
  have hPowEqPowLePowRight_96 : sc.T ^ 5 ≤ sc.T ^ a := pow_le_pow_right₀ coefficientNormInProof (by omega)
  have hn1 : (t.n : ℝ) + 1 ≤ 2 * sc.T := by linarith
  have hPowIdentity_70 : (sc.T ^ a)⁻¹ ≤ (sc.T ^ (20 * C))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (by omega))
  have submoduleZMod_124 : 10 * sc.Y ^ sc.n ≤ g.β⁻¹ * ((L.M 0 : ℕ) : ℝ) := by
    rw [hM0Impl, ← div_eq_inv_mul, le_div_iff₀ filterInProof_54]
    have h1 : 10 * g.β ≤ g.β * sc.T := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) filterInProof_54.le
    have h2 : c * (sc.n + 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    calc 10 * sc.Y ^ sc.n * g.β = sc.Y ^ sc.n * (10 * g.β) := by ring
      _ ≤ sc.Y ^ sc.n * (g.β * sc.T) := by gcongr
      _ ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) := by gcongr; exact le_self_pow₀ logInProof_149 h2
      _ ≤ ((q₀ : ℕ) : ℝ) ^ k := prodMulDistribHprod
  have hPowEqPowBound_4 : g.β * sc.T ^ a ≤ (g.β * sc.T) ^ a := PowLePowRightLeSelfPowTheory.powBoundInProof_25 hAddBound_15 hT0Impl.le (by omega)
  have hPowEqOneLeMulOfOneLeOfOneLe_2 : 1 ≤ g.β * sc.T ^ a := one_le_mul_of_one_le_of_one_le hAddBound_15 (coefficientNormInProof.trans hEqInProof_37)
  have hAlgebraMapEqMvPolynomial : (g.β * sc.T ^ a) ^ (cH + 1) ≤ (g.β * sc.T) ^ (aH + a) := by
    calc (g.β * sc.T ^ a) ^ (cH + 1) ≤ ((g.β * sc.T) ^ a) ^ (cH + 1) := by gcongr
      _ = (g.β * sc.T) ^ (aH + a) := by rw [← pow_mul, haHImpl]; ring_nf
  have hPowEqBy_74 : (g.β * sc.T ^ a) ^ (cH + 1) * sc.T ^ a ≤ (g.β * sc.T) ^ (aH + 2 * a) := by
    have h1 := hAlgebraMapEqMvPolynomial
    have h2 : sc.T ^ a ≤ (g.β * sc.T) ^ a := by
      gcongr; exact le_mul_of_one_le_left hT0Impl.le hAddBound_15
    calc (g.β * sc.T ^ a) ^ (cH + 1) * sc.T ^ a ≤ (g.β * sc.T) ^ (aH + a) * (g.β * sc.T) ^ a := by
          gcongr
      _ = (g.β * sc.T) ^ (aH + 2 * a) := by rw [← pow_add]; ring_nf
  have hPowIdentity_103 : sc.T ≤ (g.β * sc.T ^ a) ^ (cH + 1) :=
    (hEqInProof_37.trans (le_mul_of_one_le_left (by positivity) hAddBound_15)).trans (le_self_pow₀ hPowEqOneLeMulOfOneLeOfOneLe_2 (by omega))
  have hPowEqBy_82 : (sc.T ^ a)⁻¹ ≤ 1 / sc.T := by
    rw [one_div]; exact inv_anti₀ hT0Impl hEqInProof_37
  have hPowEqBy_63 : g.β⁻¹ ≤ ((sc.T ^ a)⁻¹ / sc.T) ^ 4 := by
    have h : ((sc.T ^ a)⁻¹ / sc.T) ^ 4 = (sc.T ^ (4 * (a + 1)))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul']
    rw [h]
    exact inv_anti₀ (by positivity) (hMaxIdentity _ (by omega))
  have hPowEqBy_86 : ((g.β * sc.T ^ a) ^ (cH + 1) / (sc.T ^ a)⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rw [div_inv_eq_mul]
    calc ((g.β * sc.T ^ a) ^ (cH + 1) * sc.T ^ a) ^ 20 ≤ ((g.β * sc.T) ^ (aH + 2 * a)) ^ 20 := by
          gcongr
      _ = (g.β * sc.T) ^ (20 * (aH + 2 * a)) := by rw [← pow_mul]; ring_nf
      _ ≤ (g.β * sc.T) ^ c := hPowEqPowLePowRight_21 _ (by omega)
      _ ≤ sc.ω.Λ := hΛ
  let tEq : UltrafilterTendstoAtTopRepData := ⟨sc.ω, sc.n, sc.T, (sc.T ^ a)⁻¹, g.β⁻¹, (g.β * sc.T ^ a) ^ (cH + 1), sc.lo, sc.Y,
    sc.existsComputableEffectiveCase, sc.nBound, sc.hLogLeT, sc.tEqLeSelfPowLe, hPowIdentity_103, by positivity, hPowEqBy_82, by positivity, hPowEqBy_63, hPowEqBy_86⟩
  have hPowIdentity_102 : 0 < sc.T ^ 20 := by positivity
  have hTsubC : sc.T ^ 20 ≤ sc.T ^ (20 * C) := pow_le_pow_right₀ coefficientNormInProof (by omega)
  have hMaxEqBy_7 : sc.T ^ 20 ≤ max sc.G ((g.β * sc.T) ^ d) := by
    refine le_max_of_le_right ?_
    calc sc.T ^ 20 ≤ (g.β * sc.T) ^ 20 := by gcongr; exact le_mul_of_one_le_left hT0Impl.le hAddBound_15
      _ ≤ (g.β * sc.T) ^ d := pow_le_pow_right₀ logInProof_149 (by omega)
  have hPowEqBy_73 : (sc.T ^ (20 * C))⁻¹ ≤ 1 / sc.T ^ 20 := by
    rw [one_div]; exact inv_anti₀ hPowIdentity_102 hTsubC
  have hPowEqBy_87 : g.β⁻¹ ≤ ((sc.T ^ (20 * C))⁻¹ / sc.T ^ 20) ^ 4 := by
    have h : ((sc.T ^ (20 * C))⁻¹ / sc.T ^ 20) ^ 4 = (sc.T ^ (4 * (20 * C + 20)))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_add, inv_pow, ← pow_mul']
    rw [h]
    exact inv_anti₀ (by positivity) (hMaxIdentity _ (by omega))
  have hee : sc.e ≤ (sc.T ^ (20 * C))⁻¹ :=
    he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (by omega)))
  have hMaxEqBy_9 : (max sc.G ((g.β * sc.T) ^ d) / (sc.T ^ (20 * C))⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rcases le_total sc.G ((g.β * sc.T) ^ d) with h | h
    · rw [max_eq_right h, div_inv_eq_mul]
      have h2 : sc.T ^ (20 * C) ≤ (g.β * sc.T) ^ (20 * C) := by gcongr; exact le_mul_of_one_le_left hT0Impl.le hAddBound_15
      calc ((g.β * sc.T) ^ d * sc.T ^ (20 * C)) ^ 20 ≤ ((g.β * sc.T) ^ d * (g.β * sc.T) ^ (20 * C)) ^ 20 := by
            gcongr
        _ = (g.β * sc.T) ^ (20 * (d + 20 * C)) := by rw [← pow_add, ← pow_mul]; ring_nf
        _ ≤ (g.β * sc.T) ^ c := hPowEqPowLePowRight_21 _ (by omega)
        _ ≤ sc.ω.Λ := hΛ
    · rw [max_eq_left h]
      refine le_trans ?_ sc.hPowBound
      have hG0Impl : 0 ≤ sc.G := by linarith [sc.maxBound]
      exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left hG0Impl sc.valuePos hee) 20
  let sc' : UltrafilterTendstoAtTopRepData := ⟨sc.ω, sc.n, sc.T ^ 20, (sc.T ^ (20 * C))⁻¹, g.β⁻¹, max sc.G ((g.β * sc.T) ^ d), sc.lo,
    sc.Y, sc.existsComputableEffectiveCase, sc.nBound, sc.hLogLeT.trans hPowEqLeTrans_4, sc.tEqLeSelfPowLe.trans hPowEqLeTrans_4, hMaxEqBy_7, by positivity, hPowEqBy_73, by positivity,
    hPowEqBy_87, hMaxEqBy_9⟩
  have hPowEqBy_50 : (sc.T ^ a) ^ cH ≤ sc.T ^ c := by
    rw [← pow_mul, ← haHImpl]; exact pow_le_pow_right₀ coefficientNormInProof (by omega)
  have hStepIdentity_2 : SubringOrderExponentTestData cH tEq g (sc.T ^ a) := by
    have hPowEqBy_39 : (g.β * sc.T ^ a) ^ cH ≤ (g.β * sc.T) ^ c := by
      calc (g.β * sc.T ^ a) ^ cH ≤ ((g.β * sc.T) ^ a) ^ cH := by gcongr
        _ = (g.β * sc.T) ^ aH := by rw [← pow_mul, haHImpl]
        _ ≤ (g.β * sc.T) ^ c := hPowEqPowLePowRight_21 _ (by omega)
    exact ⟨hK.trans hEqInProof_37, expInProof_150.trans hEqInProof_37, hPowEqBy_50.trans hPowBound_72, hPowEqBy_39.trans hlo, hPowEqBy_39.trans hΛ, hScInProof_29,
      PowLePowRightLeSelfPowTheory.gcongrInProof_3 consValFinOne (inv_anti₀ (by positivity) hPowEqBy_50), hOneIdentity_12⟩
  have hJImpl : ∀ (q : ℕ) [NeZero q] (r : ℕ), sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ (q : ℝ) →
      (q : ℝ) ≤ Real.exp sc.T → Nonempty (w.AtTopMeasureCondition tEq q (t.trunc r).of_applyInProof) := by
    intro q _ r h1 h2
    refine hF w tEq g (sc.T ^ a) hEqInProof_37 le_rfl hStepIdentity_2 (pow_le_pow_right₀ hPowEqOneLeMulOfOneLeOfOneLe_2 (by omega))
      (inv_anti₀ (by positivity) (hPowEqBy_50.trans hPowBound_72)) le_rfl _ q ?_ (DepTauCardDepData.ofApply_2 _)
      (DepTauCardDepData.ofApplyLeOne _) h1 h2
    refine DepTauCardDepData.measurableConditionOfApply _ fun i => ?_
    show min (t.finiteTypeEqSpec i) r - min (t.finiteTypeEqSpec (i + Lp)) r ≤ sc.n
    have h3 := t.anti (Nat.zero_le i)
    have h4 : t.finiteTypeEqSpec 0 = t.n := rfl
    omega
  let submoduleSubmoduleZMod : ∀ r j, w.NeZeroSubmoduleZModDigitsData sc'.ω (L.submoduleInProof_18 j) sc'.n (t.trunc r).of_applyInProof ((g.β * sc.T ^ a) ^ (cH + 1))
      ((g.β * sc.T ^ a) ^ (cH + 1)) (sc.T ^ a)⁻¹ sc'.τ (sc.T ^ a)⁻¹ :=
    fun r j => (Classical.choice (hJImpl (L.submoduleInProof_18 j) r (integerInProof_15 j).1 (integerInProof_15 j).2)).toNeZeroSubmoduleZModDigitsData
  let Jm : ∀ r j, w.NeZeroSubmoduleZModDigitsData sc'.ω (L.M j) sc'.n (t.trunc r).of_applyInProof ((g.β * sc.T ^ a) ^ (cH + 1))
      ((g.β * sc.T ^ a) ^ (cH + 1)) (sc.T ^ a)⁻¹ sc'.τ (sc.T ^ a)⁻¹ :=
    fun r j => (Classical.choice (hJImpl (L.M j) r (hM j).1 (hM j).2)).toNeZeroSubmoduleZModDigitsData
  have differentiableAtInProof_33 : (g.β * sc.T ^ a) ^ (cH + 1) ≤ max sc.G ((g.β * sc.T) ^ d) :=
    le_max_of_le_right (hAlgebraMapEqMvPolynomial.trans (pow_le_pow_right₀ logInProof_149 (by omega)))
  have hScEqBy : L.SignIdentityWittVectorCondition c₁ sc' g t ((g.β * sc.T ^ a) ^ (cH + 1)) (sc.T ^ a)⁻¹ (sc.T ^ a)⁻¹ := by
    have hPowEqPowMul_7 : (sc.T ^ 20) ^ c₁ ≤ sc.T ^ c := by
      rw [← pow_mul]; exact pow_le_pow_right₀ coefficientNormInProof (by omega)
    have hPowEqBy_44 : (g.β * sc.T ^ 20) ^ c₁ ≤ (g.β * sc.T) ^ c := by
      calc (g.β * sc.T ^ 20) ^ c₁ ≤ ((g.β * sc.T) ^ 20) ^ c₁ := by
            gcongr; exact PowLePowRightLeSelfPowTheory.powBoundInProof_25 hAddBound_15 hT0Impl.le (by norm_num)
        _ = (g.β * sc.T) ^ (20 * c₁) := by rw [← pow_mul]
        _ ≤ (g.β * sc.T) ^ c := hPowEqPowLePowRight_21 _ (by omega)
    have hPowEqCoefficientNorm : 1 ≤ sc.T ^ 20 := coefficientNormInProof.trans hPowEqLeTrans_4
    refine
      { logBound := ⟨⟨?_, le_rfl⟩, hK.trans hPowEqLeTrans_4, expInProof_150.trans hPowEqLeTrans_4, hPowEqPowMul_7.trans hPowBound_72, hPowEqBy_44.trans hlo, hPowEqBy_44.trans hΛ,
          hScInProof_29, PowLePowRightLeSelfPowTheory.gcongrInProof_3 consValFinOne (inv_anti₀ (by positivity) hPowEqPowMul_7), hOneIdentity_12⟩
        hSubalgebraBound := by rw [hLamIdentity_4]; exact hq₀.trans hPowEqLeTrans_4
        n_eq := hOneLeLog_2.symm
        addBound_6 := by rw [hOneLeLog_2]; exact subIff_4
        card_le := by show (L.n : ℝ) + 2 ≤ sc.T ^ 20; rw [hOneLeLog_2]; linarith
        logPos := by
          show Real.exp (Lp * g.η) ≤ ((L.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T ^ 20)
          rw [hLamIdentity_4]
          refine hIcoInclusion.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
          have := one_div_le_one_div_of_le hT0Impl hPowEqLeTrans_4
          linarith
        hCardBound_2 := by
          show (sc.T ^ 20) ^ c₁ ≤ (((L.q₀ : ℕ) ^ L.b : ℕ) : ℝ)
          rw [Nat.cast_pow, hLamIdentity_4, hLbImpl]
          exact (pow_le_pow_right₀ hPowEqCoefficientNorm (by omega)).trans hu
        hCardBound_4 := by
          show 8 * ((L.n : ℝ) + 1) / (((L.q₀ : ℕ) ^ L.b : ℕ) : ℝ) ≤ g.β⁻¹
          rw [Nat.cast_pow, hLamIdentity_4, hLbImpl, hOneLeLog_2]
          exact hCardEqDivLeIff
        expIdentityBound := by
          intro P hP
          show 4 * ((L.n : ℝ) + 1) * ((P : ℕ) : ℝ) ^ sc.n / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ ≤ g.β⁻¹ / 8
          rw [hLamIdentity_4, hHlocNoeth, hOneLeLog_2, div_le_iff₀ (by positivity)]
          have hPY : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n :=
            pow_le_pow_left₀ (by positivity) (sc.existsComputableEffectiveCase P hP).2 _
          have h1 : 4 * ((t.n : ℝ) + 1) * ((P : ℕ) : ℝ) ^ sc.n ≤ 4 * ((t.n : ℝ) + 1) * sc.Y ^ sc.n :=
            mul_le_mul_of_nonneg_left hPY (by positivity)
          linarith
        hPowBound_12 := by
          show sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ c₁ ≤ ((L.q₀ : ℕ) : ℝ) ^ L.b₁
          rw [hLamIdentity_4, hHlocNoeth]
          refine le_trans ?_ hSubmoduleMatrixIdentity_13
          gcongr
          · exact one_le_mul_of_one_le_of_one_le hAddBound_15 hPowEqCoefficientNorm
          · omega
        size_le := by
          show ((L.n : ℝ) + 2) * (2 * L.b * L.n + L.b + L.b₀ + L.b₁) * Real.log (L.q₀ : ℕ) ≤ sc.T ^ 20
          rw [hOneLeLog_2, hLbImpl, hHlocNoeth_2, hHlocNoeth, hLamIdentity_4]
          exact hsize
        hValuePos_8 := by positivity
        share := by
          show ((L.n : ℝ) + 1) * (sc.T ^ a)⁻¹ + (sc.T ^ (20 * C))⁻¹ / 2 ≤ 1 / 10
          rw [hOneLeLog_2]
          have h1 : ((t.n : ℝ) + 1) * (sc.T ^ a)⁻¹ ≤ 1 / 20 := by
            rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
            linarith
          have h2 : (sc.T ^ (20 * C))⁻¹ ≤ 1 / 10 := by
            rw [one_div]
            exact inv_anti₀ (by norm_num) (by linarith)
          linarith
        hCardBound_6 := by
          show 60 * ((L.n : ℝ) + 1) * (sc.T ^ a)⁻¹ ≤ (sc.T ^ (20 * C))⁻¹
          rw [hOneLeLog_2, ha, pow_add, mul_inv]
          have h1 : 60 * ((t.n : ℝ) + 1) * (sc.T ^ 5)⁻¹ ≤ 1 := by
            rw [← div_eq_mul_inv, div_le_one (by positivity)]
            linarith
          calc 60 * ((t.n : ℝ) + 1) * ((sc.T ^ (20 * C))⁻¹ * (sc.T ^ 5)⁻¹)
              = (sc.T ^ (20 * C))⁻¹ * (60 * ((t.n : ℝ) + 1) * (sc.T ^ 5)⁻¹) := by ring
            _ ≤ (sc.T ^ (20 * C))⁻¹ * 1 := by gcongr
            _ = (sc.T ^ (20 * C))⁻¹ := mul_one _
        hOneBound_3 := one_le_pow₀ hPowEqOneLeMulOfOneLeOfOneLe_2
        hLogBound_6 := by
          show Real.log ((g.β * sc.T ^ a) ^ (cH + 1) / (sc.T ^ a)⁻¹) ≤ sc.T ^ 20
          rw [div_inv_eq_mul]
          have h1 : (g.β * sc.T ^ a) ^ (cH + 1) * sc.T ^ a ≤ sc.Y :=
            hPowEqBy_74.trans ((hPowEqPowLePowRight_21 _ (by omega)).trans (hlo.trans hPowEqLeMulOfOneLeRight.1))
          have h2 := Real.log_le_log (by positivity) h1
          have h3 : 0 ≤ Real.log sc.Y := Real.log_nonneg hHahnSeriesIdentity
          have h4 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.nBound
          have h5 : Real.log sc.Y ≤ sc.n * Real.log sc.Y := le_mul_of_one_le_left h3 h4
          linarith [sc.hLogLeT]
        hAlgebraMapBound := by
          show 10 ^ 5 * ((L.n : ℝ) + 1) ^ 2 * sc.T ^ 20 * (g.β * sc.T ^ a) ^ (cH + 1) ≤
            max sc.G ((g.β * sc.T) ^ d)
          rw [hOneLeLog_2]
          refine le_max_of_le_right ?_
          have h1 : 10 ^ 5 * ((t.n : ℝ) + 1) ^ 2 ≤ sc.T ^ 5 := by
            have h2 : ((t.n : ℝ) + 1) ^ 2 ≤ 4 * sc.T ^ 2 := by
              have := pow_le_pow_left₀ (by positivity) hn1 2
              linarith [show (2 * sc.T) ^ 2 = 4 * sc.T ^ 2 by ring]
            have h3 : 4 * 10 ^ 5 * sc.T ^ 2 ≤ sc.T ^ 5 := by
              have h4 : 10 ^ 6 ≤ sc.T ^ 3 := by
                calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
                  _ ≤ sc.T ^ 3 := by gcongr
              calc 4 * 10 ^ 5 * sc.T ^ 2 ≤ sc.T ^ 3 * sc.T ^ 2 := by gcongr; linarith
                _ = sc.T ^ 5 := by ring
            linarith
          have h5 : sc.T ^ 5 * sc.T ^ 20 ≤ (g.β * sc.T) ^ 25 := by
            rw [← pow_add]; gcongr; exact le_mul_of_one_le_left hT0Impl.le hAddBound_15
          calc 10 ^ 5 * ((t.n : ℝ) + 1) ^ 2 * sc.T ^ 20 * (g.β * sc.T ^ a) ^ (cH + 1)
              ≤ sc.T ^ 5 * sc.T ^ 20 * (g.β * sc.T) ^ (aH + a) := by gcongr
            _ ≤ (g.β * sc.T) ^ 25 * (g.β * sc.T) ^ (aH + a) := by gcongr
            _ = (g.β * sc.T) ^ d := by rw [← pow_add, hd]; ring_nf }
    show (sc.T ^ (20 * C))⁻¹ ≤ ((sc.T ^ 20) ^ c₁)⁻¹
    rw [← pow_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (by omega))
  have hderivPowAt : (1 : ℝ) ≤ sc.T ^ 8 := one_le_pow₀ coefficientNormInProof
  have hsq : √(sc.T ^ 20) = sc.T ^ 10 := by
    rw [show sc.T ^ 20 = (sc.T ^ 10) ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
  refine ⟨sc', L, (g.β * sc.T ^ a) ^ (cH + 1), (sc.T ^ a)⁻¹, (sc.T ^ a)⁻¹, 100 * (sc.T ^ a)⁻¹ * sc.T, submoduleSubmoduleZMod, Jm,
    hScEqBy, hLamIdentity_4, hOneLeLog_2, by rw [hLbImpl, hOneLeLog_2, hHlocNoeth_2]; exact hk, rfl, ?_, ?_, hMaxIdentity 20 (by omega), ?_, by positivity, ?_, ?_,
    rfl, rfl, rfl, rfl, hPowEqLeTrans_4, hee, le_max_left _ _, hArithmeticActionMemSubmodule, submoduleZMod_124, ?_, ?_, ?_⟩
  · rw [hlocNoeth]; exact Nat.le_ceil _
  · rw [hlocNoeth]
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ sc.T ^ 8 by positivity)
    linarith
  · show (sc.T ^ (20 * C))⁻¹ ≤ ((sc.T ^ 20) ^ 2)⁻¹
    rw [← pow_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (by omega))
  · rw [hOneLeLog_2]
    have h1 : 1600 * (t.n : ℝ) * sc.T ^ 2 ≤ sc.T ^ a := by
      have h2 : 1600 * (t.n : ℝ) * sc.T ^ 2 ≤ 1600 * sc.T * sc.T ^ 2 := by gcongr
      have h3 : 1600 * sc.T * sc.T ^ 2 ≤ sc.T ^ 5 := by
        have h4 := hCoefficientNorm_2
        calc 1600 * sc.T * sc.T ^ 2 ≤ sc.T ^ 3 * sc.T ^ 2 := by gcongr
          _ = sc.T ^ 5 := by ring
      linarith
    calc 16 * (t.n : ℝ) * (100 * (sc.T ^ a)⁻¹ * sc.T) * sc.T = (1600 * (t.n : ℝ) * sc.T ^ 2) * (sc.T ^ a)⁻¹ := by
          ring
      _ ≤ sc.T ^ a * (sc.T ^ a)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ (by positivity)
  · show 40 * (sc.T ^ (20 * C))⁻¹ * √(sc.T ^ 20) ≤ 1 / (2 * sc.T)
    rw [hsq, le_div_iff₀ (by positivity)]
    have h1 : 80 * sc.T ^ 11 ≤ sc.T ^ (20 * C) := by
      calc 80 * sc.T ^ 11 ≤ sc.T * sc.T ^ 11 := by gcongr; linarith
        _ = sc.T ^ 12 := by ring
        _ ≤ sc.T ^ (20 * C) := pow_le_pow_right₀ coefficientNormInProof (by omega)
    calc 40 * (sc.T ^ (20 * C))⁻¹ * sc.T ^ 10 * (2 * sc.T) = (80 * sc.T ^ 11) * (sc.T ^ (20 * C))⁻¹ := by ring
      _ ≤ sc.T ^ (20 * C) * (sc.T ^ (20 * C))⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ (by positivity)
  · intro r j X hX
    exact PairMemDomUpperData.AtTopMeasureCondition.filterLeB w _ hX
  · intro Γ Z hZImpl hH r j X hX
    rw [matrixIdentity]
    exact PairMemDomUpperData.AtTopMeasureCondition.mulLeMatrix w (Classical.choice (hJImpl (L.M j) r (hM j).1 (hM j).2)) hX hZImpl hH
  · exact PairMemDomUpperData.AtTopMeasureCondition.tendstoDistinct w (sc' := sc')
      (Classical.choice (hJImpl (L.M 0) L.n (hM 0).1 (hM 0).2)) rfl rfl rfl rfl hPowEqLeTrans_4 hPowIdentity_70 differentiableAtInProof_33 le_rfl submoduleZMod_124

end ZeroFreeHalfPlane
