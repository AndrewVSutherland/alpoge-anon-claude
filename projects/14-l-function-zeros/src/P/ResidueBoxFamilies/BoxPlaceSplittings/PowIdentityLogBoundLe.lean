module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.GaloisPrimeEstimates.TruncatedTowers.MulBound2
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.BoxStTheory

open ZeroFreeHalfPlane ArithmeticProofFramework.ResidueGeometry

theorem powBoundInProof_1144 (sc : UltrafilterTendstoAtTopRepData) :
    binEntropyBound (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T ≤ 6 / sc.T ^ 2 := by
  have hT0Impl : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hPowEqPolynomial : 0 < sc.T := by linarith
  have he := sc.valuePos
  have he1 : sc.e ≤ 1 / sc.T := sc.addLeLog
  have inlInProof_57 := sc.valuePos_2
  have hτ : sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.hPowBound_2
  have hEBound : sc.e / sc.T ≤ 1 / sc.T ^ 2 := by
    rw [div_le_iff₀ hPowEqPolynomial]
    calc sc.e ≤ 1 / sc.T := he1
      _ = 1 / sc.T ^ 2 * sc.T := by field_simp
  have hPowEqBy_26 : sc.τ ≤ 1 / sc.T ^ 8 := by
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := hτ
      _ ≤ (1 / sc.T ^ 2) ^ 4 := by gcongr
      _ = 1 / sc.T ^ 8 := by ring
  have hExpBound_10 : (sc.T ^ 10)⁻¹ ≤ 1 / sc.T ^ 8 := by
    rw [inv_eq_one_div]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [pow_pos hPowEqPolynomial 8, pow_le_pow_left₀ (by norm_num) hT0Impl 2]
  set x := 2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ with hx
  have hx0 : 0 ≤ x := by positivity
  have hPowLeX_3 : x ≤ 4 / sc.T ^ 8 := by rw [hx]; linarith [show 4 / sc.T ^ 8 = 2 * (1 / sc.T ^ 8) + 2 * (1 / sc.T ^ 8) by ring]
  have hderivPowAt : 4 / sc.T ^ 8 ≤ 1 / sc.T ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos hPowEqPolynomial 2, pow_le_pow_left₀ (by norm_num) hT0Impl 6, show sc.T ^ 8 = sc.T ^ 6 * sc.T ^ 2 by ring]
  have hx2 : x ≤ 1 / sc.T ^ 2 := hPowLeX_3.trans hderivPowAt
  have h12 : x ≤ 1 / 2 := hx2.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
  have hu : x ≤ 2 * (2 / sc.T ^ 2) ^ 4 := by
    refine hPowLeX_3.trans ?_
    rw [show 2 * (2 / sc.T ^ 2) ^ 4 = 32 / sc.T ^ 8 by ring]
    gcongr; norm_num
  have hxTImpl : x * sc.T ≤ √x := by
    have hs : √x ≤ 1 / sc.T := by
      rw [Real.sqrt_le_left (by positivity)]
      calc x ≤ 1 / sc.T ^ 2 := hx2
        _ = (1 / sc.T) ^ 2 := by ring
    have hsx : √x * √x = x := Real.mul_self_sqrt hx0
    have hs0 : 0 ≤ √x := Real.sqrt_nonneg x
    calc x * sc.T = √x * (√x * sc.T) := by rw [← mul_assoc, hsx]
      _ ≤ √x * 1 := by
          gcongr
          calc √x * sc.T ≤ 1 / sc.T * sc.T := by gcongr
            _ = 1 := by field_simp
      _ = √x := mul_one _
  have := mulBoundInProof_9 hx0 (by positivity) h12 hu hxTImpl
  linarith [show 3 * (2 / sc.T ^ 2) = 6 / sc.T ^ 2 by ring]

theorem powIdentity_165 (sc : UltrafilterTendstoAtTopRepData) (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) :
    ∃ y : ℝ, 0 < y ∧ 51 ≤ y ∧ y ^ 9 = sc.T ∧ sc.T ^ (1 / 1000 : ℝ) ≤ y ∧ ResidueFamilyEstimates.oneInProof sc 2 = y⁻¹ := by
  have hT0Impl : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hPowEqPolynomial : 0 < sc.T := by linarith
  refine ⟨sc.T ^ (1 / 9 : ℝ), by positivity, ?_, ?_, ?_, ?_⟩
  · by_contra h
    push Not at h
    have h9Impl : (sc.T ^ (1 / 9 : ℝ)) ^ 9 < (51 : ℝ) ^ 9 := pow_lt_pow_left₀ h (by positivity) (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hPowEqPolynomial.le] at h9Impl
    norm_num at h9Impl
    have h1 := hT.1
    have h2 : (2334165173090451 : ℝ) < 10 ^ 5000 :=
      lt_of_lt_of_le (by norm_num : (2334165173090451 : ℝ) < 10 ^ 16) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    exact lt_irrefl _ ((h9Impl.trans h2).trans_le h1)
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hPowEqPolynomial.le, show (1 / 9 : ℝ) * ((9 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  · exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  · unfold ResidueFamilyEstimates.oneInProof
    rw [show -((1 / 3 : ℝ) ^ 2) = -(1 / 9) by norm_num, Real.rpow_neg hPowEqPolynomial.le]

theorem powLeMul_18 (sc : UltrafilterTendstoAtTopRepData) (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) {n m : ℕ} (hnm : n ≤ m) (hm1 : 1 ≤ m)
    (hm : (m : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    (n : ℝ) * (50 * sc.e + 20 * binEntropyBound (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T) ≤ ResidueFamilyEstimates.oneInProof sc 2 * √(m : ℝ) := by
  obtain ⟨y, hy0, hPowIdentity_984, hPowEqBy_35, hymImpl, hErrBound⟩ := powIdentity_165 sc hT
  have hT0Impl : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hPowEqPolynomial : 0 < sc.T := by linarith
  have hPowLePowLeftIdentity_6 : (120 : ℝ) ≤ sc.T := by nlinarith [hPowIdentity_984, hPowEqBy_35, pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 51) hPowIdentity_984 9]
  have he1 : sc.e ≤ 1 / sc.T := sc.addLeLog
  have hf := powBoundInProof_1144 sc
  have hδ : 50 * sc.e + 20 * binEntropyBound (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T ≤ 51 / sc.T := by
    have h2 : 120 / sc.T ^ 2 ≤ 1 / sc.T := by
      rw [div_le_div_iff₀ (by positivity) hPowEqPolynomial]; nlinarith
    have : 20 * (6 / sc.T ^ 2) = 120 / sc.T ^ 2 := by ring
    have h3 : 50 * (1 / sc.T) + 1 / sc.T = 51 / sc.T := by ring
    nlinarith
  have hValueNonneg : 0 ≤ 50 * sc.e + 20 * binEntropyBound (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T := by
    have := sc.valuePos
    have : 0 ≤ binEntropyBound (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
    positivity
  have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
  have subringIdentity_57 : (m : ℝ) ≤ y := hm.trans hymImpl
  have hsq : 1 ≤ √(m : ℝ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast hm1
  have key : (m : ℝ) * (51 / sc.T) ≤ y⁻¹ := by
    rw [← hPowEqBy_35]
    have hy1 : (1 : ℝ) ≤ y := by linarith
    calc (m : ℝ) * (51 / y ^ 9) ≤ y * (y / y ^ 9) := by gcongr
      _ = 1 / y ^ 7 := by field_simp
      _ ≤ 1 / y := by
          apply one_div_le_one_div_of_le hy0
          calc y = y ^ 1 := (pow_one y).symm
            _ ≤ y ^ 7 := pow_le_pow_right₀ hy1 (by norm_num)
      _ = y⁻¹ := one_div y
  rw [hErrBound]
  calc (n : ℝ) * (50 * sc.e + 20 * binEntropyBound (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T)
      ≤ (m : ℝ) * (51 / sc.T) := by gcongr
    _ ≤ y⁻¹ := key
    _ = y⁻¹ * 1 := (mul_one _).symm
    _ ≤ y⁻¹ * √(m : ℝ) := by gcongr

theorem powIdentityLogBoundLe {Pl : Type} [Fintype Pl] [DecidableEq Pl] {β : MixedSampleSpace → Pl → Fin 3} (hβ : Loc β) (sc : UltrafilterTendstoAtTopRepData)
    (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) (hPl : (Fintype.card Pl : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) : H β ≤ sc.G := by
  obtain ⟨y, hy0, hPowIdentity_984, hPowEqBy_35, hymImpl, -⟩ := powIdentity_165 sc hT
  refine (logBound_3 hβ).trans ?_
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  have realInProof_36 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  have hy1 : (1 : ℝ) ≤ y := by linarith
  have hyT : 2 * y ≤ sc.T := by
    rw [← hPowEqBy_35]
    calc 2 * y ≤ y * y := by nlinarith
      _ = y ^ 2 := by ring
      _ ≤ y ^ 9 := pow_le_pow_right₀ hy1 (by norm_num)
  have hn0Impl : (0 : ℝ) ≤ Fintype.card Pl := by positivity
  calc (Fintype.card Pl : ℝ) * Real.log 3 ≤ y * 2 := by
        gcongr
        · exact hPl.trans hymImpl
    _ ≤ sc.T := by linarith
    _ ≤ sc.G := sc.maxBound

end ArtinLSeries.BoxShearEstimates.BoxStTheory
