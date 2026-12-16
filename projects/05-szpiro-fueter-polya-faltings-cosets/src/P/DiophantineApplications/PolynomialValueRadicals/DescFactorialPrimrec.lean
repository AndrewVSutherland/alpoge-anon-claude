module
public import P.DiophantineApplications.PolynomialValueRadicals.PowLeFactorial
public import P.DiophantineApplications.PolynomialValueRadicals.NaturalRadicalLePow
public import P.DiophantineApplications.PolynomialValueRadicals.ALePadicValNat
public import Mathlib.Computability.Primrec.Basic

@[expose] public section

namespace Corollaries

open AbcStatement

def maxInProof_58 (k : ℕ) : ℕ := max 100 (257 * k + 1)

private theorem mulLePow_94 : ∀ k : ℕ, 2 * k ≤ 2 ^ k + 2
  | 0 => by norm_num
  | 1 => by norm_num
  | k + 2 => by
    have ih := mulLePow_94 (k + 1)
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have e1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have e2 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
    rw [e1] at ih
    rw [e2]
    linarith

private theorem logLeAdd_27 (b : ℕ) : 2 * Nat.log 2 b ≤ b + 2 := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · have h1 := Nat.pow_log_le_self 2 hb
    have h2 := mulLePow_94 (Nat.log 2 b)
    linarith

theorem monotoneMax_3 : Monotone maxInProof_58 := by
  intro a b hab
  exact max_le_max le_rfl (by omega)

theorem primrecMax : Primrec maxInProof_58 := by
  unfold maxInProof_58
  exact Primrec.nat_max.comp (Primrec.const 100)
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 257) Primrec.id) (Primrec.const 1))

theorem factorialLeTrans {K : ℕ → ℕ → ℕ → ℕ} (hK : CastRingHomSeparableCondition_5 K) (n m b : ℕ)
    (hn : maxInProof_58 (K 100 (Nat.factorial 100) 1) ≤ n) (hm : 100 ≤ m) (hmn : 2 * m < n)
    (differentiableOnEqExp : (m : ℝ) ≤ 10 * Real.logb 2 n) (hp : ∀ p : ℕ, p.Prime → p ∣ n.descFactorial m → p ≤ b)
    (hdvd : b.factorial ∣ n.descFactorial m) : False := by
  set k := K 100 (Nat.factorial 100) 1
  have hLeTransIdentity_157 : 100 ≤ n := le_trans (le_max_left _ _) hn
  have hknImpl : 257 * k + 1 ≤ n := le_trans (le_max_right _ _) hn
  have hAddIdentity_362 : (257 : ℝ) * k + 1 ≤ n := by exact_mod_cast hknImpl
  have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hmn' : m ≤ n := by omega
  have hD : n.descFactorial m ≠ 0 := by
    rw [Ne, Nat.descFactorial_eq_zero_iff_lt]
    omega
  have hmarkedImpl : n.descFactorial 100 ∣ n.descFactorial m :=
    Dvd.intro_left _ (Nat.descFactorial_mul_descFactorial hm)
  have hradImpl : naturalRadical (n.descFactorial 100) ≤ naturalRadical (n.descFactorial m) := by
    unfold naturalRadical
    apply Finset.prod_le_prod_of_subset_of_one_le (Nat.primeFactors_mono hmarkedImpl hD)
    intro p hp _
    exact (Nat.prime_of_mem_primeFactors hp).one_lt.le
  have h4 := naturalRadicalLePow hp
  have hlowImpl := powLeFactorial_2 hK (j := 100) (by norm_num) n hLeTransIdentity_157
  have hA : (n : ℝ) ^ ((100 : ℝ) - 3 / 2) ≤ (k : ℝ) * (4 : ℝ) ^ b := by
    have hrad' : (naturalRadical (n.descFactorial 100) : ℝ) ≤ (naturalRadical (n.descFactorial m) : ℝ) := by
      exact_mod_cast hradImpl
    have h4Impl : (naturalRadical (n.descFactorial m) : ℝ) ≤ ((4 ^ b : ℕ) : ℝ) := by exact_mod_cast h4
    push_cast at hlowImpl h4Impl
    calc (n : ℝ) ^ ((100 : ℝ) - 3 / 2) ≤ (k : ℝ) * (naturalRadical (n.descFactorial 100) : ℝ) := hlowImpl
      _ ≤ (k : ℝ) * (4 : ℝ) ^ b := mul_le_mul_of_nonneg_left (hrad'.trans h4Impl) hk0Impl
  have hv1 : padicValNat 2 b.factorial ≤ padicValNat 2 (n.descFactorial m) := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [← padicValNat_dvd_iff_le hD]
    exact pow_padicValNat_dvd.trans hdvd
  have hv2Impl := padicValNatLeLog hmn'
  have hOneIdentity_14 := aLePadicValNat b
  have hlb := logLeAdd_27 b
  have hb : b ≤ 2 * m + 2 * Nat.log 2 n + 4 := by omega
  have hln : (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := by
    have := Real.natLog_le_logb n 2
    simpa using this
  have finiteIndexInProof_16 : (b : ℝ) ≤ Real.logb 2 n * 22 + 4 := by
    have : (b : ℝ) ≤ 2 * m + 2 * (Nat.log 2 n : ℝ) + 4 := by exact_mod_cast hb
    linarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hEqInProof_54 : (2 : ℝ) ^ (8 : ℝ) = 256 := by
    rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have lamInProof_87 : (4 : ℝ) ^ b ≤ 256 * (n : ℝ) ^ (44 : ℝ) := by
    calc (4 : ℝ) ^ b = (2 : ℝ) ^ ((2 * b : ℕ) : ℝ) := by
          rw [Real.rpow_natCast, pow_mul]
          norm_num
      _ ≤ (2 : ℝ) ^ (Real.logb 2 n * 44 + 8) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          push_cast
          linarith
      _ = 256 * (n : ℝ) ^ (44 : ℝ) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_mul (by norm_num),
            Real.rpow_logb (by norm_num) (by norm_num) hnpos, hEqInProof_54]
          ring
  have hsplit : (n : ℝ) ^ ((100 : ℝ) - 3 / 2) = (n : ℝ) ^ (44 : ℝ) * (n : ℝ) ^ ((109 : ℝ) / 2) := by
    rw [← Real.rpow_add hnpos]
    norm_num
  have hbig : (n : ℝ) ≤ (n : ℝ) ^ ((109 : ℝ) / 2) := by
    conv_lhs => rw [← Real.rpow_one (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
  have hPowEqRpowPosOfPos_8 : 0 < (n : ℝ) ^ (44 : ℝ) := Real.rpow_pos_of_pos hnpos _
  have hmid : (n : ℝ) ^ (44 : ℝ) * (n : ℝ) ^ ((109 : ℝ) / 2) ≤ (n : ℝ) ^ (44 : ℝ) * (256 * k) := by
    have h1 := hA.trans (mul_le_mul_of_nonneg_left lamInProof_87 hk0Impl)
    rw [hsplit] at h1
    linarith
  have finsuppSingle_53 := le_of_mul_le_mul_left hmid hPowEqRpowPosOfPos_8
  linarith

end Corollaries
