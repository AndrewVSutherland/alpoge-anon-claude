module
public import P.GaloisPrimeEstimates.PiecewiseProfileBounds.FractMax

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.DepTauCardDepData

open ZeroFreeHalfPlane.MaxLeMaxAntitoneTheory

def pushNeg_3 (γ e : ℝ) : ℕ := maxEqLeft γ e + 2

def pushNeg (γ e : ℝ) (i : ℕ) : ℝ := (pushNeg_3 γ e : ℝ) ^ 2 - ((i : ℝ) + 1 / 2) ^ 2

def pushNeg_2 (γ e : ℝ) : ℝ := 1 - 1 / (2 * (pushNeg_3 γ e : ℝ) ^ 2)

namespace CharZeroIntermediateFieldCondition_11

theorem maxLeSub {a b : ℝ} (h : b ≤ a) : max a 0 - max b 0 ≤ a - b := by
  have h1 : max a 0 ≤ max b 0 + (a - b) :=
    max_le (by linarith [le_max_left b 0]) (by linarith [le_max_right b 0])
  linarith

theorem pairIdentityEqAevalIdentity_2 (γ e : ℝ) (N : ℕ) : pairIdentity_3 γ e (N + 1) = aevalIdentity_4 γ e (pairIdentity_3 γ e N) :=
  Function.iterate_succ_apply' (aevalIdentity_4 γ e) N 0

theorem aevalIdentityLeAdd_3 {γ e : ℝ} {om vMembership_5 : ℕ → ℝ} (h : om ≤ vMembership_5) (i : ℕ) :
    aevalIdentity_4 γ e vMembership_5 i - aevalIdentity_4 γ e om i ≤
      ((vMembership_5 (i - 1) - om (i - 1)) + 2 * (vMembership_5 i - om i) + (vMembership_5 (i + 1) - om (i + 1))) / 4 := by
  have hp : prevImpl_2 γ vMembership_5 i - prevImpl_2 γ om i = vMembership_5 (i - 1) - om (i - 1) := by
    unfold prevImpl_2
    split_ifs with hi
    · subst hi
      simp
    · rfl
  have hX : toNNRealInProof_2 γ e vMembership_5 i - toNNRealInProof_2 γ e om i ≤ ((vMembership_5 (i - 1) - om (i - 1)) + (vMembership_5 i - om i)) / 2 := by
    unfold toNNRealInProof_2
    have h1 := h i
    have h2 := h (i - 1)
    have := maxLeSub (a := (prevImpl_2 γ vMembership_5 i + vMembership_5 i) / 2 - e) (b := (prevImpl_2 γ om i + om i) / 2 - e)
      (by linarith)
    linarith
  have hY : toNNRealInProof_3 e vMembership_5 i - toNNRealInProof_3 e om i ≤ ((vMembership_5 i - om i) + (vMembership_5 (i + 1) - om (i + 1))) / 2 := by
    unfold toNNRealInProof_3
    have h1 := h i
    have h2 := h (i + 1)
    have := maxLeSub (a := (vMembership_5 i + vMembership_5 (i + 1)) / 2 - e) (b := (om i + om (i + 1)) / 2 - e)
      (by linarith)
    linarith
  unfold aevalIdentity_4
  linarith

theorem addIdentity_876 (γ e : ℝ) : (pushNeg_3 γ e : ℝ) = maxEqLeft γ e + 2 := by
  simp only [pushNeg_3, Nat.cast_add, Nat.cast_ofNat]

theorem powBoundInProof_1908 (γ e : ℝ) (i : ℕ) : pushNeg γ e i ≤ (pushNeg_3 γ e : ℝ) ^ 2 := by
  simp only [pushNeg]
  nlinarith [sq_nonneg ((i : ℝ) + 1 / 2)]

theorem valueNonneg_298 {γ e : ℝ} {i : ℕ} (hi : i ≤ maxEqLeft γ e + 1) : 0 ≤ pushNeg γ e i := by
  simp only [pushNeg, addIdentity_876]
  have hi' : (i : ℝ) ≤ maxEqLeft γ e + 1 := by exact_mod_cast hi
  have h1 : (i : ℝ) + 1 / 2 ≤ maxEqLeft γ e + 2 := by linarith
  have h2 : (0 : ℝ) ≤ (i : ℝ) + 1 / 2 := by positivity
  nlinarith [mul_le_mul h1 h1 h2 (by positivity : (0 : ℝ) ≤ maxEqLeft γ e + 2)]

theorem oneBound_398 {γ e : ℝ} {i : ℕ} (hi : i ≤ maxEqLeft γ e) : 1 ≤ pushNeg γ e i := by
  simp only [pushNeg, addIdentity_876]
  have hi' : (i : ℝ) ≤ maxEqLeft γ e := by exact_mod_cast hi
  have h1 : (i : ℝ) + 1 / 2 ≤ maxEqLeft γ e + 1 / 2 := by linarith
  have h2 : (0 : ℝ) ≤ (i : ℝ) + 1 / 2 := by positivity
  have h0 : (0 : ℝ) ≤ maxEqLeft γ e := by positivity
  nlinarith [mul_le_mul h1 h1 h2 (by positivity : (0 : ℝ) ≤ maxEqLeft γ e + 1 / 2)]

theorem addEqSub_10 (γ e : ℝ) (i : ℕ) :
    (pushNeg γ e (i - 1) + 2 * pushNeg γ e i + pushNeg γ e (i + 1)) / 4 =
      pushNeg γ e i - 1 / 2 := by
  rcases i with _ | i
  · simp only [pushNeg, zero_tsub, zero_add, Nat.cast_zero, Nat.cast_one]
    ring
  · simp only [pushNeg, Nat.add_sub_cancel]
    push_cast
    ring

theorem valueNonneg_326 (γ e : ℝ) : 0 ≤ pushNeg_2 γ e := by
  simp only [pushNeg_2, addIdentity_876]
  have h0 : (0 : ℝ) ≤ maxEqLeft γ e := by positivity
  have : 1 / (2 * ((maxEqLeft γ e : ℝ) + 2) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  linarith

theorem subLeMul_13 (γ e : ℝ) (i : ℕ) :
    pushNeg γ e i - 1 / 2 ≤ pushNeg_2 γ e * pushNeg γ e i := by
  have hM : 0 < (pushNeg_3 γ e : ℝ) ^ 2 := by
    rw [addIdentity_876]
    positivity
  have hle := powBoundInProof_1908 γ e i
  have hdivImpl : pushNeg γ e i / (2 * (pushNeg_3 γ e : ℝ) ^ 2) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have heq : pushNeg_2 γ e * pushNeg γ e i =
      pushNeg γ e i - pushNeg γ e i / (2 * (pushNeg_3 γ e : ℝ) ^ 2) := by
    simp only [pushNeg_2]
    ring
  linarith

theorem iLeFractMax {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) (n : ℕ) :
    ∀ i : ℕ, i ≤ maxEqLeft γ e + 1 →
      fractMax γ e i - pairIdentity_3 γ e n i ≤ γ ^ 2 / (8 * e) * pushNeg_2 γ e ^ n * pushNeg γ e i := by
  have hK : 0 ≤ γ ^ 2 / (8 * e) := div_nonneg (sq_nonneg γ) (by positivity)
  have hρ := valueNonneg_326 γ e
  induction n with
  | zero =>
    intro i hi
    by_cases hib : maxEqLeft γ e ≤ i
    · rw [fractMaxEqZero hib, pairIdentityEqZero_6 hγ he 0 hib, sub_self]
      exact mul_nonneg (mul_nonneg hK (pow_nonneg hρ 0)) (valueNonneg_298 hi)
    · push_neg at hib
      have hrunImpl : pairIdentity_3 γ e 0 i = 0 := rfl
      rw [hrunImpl, sub_zero, pow_zero, mul_one]
      have hsq := fractMaxLeMax hγ he i
      have hm : max (γ - 4 * e * i) 0 ≤ γ := max_le (by nlinarith [Nat.cast_nonneg (α := ℝ) i]) hγ
      have hm2Impl : (max (γ - 4 * e * i) 0) ^ 2 ≤ γ ^ 2 := pow_le_pow_left₀ (le_max_right _ _) hm 2
      have hfix : fractMax γ e i ≤ γ ^ 2 / (8 * e) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      exact le_trans hfix (le_mul_of_one_le_right hK (oneBound_398 hib.le))
  | succ n ih =>
    intro i hi
    by_cases hib : maxEqLeft γ e ≤ i
    · rw [fractMaxEqZero hib, pairIdentityEqZero_6 hγ he (n + 1) hib, sub_self]
      exact mul_nonneg (mul_nonneg hK (pow_nonneg hρ _)) (valueNonneg_298 hi)
    · push_neg at hib
      have ht := aevalIdentityLeAdd_3 (γ := γ) (e := e) (pairIdentityLeFractMax hγ he n) i
      rw [aevalIdentityEqFractMax hγ he] at ht
      rw [pairIdentityEqAevalIdentity_2]
      have h1 := ih (i - 1) (by omega)
      have h2 := ih i (by omega)
      have h3 := ih (i + 1) (by omega)
      have hm := addEqSub_10 γ e i
      have hr := subLeMul_13 γ e i
      have hPowEqMulNonneg_5 : 0 ≤ γ ^ 2 / (8 * e) * pushNeg_2 γ e ^ n := mul_nonneg hK (pow_nonneg hρ n)
      calc fractMax γ e i - aevalIdentity_4 γ e (pairIdentity_3 γ e n) i
          ≤ ((fractMax γ e (i - 1) - pairIdentity_3 γ e n (i - 1)) + 2 * (fractMax γ e i - pairIdentity_3 γ e n i) +
              (fractMax γ e (i + 1) - pairIdentity_3 γ e n (i + 1))) / 4 := ht
        _ ≤ (γ ^ 2 / (8 * e) * pushNeg_2 γ e ^ n * pushNeg γ e (i - 1) +
              2 * (γ ^ 2 / (8 * e) * pushNeg_2 γ e ^ n * pushNeg γ e i) +
              γ ^ 2 / (8 * e) * pushNeg_2 γ e ^ n * pushNeg γ e (i + 1)) / 4 := by linarith
        _ = γ ^ 2 / (8 * e) * pushNeg_2 γ e ^ n *
              ((pushNeg γ e (i - 1) + 2 * pushNeg γ e i + pushNeg γ e (i + 1)) / 4) := by ring
        _ = γ ^ 2 / (8 * e) * pushNeg_2 γ e ^ n * (pushNeg γ e i - 1 / 2) := by rw [hm]
        _ ≤ γ ^ 2 / (8 * e) * pushNeg_2 γ e ^ n * (pushNeg_2 γ e * pushNeg γ e i) :=
            mul_le_mul_of_nonneg_left hr hPowEqMulNonneg_5
        _ = γ ^ 2 / (8 * e) * pushNeg_2 γ e ^ (n + 1) * pushNeg γ e i := by ring

end CharZeroIntermediateFieldCondition_11

open CharZeroIntermediateFieldCondition_11

theorem fractMaxLePow {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) (n : ℕ) {i : ℕ}
    (hi : i ≤ maxEqLeft γ e) :
    fractMax γ e i - pairIdentity_3 γ e n i ≤ γ ^ 2 / (8 * e) * pushNeg_2 γ e ^ n * pushNeg γ e i :=
  iLeFractMax hγ he n i (by omega)

def inlStrictBound (B : ℕ) : ℕ := ⌈2 * ((B : ℝ) + 4) ^ 2 * Real.log (24 * ((B : ℝ) + 4) ^ 4)⌉₊

namespace CharZeroIntermediateFieldCondition_11

theorem powBoundInProof_1346 {B : ℕ} (hB : 2 ≤ B) {e γ : ℝ} (he : e = 1 / (2 * B + 2)) (hValueNonneg_24 : 0 ≤ γ)
    (pushNeg_4 : γ / (4 * e) ≤ ((B : ℝ) + 5) / 2) {n : ℕ} (hn : inlStrictBound B ≤ n) :
    pushNeg_2 γ e ^ n ≤ (24 * ((B : ℝ) + 4) ^ 4)⁻¹ := by
  have he0 : 0 < e := by rw [he]; positivity
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  set P : ℝ := (B : ℝ) + 4 with hP
  set N : ℝ := (pushNeg_3 γ e : ℝ) with hXIdentity_2
  have hMulIdentityEqSqrt : N = maxEqLeft γ e + 2 := addIdentity_876 γ e
  have hb : (maxEqLeft γ e : ℝ) ≤ γ / (4 * e) + 1 / 2 := by
    unfold maxEqLeft
    exact Nat.floor_le (by have := div_nonneg hValueNonneg_24 (by positivity : (0 : ℝ) ≤ 4 * e); linarith)
  have inlInr : 0 < N := by rw [hMulIdentityEqSqrt]; positivity
  have wittVector_115 : N ≤ P := by rw [hMulIdentityEqSqrt, hP]; linarith
  have hPowEqPowLePowLeft_42 : N ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ (by linarith) wittVector_115 2
  set x : ℝ := 1 / (2 * N ^ 2) with hx
  have coreInProof_93 : 0 < 2 * N ^ 2 := mul_pos two_pos (pow_pos inlInr 2)
  have hx0 : 0 < x := by rw [hx]; exact div_pos one_pos coreInProof_93
  have hρ : pushNeg_2 γ e = 1 - x := by simp only [pushNeg_2, hx, hXIdentity_2]
  have kInProof : 0 ≤ 1 - x := hρ ▸ valueNonneg_326 γ e
  have hExpEqMinLeRight : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hpowImpl : (1 - x) ^ n ≤ Real.exp (-x) ^ n := pow_le_pow_left₀ kInProof hExpEqMinLeRight n
  rw [← Real.exp_nat_mul] at hpowImpl
  have modularGroup : (1 : ℝ) ≤ 24 * P ^ 4 := by
    have : (1 : ℝ) ≤ P ^ 4 := one_le_pow₀ (by linarith)
    linarith
  have hL0Impl : 0 ≤ Real.log (24 * P ^ 4) := Real.log_nonneg modularGroup
  have hr : 2 * P ^ 2 * Real.log (24 * P ^ 4) ≤ (n : ℝ) := by
    have h1 := Nat.le_ceil (2 * P ^ 2 * Real.log (24 * P ^ 4))
    have h2 : (inlStrictBound B : ℝ) ≤ n := by exact_mod_cast hn
    unfold inlStrictBound at h2
    rw [← hP] at h2
    linarith
  have hL : Real.log (24 * P ^ 4) ≤ n * x := by
    rw [hx, mul_one_div, le_div_iff₀ coreInProof_93]
    nlinarith [mul_le_mul_of_nonneg_left hPowEqPowLePowLeft_42 hL0Impl]
  have hexpImpl : Real.exp (n * -x) ≤ Real.exp (-Real.log (24 * P ^ 4)) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_neg, Real.exp_log (by positivity)] at hexpImpl
  rw [hρ]
  exact le_trans hpowImpl hexpImpl

theorem clogLeExp {B : ℕ} (hB : 2 ≤ B) {e γ : ℝ} (he : e = 1 / (2 * B + 2)) (hValueNonneg_24 : 0 ≤ γ)
    (hγ : γ ≤ 7 / 3) (pushNeg_4 : γ / (4 * e) ≤ ((B : ℝ) + 5) / 2) {n : ℕ} (hn : inlStrictBound B ≤ n) {i : ℕ}
    (hi : i ≤ maxEqLeft γ e) :
    γ ^ 2 * pushNeg_2 γ e ^ n * pushNeg γ e i ≤ e ^ 2 := by
  have he0 : 0 < e := by rw [he]; positivity
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  set P : ℝ := (B : ℝ) + 4 with hP
  have hPosOfMulPosRightIdentity : 0 < P := by rw [hP]; positivity
  have hR := powBoundInProof_1346 hB he hValueNonneg_24 pushNeg_4 hn
  rw [← hP] at hR
  have hConstantCoeffEqZero : 0 ≤ pushNeg γ e i := valueNonneg_298 (by omega)
  have hb : (maxEqLeft γ e : ℝ) ≤ γ / (4 * e) + 1 / 2 := by
    unfold maxEqLeft
    exact Nat.floor_le (by have := div_nonneg hValueNonneg_24 (by positivity : (0 : ℝ) ≤ 4 * e); linarith)
  have wittVector_115 : (pushNeg_3 γ e : ℝ) ≤ P := by rw [addIdentity_876, hP]; linarith
  have hIdealEqMvPolynomial : pushNeg γ e i ≤ P ^ 2 :=
    le_trans (powBoundInProof_1908 γ e i) (pow_le_pow_left₀ (by positivity) wittVector_115 2)
  have s1 : γ ^ 2 * pushNeg_2 γ e ^ n * pushNeg γ e i ≤ γ ^ 2 * (24 * P ^ 4)⁻¹ * P ^ 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hR (sq_nonneg γ)) hIdealEqMvPolynomial hConstantCoeffEqZero (by positivity)
  have s2 : γ ^ 2 * (24 * P ^ 4)⁻¹ * P ^ 2 = γ ^ 2 / (24 * P ^ 2) := by
    field_simp
  have he2Impl : e ^ 2 = 1 / (2 * (B : ℝ) + 2) ^ 2 := by rw [he, div_pow, one_pow]
  have s3Impl : γ ^ 2 / (24 * P ^ 2) ≤ e ^ 2 := by
    rw [he2Impl, div_le_div_iff₀ (by positivity) (by positivity)]
    have vecMulVecInProof : γ ^ 2 ≤ 49 / 9 := by nlinarith
    have hQ2Impl : (2 * (B : ℝ) + 2) ^ 2 ≤ 4 * P ^ 2 := by rw [hP]; nlinarith
    have := mul_le_mul_of_nonneg_right vecMulVecInProof (sq_nonneg (2 * (B : ℝ) + 2))
    nlinarith [sq_nonneg P]
  linarith

end CharZeroIntermediateFieldCondition_11

theorem maxLePairIdentity {B : ℕ} (hB : 2 ≤ B) {e γ : ℝ} (he : e = 1 / (2 * B + 2)) (hValueNonneg_24 : 0 ≤ γ)
    (hγ : γ ≤ 7 / 3) (pushNeg_4 : γ / (4 * e) ≤ ((B : ℝ) + 5) / 2) {n : ℕ} (hn : inlStrictBound B ≤ n) (i : ℕ) :
    (max (γ - 4 * e * (i + 1 / 2) - e) 0) ^ 2 ≤ 8 * e * pairIdentity_3 γ e n i ∧
      8 * e * pairIdentity_3 γ e n i ≤ (max (γ - 4 * e * i) 0) ^ 2 := by
  have he0 : 0 < e := by rw [he]; positivity
  have hPairIdentityIdentity_8 : 0 ≤ pairIdentity_3 γ e n i := pairIdentityNonneg_2 γ e n i
  refine ⟨?_, le_trans (mul_le_mul_of_nonneg_left (pairIdentityLeFractMax hValueNonneg_24 he0 n i) (by positivity))
    (fractMaxLeMax hValueNonneg_24 he0 i)⟩
  have hsq := maxLeFractMax hValueNonneg_24 he0 i
  by_cases hae : γ - 4 * e * (i + 1 / 2) - e ≤ 0
  · rw [max_eq_right hae]
    nlinarith
  · push_neg at hae
    have ha : 0 ≤ γ - 4 * e * (i + 1 / 2) := by linarith
    rw [max_eq_left hae.le]
    rw [max_eq_left ha] at hsq
    by_cases hib : i ≤ maxEqLeft γ e
    · have hr := fractMaxLePow hValueNonneg_24 he0 n hib
      have hPowLeJ_5 := clogLeExp hB he hValueNonneg_24 hγ pushNeg_4 hn hib
      have hPowEqFieldSimp_7 : 8 * e * (γ ^ 2 / (8 * e)) = γ ^ 2 := by field_simp
      have h8Impl : 8 * e * (fractMax γ e i - pairIdentity_3 γ e n i) ≤
          γ ^ 2 * pushNeg_2 γ e ^ n * pushNeg γ e i := by
        calc 8 * e * (fractMax γ e i - pairIdentity_3 γ e n i)
            ≤ 8 * e * (γ ^ 2 / (8 * e) * pushNeg_2 γ e ^ n * pushNeg γ e i) :=
              mul_le_mul_of_nonneg_left hr (by positivity)
          _ = 8 * e * (γ ^ 2 / (8 * e)) * (pushNeg_2 γ e ^ n * pushNeg γ e i) := by ring
          _ = γ ^ 2 * pushNeg_2 γ e ^ n * pushNeg γ e i := by rw [hPowEqFieldSimp_7]; ring
      nlinarith [mul_nonneg he0.le hae.le]
    · push_neg at hib
      rw [fractMaxEqZero hib.le, mul_zero] at hsq
      nlinarith

end ZeroFreeHalfPlane.DepTauCardDepData
