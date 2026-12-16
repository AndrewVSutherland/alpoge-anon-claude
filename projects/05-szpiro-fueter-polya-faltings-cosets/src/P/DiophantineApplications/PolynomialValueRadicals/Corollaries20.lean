module
public import P.DiophantineApplications.PolynomialValueRadicals.CastRingHomSeparableCondition2
public import P.DiophantineApplications.PolynomialValueRadicals.CorollariesCondition4
public import Mathlib.Algebra.CubicDiscriminant

@[expose] public section

namespace Corollaries

open Real Polynomial AbcStatement NumberField

def PrimeConditionCondition_39 (E X₀ : ℕ) : Prop :=
  ∀ x : ℝ, (X₀ : ℝ) ≤ x → ∀ m₁ m₂ m₃ : ℕ, x ≤ m₁ → m₁ < m₂ → m₂ < m₃ →
    (m₃ : ℝ) ≤ x + x ^ (1 / ((E : ℝ) + 1)) →
      ¬ (IsPowerful (m₁ : ℤ) ∧ IsPowerful (m₂ : ℤ) ∧ IsPowerful (m₃ : ℤ))

def corollariesInProof_117 (M : ℕ → ℕ → ℕ) : ℕ := 16 * M 3 3 + 15

def corollariesInProof_172 (M : ℕ → ℕ → ℕ) : ℕ := 2 ^ 16 * 3 ^ (8 * M 3 3)

private lemma primeCondition_16 {x y : ℤ} (hx : IsPowerful x) (hy : IsPowerful y) :
    IsPowerful (x * y) := by
  intro p hp hd
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd with h | h
  · exact (hx p hp h).mul_right y
  · exact (hy p hp h).mul_left x

private lemma oneLeAbcStatement (m : ℕ) : 1 ≤ naturalRadical m :=
  Finset.one_le_prod fun _ hp => (Nat.prime_of_mem_primeFactors hp).one_lt.le

private lemma naturalRadicalLeNatAbs {x : ℤ} (hx0 : x ≠ 0) (hx : IsPowerful x) :
    naturalRadical x.natAbs ^ 2 ≤ x.natAbs := by
  have hn : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hx0
  unfold naturalRadical
  rw [← Finset.prod_pow]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_le_prod fun p hp => Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hd : (p : ℤ) ∣ x := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)
  have h2 : p ^ 2 ∣ x.natAbs := Int.natCast_dvd.mp (by exact_mod_cast hx p hpr hd)
  exact (hpr.pow_dvd_iff_le_factorization hn).mp h2

private noncomputable def cubicToPoly (a b : ℤ) : ℤ[X] := (⟨1, a + b, a * b, 0⟩ : Cubic ℤ).toPoly

private lemma natDegreeIdentity_35 (a b : ℤ) : (cubicToPoly a b).natDegree = 3 :=
  Cubic.natDegree_of_a_ne_zero one_ne_zero

private lemma evalEqAdd_5 (a b m : ℤ) : (cubicToPoly a b).eval m = m * (m + a) * (m + b) := by
  simp [cubicToPoly, Cubic.toPoly]
  ring

private lemma evalIdentity_169 (f : ℤ[X]) (m : ℤ) : rangeNatDegree f m 1 = f.eval m := by
  rw [rangeNatDegree, eval_eq_sum_range]
  simp

private lemma castRingHomSeparable_5 {a b : ℤ} (ha : 0 < a) (hab : a < b) :
    ((cubicToPoly a b).map (Int.castRingHom ℚ)).Separable := by
  have h : (cubicToPoly a b).map (Int.castRingHom ℚ) =
      ∏ i : Fin 3, (X - C (![0, -(a : ℚ), -(b : ℚ)] i)) := by
    simp [cubicToPoly, Cubic.toPoly, Fin.prod_univ_three]
    ring
  have ha' : (0 : ℚ) < a := by exact_mod_cast ha
  have hab' : (a : ℚ) < b := by exact_mod_cast hab
  rw [h, separable_prod_X_sub_C_iff]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith

private lemma coeffCubic {a b : ℤ} (ha : 0 < a) (hab : a < b) (i : ℕ) :
    |(cubicToPoly a b).coeff i| ≤ 2 * b ^ 2 := by
  have hb1 : 1 ≤ b := by omega
  rcases i with _ | _ | _ | _ | i
  · rw [cubicToPoly, Cubic.coeff_eq_d]
    simp
    positivity
  · rw [cubicToPoly, Cubic.coeff_eq_c]
    dsimp only
    rw [abs_of_pos (mul_pos ha (by omega))]
    nlinarith
  · rw [cubicToPoly, Cubic.coeff_eq_b]
    dsimp only
    rw [abs_of_pos (by omega)]
    nlinarith
  · rw [cubicToPoly, Cubic.coeff_eq_a]
    simp
    nlinarith
  · rw [cubicToPoly, Cubic.coeff_eq_zero (by omega)]
    simp
    positivity

theorem castNonneg_4 {M : ℕ → ℕ → ℕ} (h : CastRingHomSeparableCondition_8 M) :
    PrimeConditionCondition_39 (corollariesInProof_117 M) (corollariesInProof_172 M) := by
  intro x hx m₁ m₂ m₃ hx1 h12 h23 h3 ⟨p1, p2, p3Impl⟩
  set A : ℕ := M 3 3 with hAEqAdd
  have hE : ((corollariesInProof_117 M : ℕ) : ℝ) + 1 = 16 * ((A : ℝ) + 1) := by
    simp only [corollariesInProof_117, hAEqAdd]
    push_cast
    ring
  set η : ℝ := 1 / ((corollariesInProof_117 M : ℝ) + 1) with hη
  have hA0Impl : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have hValueNonneg_21 : 0 < η := by rw [hη, hE]; positivity
  have hAddEqFieldSimp_6 : η * (16 * ((A : ℝ) + 1)) = 1 := by rw [hη, hE]; field_simp
  have hOneBound_22 : η ≤ 1 := by nlinarith
  have hPowEqFieldSimp : (A : ℝ) * η ≤ 1 / 16 := by nlinarith
  have hLogIdentity_3 : 0 < log 2 := log_pos (by norm_num)
  have hLogEqLogLeLog_39 : log 2 ≤ log 3 := log_le_log (by norm_num) (by norm_num)
  have hClosedBallMembership : 0 < corollariesInProof_172 M := by unfold corollariesInProof_172; positivity
  have hX1 : (1 : ℝ) ≤ corollariesInProof_172 M := by exact_mod_cast hClosedBallMembership
  have hLogEqLogLeLog : log (corollariesInProof_172 M : ℝ) = 16 * log 2 + 8 * A * log 3 := by
    simp only [corollariesInProof_172, hAEqAdd]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, log_mul (by positivity) (by positivity), log_pow,
      log_pow]
    push_cast
    ring
  have hx0 : 0 < x := by linarith
  have hCubic : 1 ≤ x := by linarith
  set t : ℝ := (m₁ : ℝ) with ht
  have ht1Impl : 1 ≤ t := by linarith
  have hm₁ : 0 < m₁ := by exact_mod_cast (show (0 : ℝ) < m₁ by linarith)
  have hValuationIdentity_11 : (m₁ : ℝ) < m₂ := by exact_mod_cast h12
  have hMulEqZeroIdentity_2 : (m₂ : ℝ) < m₃ := by exact_mod_cast h23
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = x ^ η := ⟨_, rfl⟩
  have hy1 : 1 ≤ y := hy ▸ one_le_rpow hCubic hValueNonneg_21.le
  have hyx : y ≤ x := by
    have := rpow_le_rpow_of_exponent_le hCubic hOneBound_22
    rwa [rpow_one, ← hy] at this
  obtain ⟨a, ha⟩ : ∃ a : ℤ, a = (m₂ : ℤ) - m₁ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, b = (m₃ : ℤ) - m₁ := ⟨_, rfl⟩
  have ha0 : 0 < a := by omega
  have hab : a < b := by omega
  have hby : (b : ℝ) ≤ y := by
    rw [hb]
    push_cast
    linarith
  set H : ℕ := 2 * (m₃ - m₁) ^ 2 with hPInProof_3
  have boundedDegree_138 : (H : ℤ) = 2 * b ^ 2 := by
    rw [hPInProof_3, hb]
    push_cast [Nat.cast_sub (show m₁ ≤ m₃ by omega)]
    ring
  have hH2 : 2 ≤ H := by rw [hPInProof_3]; nlinarith [show 1 ≤ m₃ - m₁ by omega]
  have polynomialEval_20 : (H : ℝ) ≤ 2 * y ^ 2 := by
    have hBoundedDegreeEqIterateSuccApply : (H : ℝ) = 2 * (b : ℝ) ^ 2 := by exact_mod_cast boundedDegree_138
    have hb0Impl : (0 : ℝ) ≤ b := by exact_mod_cast (show (0 : ℤ) ≤ b by omega)
    rw [hBoundedDegreeEqIterateSuccApply]
    nlinarith
  have hH0 : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hN : 1 * rangeNatDegree (cubicToPoly a b) m₁ 1 = ((m₁ * m₂ * m₃ : ℕ) : ℤ) := by
    rw [one_mul, evalIdentity_169, evalEqAdd_5, ha, hb]
    push_cast
    ring
  have inlInr : m₁ * m₂ * m₃ ≠ 0 := (Nat.mul_pos (Nat.mul_pos hm₁ (by omega)) (by omega)).ne'
  have key := h (cubicToPoly a b) (castRingHomSeparable_5 ha0 hab) H 3 hH2
    (fun i => boundedDegree_138 ▸ coeffCubic ha0 hab i) m₁ 1 isCoprime_one_right
    (by rw [hN]; exact_mod_cast inlInr)
  rw [hN, Int.natAbs_natCast, natDegreeIdentity_35] at key
  have hmax : max |((m₁ : ℤ) : ℝ)| |((1 : ℤ) : ℝ)| = t := by
    simp only [Int.cast_natCast, Int.cast_one, abs_one]
    rw [abs_of_pos (by linarith), max_eq_left ht1Impl]
  rw [hmax, show ((3 : ℕ) : ℝ) - 1 - 1 / ((3 : ℕ) + 1) = 7 / 4 by norm_num] at key
  set R : ℝ := (naturalRadical (m₁ * m₂ * m₃) : ℝ) with hR
  have hR1 : 1 ≤ R := by
    have := oneLeAbcStatement (m₁ * m₂ * m₃)
    rw [hR]
    exact_mod_cast this
  have hpowImpl : IsPowerful ((m₁ * m₂ * m₃ : ℕ) : ℤ) := by
    push_cast
    exact primeCondition_16 (primeCondition_16 p1 p2) p3Impl
  have hsq := naturalRadicalLeNatAbs (by exact_mod_cast inlInr) hpowImpl
  rw [Int.natAbs_natCast] at hsq
  have hSqrtEqSqrtNonneg : R ^ 2 ≤ t * m₂ * m₃ := by
    rw [hR, ht]
    exact_mod_cast hsq
  have hMulIdentity_18 : (m₃ : ℝ) ≤ 2 * t := by linarith
  have hMaxEqDivEqOneIffEq : (m₂ : ℝ) * m₃ ≤ (2 * t) * (2 * t) :=
    mul_le_mul (by linarith) hMulIdentity_18 (by positivity) (by positivity)
  have hHidealIdentity : R ^ 2 ≤ 8 * t ^ 3 := by nlinarith
  set L := log t with hL
  have hxL : log x ≤ L := log_le_log hx0 hx1
  have hL0Impl : 16 * log 2 + 8 * A * log 3 ≤ L := by
    have := log_le_log (by positivity) hx
    rw [hLogEqLogLeLog] at this
    linarith
  have h1 : 7 / 4 * L ≤ A * log H + log R := by
    have := log_le_log (by positivity) key
    rwa [log_rpow (by linarith), log_mul (by positivity) (by positivity), log_pow] at this
  have h3 : log H ≤ log 2 + 2 * (η * log x) := by
    have := log_le_log hH0 polynomialEval_20
    rwa [log_mul (by norm_num) (by positivity), log_pow, hy, log_rpow hx0] at this
  have h2 : A * log H ≤ A * (log 2 + 2 * (η * log x)) := mul_le_mul_of_nonneg_left h3 hA0Impl
  have h5 : A * (η * log x) ≤ A * (η * L) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxL hValueNonneg_21.le) hA0Impl
  have h6Impl : 2 * log R ≤ log 8 + 3 * L := by
    have := log_le_log (by positivity) hHidealIdentity
    rwa [log_pow, log_mul (by norm_num) (by positivity), log_pow] at this
  have h8Impl : log 8 = 3 * log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]
    norm_num
  have h7 : A * (η * L) ≤ L / 16 := by
    have := mul_le_mul_of_nonneg_right hPowEqFieldSimp (show 0 ≤ L from log_nonneg ht1Impl)
    linarith only [this]
  have h9Impl : A * log 2 ≤ A * log 3 := mul_le_mul_of_nonneg_left hLogEqLogLeLog_39 hA0Impl
  linarith only [h1, h2, h5, h6Impl, h7, h8Impl, h9Impl, hL0Impl, hLogIdentity_3]

theorem hMMUnfoldLe {M M' : ℕ → ℕ → ℕ} (hMM' : ∀ q n, M q n ≤ M' q n) :
    corollariesInProof_117 M ≤ corollariesInProof_117 M' ∧
      corollariesInProof_172 M ≤ corollariesInProof_172 M' := by
  have h := hMM' 3 3
  refine ⟨by unfold corollariesInProof_117; omega, ?_⟩
  unfold corollariesInProof_172
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem corollariesInProof_528 {E X₀ : ℕ}
    (h : PrimeConditionCondition_39 E X₀) : PrimeConditionCondition_27 :=
  ⟨1 / ((E : ℝ) + 1), by positivity, X₀, h⟩

end Corollaries
