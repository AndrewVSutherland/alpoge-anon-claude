import P.ShafarevichVarieties.EffectiveSzpiroAndCount.HeightTransfer

set_option autoImplicit false

namespace SmoothHypersurfaces.EffectiveFormImpl
namespace D0Impl

theorem bLePow_2 {r : ℕ} (hr : 1 ≤ r) (k : ℕ) : k ≤ (2 * r) ^ k :=
  (Nat.lt_two_pow_self (n := k)).le.trans (Nat.pow_le_pow_left (by omega) k)

theorem oneLePow_17 {r : ℕ} (hr : 1 ≤ r) (k : ℕ) : 1 ≤ (2 * r) ^ k := Nat.one_le_pow _ _ (by omega)

theorem mono {H : ℝ} (hH : 1 ≤ H) {a b : ℕ} (h : a ≤ b) : (2 * H) ^ a ≤ (2 * H) ^ b :=
  pow_le_pow_right₀ (by linarith) h

theorem logHeightLeLog {H : ℝ} (hH : 1 ≤ H) (a : ℕ) : (2 : ℝ) ^ a ≤ (2 * H) ^ a :=
  pow_le_pow_left₀ (by norm_num) (by linarith) a

theorem comp {c c' r r' k : ℕ} {H : ℝ} (hr : 1 ≤ r) (hH : 1 ≤ H) (h : r' ≤ k * r) :
    valuationLePow c r' (valuationLePow c' r H) ≤ valuationLePow (c * (k + 1) + c' + 1) r H := by
  unfold valuationLePow
  have h1 : 2 * (2 * H) ^ (2 * r) ^ c' ≤ (2 * H) ^ (2 * r) ^ (c' + 1) := by
    have a1 : (2 * r) ^ c' + 1 ≤ (2 * r) ^ (c' + 1) := by
      have := oneLePow_17 hr c'
      rw [pow_succ]
      nlinarith
    refine le_trans ?_ (mono hH a1)
    rw [pow_succ]
    have : (0 : ℝ) < (2 * H) ^ (2 * r) ^ c' := by positivity
    nlinarith
  have h2 : (2 * r') ^ c ≤ (2 * r) ^ (c * (k + 1)) := by
    rw [mul_comm c, pow_mul]
    refine Nat.pow_le_pow_left ?_ c
    have := bLePow_2 hr k
    rw [pow_succ]
    calc 2 * r' ≤ 2 * (k * r) := Nat.mul_le_mul_left 2 h
      _ = k * (2 * r) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ this
  calc (2 * (2 * H) ^ (2 * r) ^ c') ^ (2 * r') ^ c ≤ ((2 * H) ^ (2 * r) ^ (c' + 1)) ^ (2 * r') ^ c :=
        pow_le_pow_left₀ (by positivity) h1 _
    _ = (2 * H) ^ ((2 * r) ^ (c' + 1) * (2 * r') ^ c) := (pow_mul _ _ _).symm
    _ ≤ _ := by
        refine mono hH ?_
        calc (2 * r) ^ (c' + 1) * (2 * r') ^ c ≤ (2 * r) ^ (c' + 1) * (2 * r) ^ (c * (k + 1)) :=
              Nat.mul_le_mul_left _ h2
          _ = _ := by rw [← pow_add]; congr 1; ring

theorem cardEqAlgebraMap {r r' k : ℕ} {H : ℝ} (hr : 1 ≤ r) (hH : 1 ≤ H) (h : r' ≤ k * r) :
    (r'.factorial : ℝ) ≤ valuationLePow (2 * k + 2) r H := by
  unfold valuationLePow
  have h1 : r' ≤ (2 * r) ^ (k + 1) := by
    have := bLePow_2 hr k
    rw [pow_succ]
    calc r' ≤ k * r := h
      _ ≤ k * (2 * r) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := Nat.mul_le_mul_right _ this
  have h2 : r' * r' ≤ (2 * r) ^ (2 * k + 2) := by
    calc r' * r' ≤ (2 * r) ^ (k + 1) * (2 * r) ^ (k + 1) := Nat.mul_le_mul h1 h1
      _ = _ := by rw [← pow_add]; congr 1; ring
  have h3 : r'.factorial ≤ 2 ^ (r' * r') := by
    rw [pow_mul]
    exact (Nat.factorial_le_pow r').trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := r')).le _)
  have h4 : (r'.factorial : ℝ) ≤ (2 : ℝ) ^ (r' * r') := by exact_mod_cast h3
  exact h4.trans ((logHeightLeLog hH _).trans (mono hH h2))

theorem ex {c r : ℕ} {H : ℝ} (hr : 1 ≤ r) (hH : 1 ≤ H) :
    Real.exp ((2 * r) ^ c * (1 + Real.log H)) ≤ valuationLePow (c + 1) r H := by
  unfold valuationLePow
  have e1 : ((2 : ℝ) * r) ^ c = (((2 * r) ^ c : ℕ) : ℝ) := by push_cast; rfl
  rw [e1, Real.exp_nat_mul, Real.exp_add, Real.exp_log (by linarith), pow_succ', pow_mul]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  have h3 : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9
    linarith
  refine le_trans ?_ (mono hH (a := 2) (by omega))
  nlinarith

theorem logLeNatAbs {c r : ℕ} {H : ℝ} (hH : 1 ≤ H) :
    r * Real.log (valuationLePow c r H) ≤ (2 * r) ^ (c + 1) * (1 + Real.log H) := by
  unfold valuationLePow
  rw [Real.log_pow, Real.log_mul (by norm_num) (by linarith), pow_succ]
  push_cast
  have h1 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h2 : 0 ≤ Real.log H := Real.log_nonneg hH
  have h3 : (0 : ℝ) ≤ (2 * (r : ℝ)) ^ c * r := by positivity
  calc (r : ℝ) * ((2 * (r : ℝ)) ^ c * (Real.log 2 + Real.log H))
      = ((2 * (r : ℝ)) ^ c * r) * (Real.log 2 + Real.log H) := by ring
    _ ≤ ((2 * (r : ℝ)) ^ c * r) * (2 * (1 + Real.log H)) := mul_le_mul_of_nonneg_left (by linarith) h3
    _ = _ := by ring

end D0Impl

open D0Impl in
theorem unfoldLeTrans_3 : SmoothHypersurfacesEffectiveForm := by
  intro c c' r r' k H H' hr hH
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun h => ⟨comp hr hH h, cardEqAlgebraMap hr hH h⟩, ex hr hH, logLeNatAbs hH⟩
  · unfold valuationLePow
    refine le_trans ?_ (mono hH (oneLePow_17 hr c))
    rw [pow_one]
    linarith
  · unfold valuationLePow
    have h1 : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
    exact h1.trans ((logHeightLeLog hH k).trans (mono hH (bLePow_2 hr k)))
  · intro hc hr' hHImpl
    unfold valuationLePow
    have h1 : (2 * r) ^ c ≤ (2 * r') ^ c' :=
      (Nat.pow_le_pow_right (by omega) hc).trans (Nat.pow_le_pow_left (by omega) _)
    exact (mono hH h1).trans (pow_le_pow_left₀ (by linarith) (by linarith) _)
  · unfold valuationLePow
    rw [← pow_add]
    refine mono hH ?_
    have h1 : (2 * r) ^ c ≤ (2 * r) ^ (c + c') := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : (2 * r) ^ c' ≤ (2 * r) ^ (c + c') := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : (2 * r) ^ (c + c') * 2 ≤ (2 * r) ^ (c + c') * (2 * r) := Nat.mul_le_mul_left _ (by omega)
    rw [pow_succ]
    omega
  · unfold valuationLePow
    rw [← pow_mul]
    refine mono hH ?_
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (bLePow_2 hr k)
  · unfold valuationLePow
    rw [← pow_mul]
    refine mono hH ?_
    rw [pow_succ]
    exact Nat.mul_le_mul_left _ (by omega)

end SmoothHypersurfaces.EffectiveFormImpl
