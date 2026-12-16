module
public import P.ExplicitAbcCorollaries.PrimrecConstants.ComputableCondition3

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

open AbcStatement Corollaries Arithmetic.IntegerAbcCorollaries

namespace NcardConditionFibCondition

private lemma sIdentity_3 {p n n' : ℕ} (hn : 1 ≤ n) (h : PrimeFibCondition p n)
    (h' : PrimeFibCondition p n') (hle : n ≤ n') : n = n' := by
  by_contra hNeInProof
  exact h'.2.2.2 n hn (lt_of_le_of_ne hle hNeInProof) h.2.1

private lemma nIdentity_45 {p n n' : ℕ} (hn : 1 ≤ n) (hn' : 1 ≤ n')
    (h : PrimeFibCondition p n) (h' : PrimeFibCondition p n') : n = n' := by
  rcases le_total n n' with hle | hle
  · exact sIdentity_3 hn h h' hle
  · exact (sIdentity_3 hn' h' h hle).symm

private lemma oneLtSqrt : 1 < (1 + Real.sqrt 5) / 2 ∧ (1 + Real.sqrt 5) / 2 ≤ 2 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have h0 := Real.sqrt_nonneg 5
  constructor <;> nlinarith

private lemma logPos_43 :
    0 < Real.log ((1 + Real.sqrt 5) / 2) ∧ Real.log ((1 + Real.sqrt 5) / 2) ≤ 1 := by
  obtain ⟨h1, h2⟩ := oneLtSqrt
  refine ⟨Real.log_pos h1, ?_⟩
  have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (1 + Real.sqrt 5) / 2)
  linarith

private lemma ncardLePrime {X N : ℕ}
    (hW : ∀ p n : ℕ, p ≠ 2 → p ≠ 5 → PrimeFibCondition p n →
      ¬ p ^ 2 ∣ Nat.fib (wallSunSunIndex p))
    (hG : SqrtFibCondition) (hN : ((1 + Real.sqrt 5) / 2) ^ N ≤ (X : ℝ)) :
    {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ ∃ p : ℕ, p ≠ 2 ∧ p ≠ 5 ∧ PrimeFibCondition p n}.ncard ≤
      {p : ℕ | p ≤ X ∧ p.Prime ∧ p ≠ 5 ∧ ¬ p ^ 2 ∣ Nat.fib (wallSunSunIndex p)}.ncard := by
  classical
  let f : ℕ → ℕ := fun n =>
    if h : ∃ p : ℕ, p ≠ 2 ∧ p ≠ 5 ∧ PrimeFibCondition p n then h.choose else 0
  refine Set.ncard_le_ncard_of_injOn f ?_ ?_ ((Set.finite_Iic X).subset fun p hp => hp.1)
  · rintro n ⟨hn1, hnN, hex⟩
    have hf : f n = hex.choose := dite_eq_left hex
    obtain ⟨hp2, hPBound, hpe⟩ := hex.choose_spec
    rw [hf]
    refine ⟨?_, hpe.1, hPBound, hW _ _ hp2 hPBound hpe⟩
    have hle : hex.choose ≤ Nat.fib n := Nat.le_of_dvd (Nat.fib_pos.mpr hn1) hpe.2.1
    have hSLeUniv : (Nat.fib n : ℝ) ≤ ((1 + Real.sqrt 5) / 2) ^ n := (hG n hn1).2
    have hpowImpl : ((1 + Real.sqrt 5) / 2) ^ n ≤ ((1 + Real.sqrt 5) / 2) ^ N :=
      pow_le_pow_right₀ oneLtSqrt.1.le hnN
    have hcast : (hex.choose : ℝ) ≤ Nat.fib n := by exact_mod_cast hle
    exact_mod_cast (show (hex.choose : ℝ) ≤ X by linarith)
  · rintro n ⟨hn1, -, hex⟩ n' ⟨hLeTransIdentity_3, -, hex'⟩ heq
    have hf : f n = hex.choose := dite_eq_left hex
    have hf' : f n' = hex'.choose := dite_eq_left hex'
    have hpe := hex.choose_spec.2.2
    have hPolynomialIdentity_27 := hex'.choose_spec.2.2
    rw [hf, hf'] at heq
    rw [heq] at hpe
    exact nIdentity_45 hn1 hLeTransIdentity_3 hpe hPolynomialIdentity_27

end NcardConditionFibCondition

open NcardConditionFibCondition in
theorem hcountLogPos : NcardConditionFibCondition := by
  intro N₀ hcountImpl hW hG X hX
  obtain ⟨hφ1, hφ2⟩ := oneLtSqrt
  obtain ⟨differentiableOnEqExp, logInProof_152⟩ := logPos_43
  have hAlgebraMapIdentity_10 : (2 : ℝ) ^ (N₀ + 2) ≤ X := by exact_mod_cast hX
  have hXPos : (0 : ℝ) < X := lt_of_lt_of_le (by positivity) hAlgebraMapIdentity_10
  have hX1 : (1 : ℝ) ≤ X := le_trans (one_le_pow₀ (by norm_num)) hAlgebraMapIdentity_10
  have hLogEqLogLeLog : 0 ≤ Real.log X := Real.log_nonneg hX1
  set L := Real.log X / Real.log ((1 + Real.sqrt 5) / 2) with hL
  have hLogEqLogLeLog_7 : ((N₀ + 2 : ℕ) : ℝ) ≤ L := by
    rw [hL, le_div_iff₀ differentiableOnEqExp, ← Real.log_pow]
    apply Real.log_le_log (by positivity)
    calc ((1 + Real.sqrt 5) / 2) ^ (N₀ + 2) ≤ 2 ^ (N₀ + 2) :=
          pow_le_pow_left₀ (by linarith) hφ2 _
      _ ≤ X := hAlgebraMapIdentity_10
  push_cast at hLogEqLogLeLog_7
  have hLogIdentity_11 : Real.log X ≤ L := by
    rw [hL, le_div_iff₀ differentiableOnEqExp]
    nlinarith
  have hNlt : (⌊L⌋₊ : ℝ) ≤ L := Nat.floor_le (by linarith)
  have hlocNoeth : L < ⌊L⌋₊ + 1 := Nat.lt_floor_add_one L
  have hN₀ : N₀ ≤ ⌊L⌋₊ := by
    have : (N₀ : ℝ) < ⌊L⌋₊ := by linarith
    exact_mod_cast this.le
  have hSubfieldInl : ((1 + Real.sqrt 5) / 2) ^ ⌊L⌋₊ ≤ (X : ℝ) := by
    have h1 : (⌊L⌋₊ : ℝ) * Real.log ((1 + Real.sqrt 5) / 2) ≤ Real.log X :=
      (le_div_iff₀ differentiableOnEqExp).mp hNlt
    rw [← Real.log_pow] at h1
    exact (Real.log_le_log_iff (by positivity) hXPos).mp h1
  have hle : ({n : ℕ | 1 ≤ n ∧ n ≤ ⌊L⌋₊ ∧ ∃ p : ℕ, p ≠ 2 ∧ p ≠ 5 ∧ PrimeFibCondition p n}.ncard : ℝ)
      ≤ ({p : ℕ | p ≤ X ∧ p.Prime ∧ p ≠ 5 ∧ ¬ p ^ 2 ∣ Nat.fib (wallSunSunIndex p)}.ncard : ℝ) := by
    exact_mod_cast ncardLePrime hW hG hSubfieldInl
  have hc := hcountImpl _ hN₀
  push_cast
  linarith

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
