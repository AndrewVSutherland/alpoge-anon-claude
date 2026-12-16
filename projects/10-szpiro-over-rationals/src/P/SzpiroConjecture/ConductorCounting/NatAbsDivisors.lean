module

public import P.SzpiroConjecture.ConductorCounting.CardConditionCondition

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConductorCountBounds

private theorem valuePos_96 (A B : ℤ) : 0 < natAbsPrimeFactors_2 A B :=
  Finset.prod_pos fun p hp => by
    have hp0 := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).pos
    split_ifs <;> positivity

private theorem valuePos_176 (f : ℕ → ℤ → ℤ → ℕ) (A B : ℤ) :
    0 < corollariesConductorCount_3 f A B := by
  have := valuePos_96 A B
  unfold corollariesConductorCount_3
  positivity

private theorem mulIff_53 {d N X : ℝ} (hd : 0 < d) (hN : 0 < N) :
    d ≤ d / N * X ↔ N ≤ X := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hN, mul_le_mul_iff_right₀ hd]

private theorem oneBound_489 (hB : FactorizationProdCondition) (f : ℕ → ℤ → ℤ → ℕ) (X : ℝ) (n : ℕ)
    (A B : ℤ) : |factorizationProd_3 f X n A B| ≤ 1 := by
  have hs : |(factorizationProd n A B : ℝ)| ≤ 1 := by exact_mod_cast (hB f n A B).1
  have hi : |corollariesConductorCount (((|negCubicDiscr A B| : ℤ) : ℝ) ≤ factorizationProd_2 f n A B * X)| ≤ 1 := by
    unfold corollariesConductorCount; split_ifs <;> simp
  rw [factorizationProd_3, abs_mul]
  simpa using mul_le_mul hs hi (abs_nonneg _) zero_le_one

theorem natAbsDivisors : CorollariesConductorCountCondition_10 := by
  intro hId hCoeffConditionIdentity_4 hBd f X Y hY A B hD
  set M := 36 * (negCubicDiscr A B).natAbs ^ 3
  set T := M.divisors.filter fun n => ¬ n ≤ ⌊Y⌋₊
  have hM : M ≠ 0 := by simp [M, hD]
  have hd : (0 : ℝ) < ((|negCubicDiscr A B| : ℤ) : ℝ) := by exact_mod_cast abs_pos.2 hD
  have hN : (0 : ℝ) < corollariesConductorCount_3 f A B := by exact_mod_cast valuePos_176 f A B
  have hfull : ∑ n ∈ M.divisors, factorizationProd_3 f X n A B =
      corollariesConductorCount (PrimeCondition A B ∧ (corollariesConductorCount_3 f A B : ℝ) ≤ X) := by
    refine (hId f A B hD fun v => corollariesConductorCount (((|negCubicDiscr A B| : ℤ) : ℝ) ≤ v * X)).trans ?_
    rw [mulIff_53 hd hN]
    by_cases hR : PrimeCondition A B <;> by_cases hX : (corollariesConductorCount_3 f A B : ℝ) ≤ X <;>
      simp [corollariesConductorCount, hR, hX]
  have htrunc : ∑ n ∈ M.divisors.filter (· ≤ ⌊Y⌋₊), factorizationProd_3 f X n A B =
      ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, factorizationProd_3 f X n A B := by
    refine Finset.sum_subset (fun n hn => ?_) fun n hn hn' => ?_
    · obtain ⟨hn, logInProof_151⟩ := Finset.mem_filter.1 hn
      exact Finset.mem_Icc.2 ⟨Nat.pos_of_mem_divisors hn, logInProof_151⟩
    · obtain ⟨hn1, logInProof_151⟩ := Finset.mem_Icc.1 hn
      have hs : factorizationProd n A B = 0 := by
        by_contra hs
        exact hn' (Finset.mem_filter.2
          ⟨Nat.mem_divisors.2 ⟨(hCoeffConditionIdentity_4 A B hD).1 n hn1 hs, hM⟩, logInProof_151⟩)
      simp [factorizationProd_3, hs]
  rw [← hfull, ← htrunc, ← Finset.sum_filter_add_sum_filter_not M.divisors (· ≤ ⌊Y⌋₊),
    add_sub_cancel_left]
  by_cases htail : FactorizationProdCondition_2 f X Y A B
  ·
    have h1 : corollariesConductorCount (FactorizationProdCondition_2 f X Y A B) = 1 := by simp [corollariesConductorCount, htail]
    rw [h1, one_mul,
      ← Finset.sum_filter_of_ne (p := fun n => factorizationProd n A B ≠ 0) fun n _ h hs => h (by
        simp [factorizationProd_3, hs])]
    refine (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun n _ => oneBound_489 hBd f X n A B).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (T.filter fun n => factorizationProd n A B ≠ 0).card ≤
        (M.divisors.filter fun n => factorizationProd n A B ≠ 0).card :=
      Finset.card_le_card fun n hn => by
        simp only [T, Finset.mem_filter] at hn ⊢
        exact ⟨hn.1.1, hn.2⟩
    exact_mod_cast hcard.trans (hCoeffConditionIdentity_4 A B hD).2
  ·
    rw [Finset.sum_eq_zero fun n hn => ?_]
    · simp [corollariesConductorCount, htail]
    obtain ⟨-, logInProof_151⟩ := Finset.mem_filter.1 hn
    have hSqrtBound_2 : Y < n := (Nat.floor_lt (by linarith)).1 (not_le.1 logInProof_151)
    by_cases hs : factorizationProd n A B = 0
    · simp [factorizationProd_3, hs]
    · have hle : ¬ ((|negCubicDiscr A B| : ℤ) : ℝ) ≤ factorizationProd_2 f n A B * X := fun h =>
        htail ⟨hD, n, hSqrtBound_2, hs, h⟩
      simp only [factorizationProd_3, corollariesConductorCount, hle, ↓reduceIte, mul_zero]

end Corollaries.ConductorCount
