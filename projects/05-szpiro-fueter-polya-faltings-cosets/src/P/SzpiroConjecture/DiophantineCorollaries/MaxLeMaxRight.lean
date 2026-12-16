module
public import P.SzpiroConjecture.DiophantineCorollaries.LogMaxCondition

@[expose] public section

namespace Corollaries

open AbcStatement

private theorem naturalRadicalLePow_4 {N P : ℕ} (hP : ∀ p ∈ N.primeFactors, p ≤ P) :
    naturalRadical N ≤ 4 ^ P := by
  refine le_trans ?_ (primorial_le_four_pow P)
  refine Nat.le_of_dvd (primorial_pos P) ?_
  unfold naturalRadical primorial
  refine Finset.prod_dvd_prod_of_subset _ _ _ fun p hp => ?_
  exact Finset.mem_filter.2
    ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (hP p hp)), Nat.prime_of_mem_primeFactors hp⟩

private theorem oneLeNaturalRadical_2 (N : ℕ) : 1 ≤ naturalRadical N :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private theorem logBound_693 {C : ℕ} (hC : 1 ≤ C) :
    Real.log C ≤ (Nat.log 2 C + 1 : ℕ) := by
  have hlt : C < 2 ^ (Nat.log 2 C + 1) := Nat.lt_pow_succ_log_self (by norm_num) C
  have hCPos : (0 : ℝ) < C := by exact_mod_cast hC
  have hle : (C : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 C + 1) := by exact_mod_cast hlt.le
  have hLogIdentity_3 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hLogEqLogPos_9 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  calc Real.log C ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 C + 1)) := Real.log_le_log hCPos hle
    _ = (Nat.log 2 C + 1 : ℕ) * Real.log 2 := by rw [Real.log_pow]
    _ ≤ (Nat.log 2 C + 1 : ℕ) * 1 :=
        mul_le_mul_of_nonneg_left hLogIdentity_3 (by positivity)
    _ = (Nat.log 2 C + 1 : ℕ) := mul_one _

private theorem logBound_232 : Real.log 4 ≤ 2 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have := Real.log_two_lt_d9
  rw [h4]
  linarith

theorem maxLeMaxRight_2 : LogMaxCondition_5 := by
  intro κ C hR g hg k N hN hcop hcongInProof_3
  set κ' := max (κ g k) 1
  set C' := max (C g k) 1
  have hκ' : 1 ≤ κ' := le_max_right _ _
  have hC' : 1 ≤ C' := le_max_right _ _
  have hNeInProof : N.primeFactors.Nonempty := Nat.nonempty_primeFactors.2 (by omega)
  set P := N.primeFactors.max' hNeInProof
  have hMvPolynomialIdentity_4 : P ∈ N.primeFactors := Finset.max'_mem _ _
  have hPp : P.Prime := Nat.prime_of_mem_primeFactors hMvPolynomialIdentity_4
  refine ⟨P, hPp, Nat.dvd_of_mem_primeFactors hMvPolynomialIdentity_4, ?_⟩
  have hradImpl : (naturalRadical N : ℝ) ≤ (4 : ℝ) ^ P := by
    exact_mod_cast naturalRadicalLePow_4 fun p hp => Finset.le_max' _ p hp
  have hIdealMembershipEqDiscr : (1 : ℝ) ≤ naturalRadical N := by exact_mod_cast oneLeNaturalRadical_2 N
  have hbound : (N : ℝ) ≤ C' * (4 : ℝ) ^ (P * κ') := by
    calc (N : ℝ) ≤ C g k * (naturalRadical N : ℝ) ^ (κ g k) := hR g hg k N (by omega) hcop hcongInProof_3
      _ ≤ C' * (naturalRadical N : ℝ) ^ (κ g k) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left _ _) (by positivity)
      _ ≤ C' * (naturalRadical N : ℝ) ^ κ' :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hIdealMembershipEqDiscr (le_max_left _ _))
            (by positivity)
      _ ≤ C' * ((4 : ℝ) ^ P) ^ κ' :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hradImpl _) (by positivity)
      _ = C' * (4 : ℝ) ^ (P * κ') := by rw [pow_mul]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hHCIdentity_2 : (0 : ℝ) < C' := by exact_mod_cast hC'
  have hLogBound_38 : Real.log N ≤ Real.log C' + (P * κ' : ℕ) * Real.log 4 := by
    have := Real.log_le_log hNpos hbound
    rwa [Real.log_mul hHCIdentity_2.ne' (by positivity), Real.log_pow] at this
  have hLogDistinct := logBound_693 hC'
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hPp.one_lt.le
  have h4 : (P * κ' : ℕ) * Real.log 4 ≤ (P * κ' : ℕ) * 2 :=
    mul_le_mul_of_nonneg_left logBound_232 (by positivity)
  have hLP : ((Nat.log 2 C' + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 C' + 1 : ℕ) : ℝ) * P := by
    nlinarith
  change Real.log N ≤ ((Nat.log 2 C' + 1 + 2 * κ' : ℕ) : ℝ) * P
  push_cast at hLogBound_38 hLogDistinct h4 hLP ⊢
  nlinarith

end Corollaries
