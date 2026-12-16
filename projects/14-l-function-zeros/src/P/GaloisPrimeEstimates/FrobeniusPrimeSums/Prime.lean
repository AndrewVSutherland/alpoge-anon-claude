module

public import Mathlib.NumberTheory.LSeries.Deriv
public import Mathlib.NumberTheory.LSeries.Linearity

@[expose] public section

namespace ZeroFreeHalfPlane

open Complex LSeries

noncomputable def primeInProof_8 (g : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n.Prime then g n else 0

theorem primesEqLSeries (g : ℕ → ℂ) (w : ℂ) :
    ∑' p : Nat.Primes, g p * (p : ℂ) ^ (-w) = LSeries (primeInProof_8 g) w := by
  have h0 : primeInProof_8 g 0 = 0 := by simp [primeInProof_8, Nat.not_prime_zero]
  have hsupp : Function.support (fun n => term (primeInProof_8 g) w n) ⊆ {n : ℕ | n.Prime} := by
    intro n hn
    by_contra hp
    refine hn ?_
    simp only [term_def₀ h0]
    simp only [Set.mem_ofPred_eq] at hp
    simp [primeInProof_8, hp]
  rw [LSeries, ← tsum_subtype_eq_of_support_subset hsupp]
  refine tsum_congr fun p => ?_
  rw [term_def₀ h0]
  simp [primeInProof_8, p.2]

theorem logMulEqPrime (s : ℕ → ℝ) :
    logMul (primeInProof_8 fun n => (s n : ℂ)) = primeInProof_8 fun n => (s n * Real.log n : ℂ) := by
  funext n
  simp only [logMul, primeInProof_8]
  split_ifs
  · rw [← ofReal_natCast, ← ofReal_log (Nat.cast_nonneg n)]
    push_cast
    ring
  · simp

theorem abscissaOfAbsConvLeOne {g : ℕ → ℂ} {C : ℝ} (hC : ∀ n, n.Prime → ‖g n‖ ≤ C) :
    abscissaOfAbsConv (primeInProof_8 g) ≤ 1 := by
  refine abscissaOfAbsConv_le_of_le_const ⟨max C 0, fun n _ => ?_⟩
  simp only [primeInProof_8]
  split_ifs with hp
  · exact (hC n hp).trans (le_max_left _ _)
  · simp

theorem lSeriesSummableLogMul {g : ℕ → ℂ} {C : ℝ} (hC : ∀ n, n.Prime → ‖g n‖ ≤ C)
    {w : ℂ} (hw : 1 < w.re) : LSeriesSummable (logMul (primeInProof_8 g)) w :=
  LSeriesSummable_of_abscissaOfAbsConv_lt_re (by
    rw [abscissaOfAbsConv_logMul]
    exact (abscissaOfAbsConvLeOne hC).trans_lt (by exact_mod_cast hw))

theorem normLeSum_6 {g : ℕ → ℂ} {S : Finset ℕ} (hS : ∀ n ∉ S, n.Prime → g n = 0) :
    ∀ n, n.Prime → ‖g n‖ ≤ ∑ q ∈ S, ‖g q‖ := by
  intro n hn
  by_cases h : n ∈ S
  · exact Finset.single_le_sum (f := fun q => ‖g q‖) (fun q _ => norm_nonneg _) h
  · rw [hS n h hn, norm_zero]
    exact Finset.sum_nonneg fun q _ => norm_nonneg _

theorem primeEqZero_2 {g : ℕ → ℂ} {S : Finset ℕ}
    (hS : ∀ n ∉ S, n.Prime → g n = 0) {n : ℕ} (hn : n ∉ S) : primeInProof_8 g n = 0 := by
  unfold primeInProof_8
  split_ifs with hp
  · exact hS n hn hp
  · rfl

theorem lSeriesEqPrime {g : ℕ → ℂ} {S : Finset ℕ} (hS : ∀ n ∉ S, n.Prime → g n = 0)
    (w : ℂ) : LSeries (primeInProof_8 g) w = ∑ n ∈ S, primeInProof_8 g n * (n : ℂ) ^ (-w) := by
  have h0 : primeInProof_8 g 0 = 0 := by simp [primeInProof_8, Nat.not_prime_zero]
  rw [LSeries, tsum_eq_sum fun n hn => by
    rw [term_def₀ h0, primeEqZero_2 hS hn, zero_mul]]
  exact Finset.sum_congr rfl fun n _ => term_def₀ h0 w n

theorem differentiableLSeries {g : ℕ → ℂ} {S : Finset ℕ}
    (hS : ∀ n ∉ S, n.Prime → g n = 0) :
    Differentiable ℂ (LSeries (primeInProof_8 g)) := by
  have : LSeries (primeInProof_8 g) = fun w => ∑ n ∈ S, primeInProof_8 g n * (n : ℂ) ^ (-w) :=
    funext (lSeriesEqPrime hS)
  rw [this]
  intro w
  refine DifferentiableAt.fun_sum fun n _ => ?_
  by_cases hn : (n : ℂ) = 0
  · have : primeInProof_8 g n = 0 := by
      have hn' : n = 0 := by exact_mod_cast hn
      simp [primeInProof_8, hn', Nat.not_prime_zero]
    simp [this]
  · exact (differentiableAt_id.neg.const_cpow (Or.inl hn)).const_mul _

end ZeroFreeHalfPlane
