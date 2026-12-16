module
public import P.DiophantineApplications.CurveFunctionFields.TowerConditionTowerCondition
public import P.EffectiveHeightBounds.FormHeights.CorollariesCondition
public import P.EffectiveHeightBounds.FormHeights.NatAbsProdNeZeroIff
public import P.EffectiveHeightBounds.FormHeights.NatAbsForallFinTwo

@[expose] public section

namespace Arithmetic.Deduction.RationalValues
open Arithmetic.Roth.Subspace

theorem primeFactorsBound_3 (m : ℕ) : (1 : ℝ) ≤ ∏ p ∈ m.primeFactors, (p : ℝ) := by
  have h : 0 < ∏ p ∈ m.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have h' : (1 : ℝ) ≤ ((∏ p ∈ m.primeFactors, p : ℕ) : ℝ) := by exact_mod_cast h
  rwa [Nat.cast_prod] at h'

theorem expNatAbs {A : ℕ → ℕ → ℕ → ℕ} (hA : ManyTermAbcWith A) (n : ℕ) (hn : 2 ≤ n)
    (x : Fin (n + 1) → ℤ) (hsum : ∑ i, x i = 0)
    (hValuationLeOne : ∀ I : Finset (Fin (n + 1)), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, x i ≠ 0)
    (hg : Finset.univ.gcd x = 1) (i : Fin (n + 1)) :
    |(x i : ℝ)| ≤ Real.exp (A n 1 0) *
      (∏ p ∈ (∏ j, x j).natAbs.primeFactors, (p : ℝ)) ^ (n.choose 2 + 1) := by
  have h := corollariesExp hA natAbsProdNeZeroIff natAbsForallFinTwo
    n 0 hn x hsum hg hValuationLeOne i
  have hR : ((AbcStatement.naturalRadical (∏ j, x j).natAbs : ℕ) : ℝ) =
      ∏ p ∈ (∏ j, x j).natAbs.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod]
    rfl
  rw [hR] at h
  simp only [Nat.cast_zero, zero_add, div_one] at h
  rw [show ((n.choose 2 : ℕ) : ℝ) + 1 = ((n.choose 2 + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast] at h
  exact h

theorem powBoundInProof_1680 {B C ρ : ℝ} {k : ℕ} (hB : B ≤ C) (hB0 : 0 ≤ B) (hρ : 1 ≤ ρ)
    (hk : k ≤ 4) : B * ρ ^ k ≤ C * ρ ^ 4 :=
  mul_le_mul hB (pow_le_pow_right₀ hρ hk) (by positivity) (hB0.trans hB)

theorem unfoldLeSelfPow : TowerConditionTowerCondition_2 := by
  intro A hA r x hr hsum hValuationLeOne hg i
  have hρ := primeFactorsBound_3 (∏ j, x j).natAbs
  have submoduleMatrix_8 : Real.exp (A 2 1 0) ≤ Real.exp ((A 2 1 0 + A 3 1 0 : ℕ) : ℝ) :=
    Real.exp_le_exp.2 (by push_cast; linarith [(Nat.cast_nonneg (A 3 1 0) : (0 : ℝ) ≤ A 3 1 0)])
  have hC3 : Real.exp (A 3 1 0) ≤ Real.exp ((A 2 1 0 + A 3 1 0 : ℕ) : ℝ) :=
    Real.exp_le_exp.2 (by push_cast; linarith [(Nat.cast_nonneg (A 2 1 0) : (0 : ℝ) ≤ A 2 1 0)])
  rcases hr with rfl | rfl
  · exact (expNatAbs hA 2 le_rfl x hsum hValuationLeOne hg i).trans
      (powBoundInProof_1680 submoduleMatrix_8 (Real.exp_pos _).le hρ (by decide))
  · exact (expNatAbs hA 3 (by norm_num) x hsum hValuationLeOne hg i).trans
      (powBoundInProof_1680 hC3 (Real.exp_pos _).le hρ (by decide))

end Arithmetic.Deduction.RationalValues
