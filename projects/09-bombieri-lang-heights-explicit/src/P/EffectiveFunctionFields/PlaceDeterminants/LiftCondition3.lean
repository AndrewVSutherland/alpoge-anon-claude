module
public import P.EffectiveFunctionFields.PlaceDeterminants.BoundConditionCondition
import P.EffectiveFunctionFields.PlaceDeterminants.LiftCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.PlaceDeterminants
open Arithmetic.V.UltrafilterLogDerivatives Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants

private theorem boundPos_3 (Λ : ℝ) (w : Option Nat.Primes) : 0 < bound Λ w := by
  cases w <;> simp [bound, Real.exp_pos]

private theorem logEqElim (Λ : ℝ) (w : Option Nat.Primes) :
    Real.log (bound Λ w) = w.elim Λ fun _ => 0 := by
  cases w <;> simp [bound]

private theorem logBound_628 (maximalIdealEqLog : NumberFieldPlaceCondition) (a a' : Option Nat.Primes → ℝ) (Λ N : ℝ) (n : ℕ)
    (z : ℚ) (hz : z ≠ 0) (ha : (Function.support fun w => Real.log (a w)).Finite)
    (ha' : (Function.support fun w => Real.log (a' w)).Finite)
    (h : ∀ w, 0 < a w ∧ 0 < a' w ∧
      elimPadicNorm w z * a w ≤ evalNeTop (surjectiveIffValuation w) N * bound Λ w ^ n * a' w) :
    ∑ᶠ w, Real.log (a w) ≤ Real.log N + n * Λ + ∑ᶠ w, Real.log (a' w) := by
  have hSumBound_3 := maximalIdealEqLog
  obtain ⟨hvalImpl, -, hprodImpl⟩ := maximalIdealEqLog
  obtain ⟨hz1Impl, hz2, -⟩ := hprodImpl z hz
  classical
  set S : Finset (Option Nat.Primes) :=
    insert none (ha.toFinset ∪ ha'.toFinset ∪ hz1Impl.toFinset) with hS
  have sub : ∀ {g : Option Nat.Primes → ℝ} (hg : (Function.support g).Finite),
      (Function.support g) ⊆ ↑(hg.toFinset) := fun hg w hw => by simpa using hw
  have s1 : ha.toFinset ⊆ S :=
    (Finset.subset_union_left.trans Finset.subset_union_left).trans (Finset.subset_insert _ _)
  have s2 : ha'.toFinset ⊆ S :=
    (Finset.subset_union_right.trans Finset.subset_union_left).trans (Finset.subset_insert _ _)
  have s3Impl : hz1Impl.toFinset ⊆ S := Finset.subset_union_right.trans (Finset.subset_insert _ _)
  have e1 : ∑ᶠ w, Real.log (a w) = ∑ w ∈ S, Real.log (a w) :=
    finsum_eq_sum_of_support_subset _ ((sub ha).trans (Finset.coe_subset.2 s1))
  have e2 : ∑ᶠ w, Real.log (a' w) = ∑ w ∈ S, Real.log (a' w) :=
    finsum_eq_sum_of_support_subset _ ((sub ha').trans (Finset.coe_subset.2 s2))
  have e3Impl : ∑ w ∈ S, Real.log (elimPadicNorm w z) = 0 := by
    rw [← hz2]
    exact (finsum_eq_sum_of_support_subset _ ((sub hz1Impl).trans (Finset.coe_subset.2 s3Impl))).symm
  have hnone : none ∈ S := Finset.mem_insert_self _ _
  have e4 : ∑ w ∈ S, Real.log (evalNeTop (surjectiveIffValuation w) N) = Real.log N := by
    rw [Finset.sum_eq_single_of_mem none hnone]
    · simp [PrimesSupportCondition.elimIdentity_48 hSumBound_3]
    · intro w _ hw
      cases w with
      | none => exact absurd rfl hw
      | some q => simp [PrimesSupportCondition.elimIdentity_48 hSumBound_3]
  have e5 : ∑ w ∈ S, (n : ℝ) * Real.log (bound Λ w) = n * Λ := by
    rw [Finset.sum_eq_single_of_mem none hnone]
    · simp [logEqElim]
    · intro w _ hw
      cases w with
      | none => exact absurd rfl hw
      | some q => simp [logEqElim]
  have loc : ∀ w, Real.log (elimPadicNorm w z) + Real.log (a w) ≤
      Real.log (evalNeTop (surjectiveIffValuation w) N) + n * Real.log (bound Λ w) + Real.log (a' w) := by
    intro w
    obtain ⟨h1, h2, h3⟩ := h w
    have hy : 0 < elimPadicNorm w z := by rw [← hvalImpl]; exact (surjectiveIffValuation w).pos hz
    have hb := boundPos_3 Λ w
    have hl : 0 < elimPadicNorm w z * a w := mul_pos hy h1
    have hr := lt_of_lt_of_le hl h3
    have hs : evalNeTop (surjectiveIffValuation w) N ≠ 0 := by
      intro h0; rw [h0] at hr; simp at hr
    have := Real.log_le_log hl h3
    rw [Real.log_mul hy.ne' h1.ne', Real.log_mul (mul_ne_zero hs (pow_ne_zero _ hb.ne')) h2.ne',
      Real.log_mul hs (pow_ne_zero _ hb.ne'), Real.log_pow] at this
    exact this
  have hsum := Finset.sum_le_sum fun w (_ : w ∈ S) => loc w
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, e3Impl, e4, e5] at hsum
  rw [e1, e2]
  linarith

theorem liftCondition_72 : LiftCondition_53 := by
  intro maximalIdealEqLog a a' Λ N n y hy ha ha' h
  have key := logBound_628 maximalIdealEqLog a a' Λ N n y hy ha ha' h
  have hN : 0 < N := by
    obtain ⟨h1, h2, h3⟩ := h none
    have hy0 : 0 < elimPadicNorm none y := by rw [← maximalIdealEqLog.1]; exact (surjectiveIffValuation none).pos hy
    have hr := lt_of_lt_of_le (mul_pos hy0 h1) h3
    rw [PrimesSupportCondition.elimIdentity_48 maximalIdealEqLog] at hr
    have hb := boundPos_3 Λ none
    by_contra hN
    replace hN := not_lt.mp hN
    have : N * bound Λ none ^ n * a' none ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hN (pow_pos hb n).le) h2.le
    simp only [Option.elim] at hr
    linarith
  have differentiableOnEqExp := Real.log_le_sub_one_of_pos hN
  linarith

end Arithmetic.V.EffectiveLogDerivatives.PlaceDeterminants
