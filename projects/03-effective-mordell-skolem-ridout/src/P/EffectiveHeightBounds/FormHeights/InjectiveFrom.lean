import P.EffectiveHeightBounds.FueterPolyaRationalCase.DenDenNz
import P.EffectiveHeightBounds.FormHeights.CorollariesCondition
import P.EffectiveHeightBounds.FormHeights.NatAbsForallFinTwo
import P.EffectiveHeightBounds.FormHeights.NatAbsProdNeZeroIff
import P.EffectiveHeightBounds.FormHeights.ExplicitConstantsForm

namespace Arithmetic.Deduction.RationalValues
open Arithmetic.Roth.Subspace Arithmetic.E.LamIdentityAbcStatementCondition

def InjectiveFrom (z : ℕ) : Prop := ∀ n : ℕ, Odd n → (fun x : ℕ => 2 ^ x)^[6] z ≤ n →
  Function.Injective fun p : ℚ × ℚ => p.1 ^ n + 3 * p.2 ^ n

theorem twoThree {A : ℕ → ℕ → ℕ → ℕ} (hA : ManyTermAbcWith A) {B : ℕ} (hB : ∀ n ≤ 3, A n 1 0 ≤ B) : UnivGcdCondition B := by
  intro r x hr hsum hValuationLeOne hg i
  obtain ⟨n, rfl, two, three⟩ : ∃ n, r = n + 1 ∧ 2 ≤ n ∧ n ≤ 3 := ⟨r - 1, by omega, by omega, by omega⟩
  have h := corollariesExp hA natAbsProdNeZeroIff natAbsForallFinTwo
    n 0 two x hsum hg hValuationLeOne i
  have hR : ((AbcStatement.naturalRadical (∏ j, x j).natAbs : ℕ) : ℝ) = ∏ p ∈ (∏ j, x j).natAbs.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod]
    rfl
  rw [hR] at h
  simp only [Nat.cast_zero, zero_add, div_one] at h
  rw [show ((n.choose 2 : ℕ) : ℝ) + 1 = ((n.choose 2 + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast] at h
  have one : (1 : ℝ) ≤ ∏ p ∈ (∏ j, x j).natAbs.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod]
    exact Nat.one_le_cast.2 (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have four : n.choose 2 + 1 ≤ 4 := Nat.succ_le_succ (Nat.choose_le_choose 2 three)
  exact h.trans (mul_le_mul (Real.exp_le_exp.2 (Nat.cast_le.2 (hB n three))) (pow_le_pow_right₀ one four)
    (by positivity) (Real.exp_pos _).le)

theorem powStrictBound_90 {u v : ℕ} (two : 2 ≤ u) (lt : u + 1 ≤ v) : 24 + 2 * 2 ^ 2 ^ u < 2 ^ 2 ^ v := by
  have h₁ : 2 ^ 2 ≤ 2 ^ u := Nat.pow_le_pow_right two_pos two
  have h₂ : 2 ^ (u + 1) ≤ 2 ^ v := Nat.pow_le_pow_right two_pos lt
  have h₃ : 2 ^ 4 ≤ 2 ^ 2 ^ u := Nat.pow_le_pow_right two_pos h₁
  have h₄ : 2 ^ (2 ^ u + 2) ≤ 2 ^ 2 ^ v := Nat.pow_le_pow_right two_pos (by omega)
  rw [pow_add] at h₄
  omega

theorem aevalIdentity_275 (h z : ℕ) : (fun x : ℕ => 2 ^ x)^[h] z = AbcStatement.tower h z := by
  induction h with
  | zero => rfl
  | succ h ih => rw [Function.iterate_succ_apply', ih, AbcStatement.tower]

theorem injectiveFrom (z : ℕ) (hz : 421 ≤ z) : InjectiveFrom z := fun n odd le => by
  obtain ⟨y, rfl⟩ : ∃ y, z = y + 400 + 1 := ⟨z - 401, by omega⟩
  refine denDenNz (2 ^ 2 ^ AbcStatement.tower 4 (y + 400)) (twoThree (computableCondition_5 blockSizeInProof_4
    singletonNonemptyCard haveISucc listHeightUnfold iSupNonnegUnfold)
      fun m hm => ExplicitConstantsFormImpl.belowBlockSize_3 (by omega) (by omega) (by omega)) n odd ?_
  rw [aevalIdentity_275, AbcStatement.tower, AbcStatement.tower] at le
  exact (powStrictBound_90 (le_trans (by omega) (yLeTower 4 (y + 400))) (towerBoundInProof_2 4 (y + 400) 1)).trans_le le

theorem fueterPolyaExplicit : InjectiveFrom 421 := injectiveFrom 421 le_rfl

end Arithmetic.Deduction.RationalValues
