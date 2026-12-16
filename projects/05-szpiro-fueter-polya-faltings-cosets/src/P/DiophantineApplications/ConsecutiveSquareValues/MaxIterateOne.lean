module

public import P.DiophantineApplications.ConsecutiveSquareValues.SquareValueTests
import P.DiophantineApplications.ConsecutiveSquareValues.SeparableProdXSubCIffCastInjective

@[expose] public section

namespace Corollaries.EffectiveNumberFieldBounds

open Polynomial Arithmetic.V.EffectiveForm

private noncomputable def rangeInProof_110 (J : ℕ) : ℤ[X] := ∏ i ∈ Finset.range J, (X - C (i : ℤ))

private theorem rangeIdentity_242 (J : ℕ) :
    (rangeInProof_110 J).map (Int.castRingHom ℚ) = rangeInProof_14 J := by
  simp [rangeInProof_110, rangeInProof_14, Polynomial.map_prod]

private theorem rangeEqJ (J : ℕ) : (rangeInProof_110 J).natDegree = J := by
  rw [rangeInProof_110, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_range]

private theorem coeffLeB_5 {p : ℤ[X]} {B : ℤ} (hB : 0 ≤ B) (h : ∀ k, |p.coeff k| ≤ B)
    (k : ℕ) : |(p * X).coeff k| ≤ B := by
  cases k with
  | zero => simpa using hB
  | succ k => simpa using h k

private theorem rangeCoeff_24 (J k : ℕ) :
    |(rangeInProof_110 J).coeff k| ≤ (((J + 1) ^ J : ℕ) : ℤ) := by
  induction J generalizing k with
  | zero => simp [rangeInProof_110, coeff_one]; split_ifs <;> simp
  | succ J ih =>
    rw [rangeInProof_110, Finset.prod_range_succ, ← rangeInProof_110, mul_sub, coeff_sub, mul_comm _ (C _),
      coeff_C_mul]
    have hX := coeffLeB_5 (by positivity) ih k
    calc |(rangeInProof_110 J * X).coeff k - (J : ℤ) * (rangeInProof_110 J).coeff k|
        ≤ (((J + 1) ^ J : ℕ) : ℤ) + J * (((J + 1) ^ J : ℕ) : ℤ) := by
          refine (abs_sub _ _).trans (add_le_add hX ?_)
          rw [abs_mul, Nat.abs_cast]
          exact mul_le_mul_of_nonneg_left (ih k) (Nat.cast_nonneg _)
      _ = (((J + 1) ^ (J + 1) : ℕ) : ℤ) := by push_cast; ring
      _ ≤ (((J + 1 + 1) ^ (J + 1) : ℕ) : ℤ) := by
          exact_mod_cast Nat.pow_le_pow_left (Nat.le_succ _) _

private theorem maxRange_10 {g J : ℕ} (hJImpl : J ≤ g) :
    NatDegreeCoeffCondition_3 (max g ((g + 1) ^ g)) (rangeInProof_110 J) := by
  refine ⟨(rangeEqJ J).le.trans (hJImpl.trans (le_max_left _ _)), fun k => ?_⟩
  refine (rangeCoeff_24 J k).trans ?_
  have : (J + 1) ^ J ≤ (g + 1) ^ g :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hJImpl)
  exact_mod_cast this.trans (le_max_right _ _)

theorem maxIterateOne : LiftRangeConditionCondition_2 := by
  intro G G' hL hS g d J hd hJImpl F _ _ hF x hx
  have filterInProof_55 := hL.1
  have hg₁ : max g ((g + 1) ^ g) ≤ G^[1] g := by
    rw [Function.iterate_one]
    refine max_le (filterInProof_55.bLePow 1 g) (le_trans ?_ (filterInProof_55.2 g))
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hG : (G (max g ((g + 1) ^ g)) : ℝ) ≤ G' g := by
    exact_mod_cast hL.le (filterInProof_55.powBoundInProof_4 hg₁) (by norm_num)
  have hmapImpl := rangeIdentity_242 J
  have h := hS _ d (rangeInProof_110 J) (hd.trans (le_max_left _ _)) (maxRange_10 hJImpl)
    (hmapImpl ▸ (separableProdXSubCIffCastInjective J).1) F hF x (by rwa [hmapImpl])
  rw [hmapImpl] at h
  have hε : 1 / ((max g ((g + 1) ^ g) : ℕ) + 1 : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) (max g ((g + 1) ^ g))])
      (by positivity)
  have hx0 := valueNonneg_2 x
  dsimp only at h ⊢
  nlinarith [mul_le_mul_of_nonneg_right hε hx0]

end Corollaries.EffectiveNumberFieldBounds
