module
public import P.FaltingsHeightBounds.ThetaTransformationFormula.ArithmeticAbelianHeightsCondition3

public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

private lemma addIdentity_891 (τ : Matrix (Fin g) (Fin g) ℂ) (α β : Fin g → ℝ)
    (k : Fin g → ℤ) : expInProof_26 τ (α + fun j => (k j : ℝ)) β = expInProof_26 τ α β := by
  unfold expInProof_26
  conv_rhs => rw [← (Equiv.addRight k).tsum_eq]
  refine tsum_congr fun n => ?_
  have hu : (fun j => (n j : ℂ) + (((α + fun j => (k j : ℝ)) j : ℝ) : ℂ)) =
      fun j => (((Equiv.addRight k n) j : ℤ) : ℂ) + (α j : ℂ) := by
    ext j
    simp only [Pi.add_apply, Equiv.coe_addRight, Int.cast_add, ofReal_add, ofReal_intCast]
    ring
  rw [hu]

private lemma addEqExp_17 (τ : Matrix (Fin g) (Fin g) ℂ) (α β : Fin g → ℝ)
    (k : Fin g → ℤ) : expInProof_26 τ α (β + fun j => (k j : ℝ)) =
      exp (2 * Real.pi * I * (α ⬝ᵥ fun j => (k j : ℝ) : ℝ)) * expInProof_26 τ α β := by
  unfold expInProof_26
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have hElim : ((fun j => (n j : ℂ) + α j) ⬝ᵥ
      fun j => (((β + fun j => (k j : ℝ)) j : ℝ) : ℂ)) =
      ((fun j => (n j : ℂ) + α j) ⬝ᵥ fun j => (β j : ℂ)) +
        (((∑ j, n j * k j : ℤ)) : ℂ) + ((α ⬝ᵥ fun j => (k j : ℝ) : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.add_apply, ofReal_add, ofReal_intCast, Int.cast_sum, Int.cast_mul,
      ofReal_sum, ofReal_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hElim]
  set A := Real.pi * I * ((fun j => (n j : ℂ) + α j) ⬝ᵥ τ *ᵥ fun j => (n j : ℂ) + α j)
  set B := (fun j => (n j : ℂ) + α j) ⬝ᵥ fun j => (β j : ℂ)
  set r : ℂ := ((α ⬝ᵥ fun j => (k j : ℝ) : ℝ) : ℂ)
  have hsplit : A + 2 * Real.pi * I * (B + ((∑ j, n j * k j : ℤ) : ℂ) + r) =
      (2 * Real.pi * I * r + (A + 2 * Real.pi * I * B)) +
        ((∑ j, n j * k j : ℤ) : ℂ) * (2 * Real.pi * I) := by ring
  rw [hsplit, exp_add, exp_int_mul_two_pi_mul_I, mul_one, exp_add]

private lemma unfoldConvLhsEq_2 (τ : Matrix (Fin g) (Fin g) ℂ) (α β : Fin g → ℝ) :
    expInProof_26 τ (-α) (-β) = expInProof_26 τ α β := by
  unfold expInProof_26
  conv_lhs => rw [← (Equiv.neg (Fin g → ℤ)).tsum_eq]
  refine tsum_congr fun n => ?_
  have hu : (fun j => (((Equiv.neg (Fin g → ℤ) n) j : ℤ) : ℂ) + (((-α) j : ℝ) : ℂ)) =
      -fun j => (n j : ℂ) + α j := by
    ext j
    simp only [Equiv.neg_apply, Pi.neg_apply, Int.cast_neg, ofReal_neg]
    ring
  have hb : (fun j => (((-β) j : ℝ) : ℂ)) = -fun j => (β j : ℂ) := by
    ext j
    simp
  rw [hu, hb, neg_dotProduct, mulVec_neg, dotProduct_neg, neg_neg, neg_dotProduct, dotProduct_neg,
    neg_neg]

private lemma unfoldTsumCongrGt (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : CharZeroDerivationRankGermData g M) : expInProof M τ c =
      expInProof_26 τ (fun j => ((c.1 j : ℕ) : ℝ) / M) (fun j => ((c.2 j : ℕ) : ℝ) / M) := by
  unfold expInProof expInProof_2 expInProof_26
  refine tsum_congr fun n => ?_
  simp only [Pi.zero_apply, zero_add, ofReal_div, ofReal_natCast]

theorem addIdentity_356 : MatrixExpCondition_2 := fun _ =>
  ⟨fun τ α β k => ⟨addIdentity_891 τ α β k, addEqExp_17 τ α β k⟩,
    unfoldConvLhsEq_2, unfoldTsumCongrGt⟩

end Arithmetic.AbelianHeights
