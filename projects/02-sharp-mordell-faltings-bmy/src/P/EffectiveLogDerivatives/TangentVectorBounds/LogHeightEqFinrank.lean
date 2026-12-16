import P.EffectiveLogDerivatives.TangentVectorBounds.Chart2
import P.ArithmeticVariants.EffectiveNumberFieldBounds.HeightBound

noncomputable section

namespace Arithmetic.TangentVectorBounds.IsHomogeneousAbsoluteValueTheory

open NumberField Height Module AbcStatement

variable {ι F : Type} [Field F] [NumberField F]

theorem heightLeFinrank_6 [Finite ι] (y : ι → F) (a b : ι) : logHeight₁ (y a / y b) ≤ logHeight y := by
  rw [logHeight₁_div_eq_logHeight]
  have h := logHeight_comp_le ![a, b] y
  have e : y ∘ ![a, b] = ![y a, y b] := by
    funext i
    fin_cases i <;> simp
  rwa [e] at h

theorem logHeightBound_7 [Fintype ι] (t : ι → F) : logHeight t ≤ ∑ a, logHeight₁ (t a) := by
  have h := Arithmetic.V.BoundedDegreeImpl.heightBound_2 (t ∘ (Fintype.equivFin ι).symm)
  rw [logHeight_comp_equiv] at h
  exact h.trans_eq (Equiv.sum_comp (Fintype.equivFin ι).symm fun a => logHeight₁ (t a))

theorem logHeightEqFinrank_2 (x : F) : logHeight₁ x = finrank ℚ F * ht x := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  unfold ht
  rw [mul_comm]
  exact (div_mul_cancel₀ _ hd.ne').symm

end Arithmetic.TangentVectorBounds.IsHomogeneousAbsoluteValueTheory
