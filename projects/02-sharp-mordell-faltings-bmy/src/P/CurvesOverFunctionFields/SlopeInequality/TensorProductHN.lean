import P.CurvesOverFunctionFields.SlopeInequality.Inter
import P.CurvesOverFunctionFields.SlopeInequality.AddMonoidHomMk

namespace Arithmetic.FunctionFieldCurves.SlopeInequality

open Module TensorProduct
open scoped NNReal Classical

theorem haHN : InterPositivityCondition := by
  intro c hA hB hI hT sumCondition_5 hS hL L Ω F _ _ _ _ _ _ t ht hg C p hp hMulLeMulOfNonnegLeftIdentity_2 a a' n α α' ha' ha hF hN hN'
  have ad : ∀ m : ℤ, 2 ≤ m → SubmoduleSpanCondition_2 (C.ν m) (C.X.R m 0) := fun m hm => (hB L Ω F t ht hg C m hm).1
  have h1 := ad a (by omega)
  have h2 := ad a' (by omega)
  have hτ := sumCondition_5 Ω F F L t ht _ _ _ _ h1 h2
  have e0 : SSImpl C.X a a' 0 = box (C.X.R a 0) (C.X.R a' 0) := by rw [SSImpl, placeAeval, inf_top_eq]
  have hDegreeIdentity_2 := (hA.degree L Ω t ht F F (F ⊗[Ω] F)).tensor _ _ _ (TensorProduct.mk Ω F F) _ _ α α' h1 h2 hτ
    (fun b v hvImpl v' hv' => (hT Ω F F b.1 _ _ _ _ (h1.1 b) (h2.1 b)).2.2 v hvImpl v' hv') hN hN'
  have := hS Ω (F ⊗[Ω] F) F L t ht _ (fun i => C.ν (a + a' + i)) (SSImpl C.X a a') (idealIdentity C.X.D) p
    (fun i => ((i * (i - a) : ℕ) : ℝ) / 2) (α + α') n (e0 ▸ hτ) (fun i => by rw [SSImpl, valuationBoundIdentity_14, SSImpl, inf_assoc])
    (e0 ▸ hDegreeIdentity_2) hp fun i hi => by
      rw [hF i hi]
      exact ⟨ad _ (by omega), fun b => hL L Ω F t ht C.X b hg _ (hMulLeMulOfNonnegLeftIdentity_2 b) a a' i ha' ha (hF i hi)⟩
  refine this.trans (add_le_add (le_of_eq (Finset.sum_congr rfl fun i hi => ?_))
    (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)))
  · rw [hF i (Finset.mem_range.1 hi)]
  · have rk : ∀ m : ℕ, 2 ≤ m → (finrank Ω (C.X.R m 0) : ℝ) ≤ 2 * genusImpl Ω F * m := by
      intro m hm
      have hd : ((m : ℤ) • C.X.K + 0).asIdealEqP = m * (2 * genusImpl Ω F - 2) := by rw [add_zero, mulIdentity_59, c.ratFunc_7]
      have hg' : (2 : ℤ) ≤ genusImpl Ω F := by exact_mod_cast hg
      have hm' : (2 : ℤ) ≤ m := by exact_mod_cast hm
      have := c.ratFunc_10 Ω F _ (by rw [hd]; nlinarith)
      rw [hd] at this
      have h' : (finrank Ω (C.X.R m 0) : ℤ) ≤ 2 * genusImpl Ω F * m := by
        unfold Frame.R
        nlinarith
      exact_mod_cast h'
    rw [e0, ((hI Ω F F _).2 _).1]
    push_cast
    refine (mul_le_mul (rk a (by omega)) (rk a' (by omega)) (by positivity) (by positivity)).trans (le_of_eq ?_)
    ring

end Arithmetic.FunctionFieldCurves.SlopeInequality
