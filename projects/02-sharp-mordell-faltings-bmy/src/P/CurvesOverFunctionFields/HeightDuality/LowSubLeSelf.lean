import P.CurvesOverFunctionFields.HeightDuality.SuccNsmulSupLeIff

noncomputable section

namespace Arithmetic.ModuliHeights.HeightDuality

open FunctionFieldCurves IntermediateField Module Set
open scoped NNReal Classical

theorem lowSubLeSelf : ConsConditionFactorialCondition := by
  intro F M _ _ _ r I h A B hA hB
  obtain ⟨c, hc⟩ := h.low A hA
  refine ⟨c, fun n => ?_⟩
  have h0 : ∀ j : ℕ, (n + c) • isAlgClosedIsLocalRing id A - j • isAlgClosedIsLocalRing id B ≤ (n + c) • isAlgClosedIsLocalRing id A := fun j =>
    sub_le_self _ (nsmul_nonneg (valueNonneg_73 id B) j)
  have h1 : ∀ j d : ℕ, IdealIsPrimeCondition F (ValuationMvPolynomialCondition F ((n + c) • isAlgClosedIsLocalRing id A - j • isAlgClosedIsLocalRing id B)) d →
      IdealIsPrimeCondition F (ValuationMvPolynomialCondition F ((n + c) • isAlgClosedIsLocalRing id A)) (d + j * (I (Fin.cons B fun _ => A) * (n + c + r).choose r)) := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      intro d hd
      rw [succ_nsmul, ← sub_sub] at hd
      exact (ih _ (h.cut A B hA hB (n + c) _ d (h0 j) hd)).mono subset_rfl (le_of_eq (by ring))
  obtain ⟨d, h2, h3⟩ := ((h.upper A hA (n + c)).mono (ValuationMvPolynomialCondition.mono (h0 (n + c))) le_rfl).existsPoint
  exact ⟨d, by rwa [smul_sub], h1 _ d h3 _ (hc n)⟩

end Arithmetic.ModuliHeights.HeightDuality
