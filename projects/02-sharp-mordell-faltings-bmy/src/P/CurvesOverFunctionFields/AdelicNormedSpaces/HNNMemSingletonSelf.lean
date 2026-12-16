import P.CurvesOverFunctionFields.AdelicNormedSpaces.CommonInterLevelVData

namespace Arithmetic.FunctionFieldCurves

open scoped NNReal

theorem hNNMemSingletonSelf : PlaceConditionCondition_34 := by
  classical
  intro hC primeCharP hR L Ω _ _ _ t hb N p ⟨a, ha0, hp⟩
  obtain ⟨N', hNN', hMatrixEqLam, -⟩ := primeCharP L Ω t hb N {a}
  have haN : a ∈ N'.1 := hMatrixEqLam a (Finset.mem_singleton_self a)
  obtain ⟨hPolynomialMembership, π, hsurj, hValuationIff, hordImpl⟩ := hR L Ω t hb N'
  have ha' : (⟨a, haN⟩ : N'.1) ≠ 0 := fun h => ha0 (congrArg Subtype.val h)
  have hfin := hC.ratFunc_4 L N'.1 ⟨a, haN⟩ ha'
  refine ⟨hfin.toFinset.image fun P => Classical.choose (hsurj P), fun b => ?_⟩
  by_cases h1 : b.1 a = 1
  · exact Or.inl (hp b h1)
  · right
    have hP : π b ∈ hfin.toFinset := by
      rw [Set.Finite.mem_toFinset]
      intro h0
      apply h1
      have hlg := hordImpl b ⟨a, haN⟩
      rw [h0, Int.cast_zero, zero_mul] at hlg
      have hNeInProof : (b.1 a : ℝ) ≠ 0 := by
        rw [NNReal.coe_ne_zero]
        exact (Valuation.ne_zero_iff _).2 ha0
      have differentiableOnEqExp : Real.log (b.1 a : ℝ) = 0 := by
        simpa [logLeNatAbs] using hlg
      rcases Real.log_eq_zero.1 differentiableOnEqExp with h | h | h
      · exact absurd h hNeInProof
      · exact_mod_cast h
      · exact absurd h (by have := (b.1 a).2; linarith)
    refine ⟨_, Finset.mem_image_of_mem _ hP, fun x hx => ?_⟩
    exact (hValuationIff b _).1 (Classical.choose_spec (hsurj (π b))).symm x (hNN' hx)

end Arithmetic.FunctionFieldCurves
