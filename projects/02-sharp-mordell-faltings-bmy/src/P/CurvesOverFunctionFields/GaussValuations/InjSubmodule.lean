import P.CurvesOverFunctionFields.GaussValuations.FoundationsLemmas

noncomputable section

namespace Arithmetic.Parshin.Val

open Module FunctionFieldCurves IntermediateField Polynomial
open scoped NNReal Classical

theorem injSubmodule : ArithmeticValCondition_5 := by
  intro hRS eReal_10 hH hRD hP k K _ _ _ _ X s b hb β η hη
  obtain ⟨p, hp, -⟩ := hP k β s b hb.inj
  have hsum : ∑ i, submoduleInProof_2 X (b i) η = 0 := (hRS k K X s b hb η hη).1
  have subIff_4 : 0 ≤ matrixInProof_26 (logHeightLeFinrank_2 β) X b 2 η :=
    (hH k K X s b hb (logHeightLeFinrank_2 β) (fun a => (β a).2) (by simp [logHeightLeFinrank_2]) (fun a a' => by simp [logHeightLeFinrank_2]) 2 η hη 1).2.1
  refine ⟨fun π => if π.2 = p π.1 then
    (b π.1 - b π.2) * (∑ l with β (b l - b π.1) < β (b π.1 - b π.2), submoduleInProof_2 X (b l) η) else 0, ?_, ?_⟩
  · intro π
    dsimp only
    split_ifs with h
    · by_cases hNeInProof : π.1 = π.2
      · simpa [hNeInProof] using subIff_4
      have hpos : (0 : ℝ) < β (b π.1 - b π.2) := by
        have : b π.1 - b π.2 ≠ 0 := sub_ne_zero.2 (fun e => hNeInProof (hb.inj e))
        exact_mod_cast (Valuation.pos_iff β).2 this
      have hd := (hRD k K X s b hb β η hη (b π.1) _ hpos).1
      have hle : valuationLtIsAlgebraic (logHeightLeFinrank_2 β) X b 2 η (b π.1) (β (b π.1 - b π.2)) ≤ matrixInProof_26 (logHeightLeFinrank_2 β) X b 2 η :=
        le_ciSup (f := fun π : Fin s × Fin s => valuationLtIsAlgebraic (logHeightLeFinrank_2 β) X b 2 η (b π.1) (logHeightLeFinrank_2 β (b π.1 - b π.2)))
          (Set.finite_range _).bddAbove π
      simp only [NNReal.coe_lt_coe] at hd
      rw [map_mul, NNReal.coe_mul, mul_comm]
      exact hd.trans hle
    · simpa using subIff_4
  · intro u
    rw [(eReal_10 k K X s b hb η hη).2.2.2 u, hp u _ hsum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hi : b i - b (p i) = 0
    · have : i = p i := hb.inj (sub_eq_zero.1 hi)
      rw [← this]
      simp
    · simp only [mvPolynomialInProof_3]
      rw [← mul_assoc, div_mul_cancel₀ _ hi]

end Arithmetic.Parshin.Val
