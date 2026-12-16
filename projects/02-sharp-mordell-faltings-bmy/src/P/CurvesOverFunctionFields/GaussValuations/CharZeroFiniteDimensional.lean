import P.CurvesOverFunctionFields.GaussValuations.FoundationsLemmas

noncomputable section

namespace Arithmetic.Parshin.Val

open Module FunctionFieldCurves IntermediateField Polynomial
open scoped NNReal Classical

namespace HtraceCoeProdTheory

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem aevalEqAlgebraMap_26 (x : K) (p : k[X]) :
    aeval x p = algebraMap k⟮x⟯ K (aeval (AdjoinSimple.gen k x) p) := by
  rw [← Polynomial.aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

theorem powLeT_7 {g t : ℝ} (hg : 0 ≤ g) (ht : 0 ≤ t) (n : ℕ) (h : g ≤ t ^ (n + 1)) :
    g ^ (1 / (n + 1 : ℝ)) ≤ t := by
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  calc g ^ (1 / (n + 1 : ℝ)) ≤ (t ^ (n + 1)) ^ (1 / (n + 1 : ℝ)) :=
        Real.rpow_le_rpow hg h (by positivity)
    _ = t := by
        rw [one_div, show (n + 1 : ℝ) = ((n + 1 : ℕ) : ℝ) by push_cast; ring]
        exact Real.pow_rpow_inv_natCast ht (by omega)

end HtraceCoeProdTheory

open HtraceCoeProdTheory in
theorem charZeroFiniteDimensional : ValuationConditionBelowCondition_4 := by
  intro hP hD hT hO hF k K _ _ _ _ X s b hb β w φ hφ c ρ hρ
  obtain ⟨htrImpl, hfin, -⟩ := hO k K X s b hb
  have : CharZero k := IrreducibleSubmoduleCondition.charZeroInProof (k := k) (F := K)
  have : FiniteDimensional k⟮X.x⟯ K := hfin
  have : CharZero k⟮X.x⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮X.x⟯).injective
  obtain ⟨measureInProof_22, hDivPosIdentity_3⟩ := (hD k K β X.x c).1 ρ hρ htrImpl inferInstance
  obtain ⟨ν, hDenDivIntCastEqOneIff, hMulEqCastLe⟩ := hT k⟮X.x⟯ K measureInProof_22 (φ * endInProof_2 X b ^ w)
  have hquotInProof : ValuationAlgebraMapNatTraceDualData β X.x c ρ ν := by
    intro p
    rw [← hDivPosIdentity_3 p, aevalEqAlgebraMap_26, hDenDivIntCastEqOneIff]
  refine ⟨ν, hquotInProof, ?_⟩
  have hpos : ∀ j, 0 < max ρ (logHeightLeFinrank_2 β (c - b j)) := fun j => lt_of_lt_of_le hρ (le_max_left _ _)
  have hPosOfMulPosRightIdentity : 0 < ∏ j, max ρ (logHeightLeFinrank_2 β (c - b j)) := Finset.prod_pos fun j _ => hpos j
  have hdel : (ν (endInProof_2 X b) : ℝ) = ∏ j, max ρ (logHeightLeFinrank_2 β (c - b j)) := by
    unfold endInProof_2
    rw [map_prod, NNReal.coe_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    have h1 := hquotInProof (Polynomial.X - C (b j))
    simp only [map_sub, aeval_X, aeval_C] at h1
    rw [h1, (hP k β c ρ hρ).lin (b j)]
  have hsup : (⨆ i : Fin (asIdealEqP X), algebraicIndependentIdentity (logHeightLeFinrank_2 β) (algebraicIndependentEqZero X ((φ * endInProof_2 X b ^ w) ^ (i.1 + 1))) c ρ ^
      (1 / (i.1 + 1 : ℝ))) ≤ ν (φ * endInProof_2 X b ^ w) := by
    refine Real.iSup_le (fun i => ?_) (NNReal.coe_nonneg _)
    have htrace := (hF k K X s b hb w φ hφ (i.1 + 1)).1
    have hg : algebraicIndependentIdentity (logHeightLeFinrank_2 β) (algebraicIndependentEqZero X ((φ * endInProof_2 X b ^ w) ^ (i.1 + 1))) c ρ =
        measureInProof_22 (algebraMap k⟮X.x⟯ K (Algebra.trace k⟮X.x⟯ K ((φ * endInProof_2 X b ^ w) ^ (i.1 + 1)))) := by
      rw [← hDivPosIdentity_3, aevalEqAlgebraMap_26]
      unfold AevalAdjoinSimpleCondition at htrace
      rw [htrace]
    refine powLeT_7 (by rw [hg]; exact NNReal.coe_nonneg _) (NNReal.coe_nonneg _) i.1 ?_
    rw [hg, ← NNReal.coe_pow]
    exact_mod_cast hMulEqCastLe (i.1 + 1)
  have hψ : (ν (φ * endInProof_2 X b ^ w) : ℝ) = ν φ * (∏ j, max ρ (logHeightLeFinrank_2 β (c - b j))) ^ w := by
    rw [map_mul, map_pow, NNReal.coe_mul, NNReal.coe_pow, hdel]
  unfold valuationLtIsAlgebraic
  calc _ ≤ (ν (φ * endInProof_2 X b ^ w) : ℝ) * (ρ / ∏ j, max ρ (logHeightLeFinrank_2 β (c - b j))) ^ w :=
        mul_le_mul_of_nonneg_right hsup (by positivity)
    _ = ν φ * ρ ^ w := by
        rw [hψ, div_pow, mul_assoc, mul_div_assoc', mul_comm (_ ^ w) (ρ ^ w), mul_div_assoc,
          div_self (pow_ne_zero _ hPosOfMulPosRightIdentity.ne'), mul_one]

end Arithmetic.Parshin.Val
