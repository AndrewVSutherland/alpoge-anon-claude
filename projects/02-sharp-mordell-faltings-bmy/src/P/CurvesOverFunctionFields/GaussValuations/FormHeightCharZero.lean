import P.CurvesOverFunctionFields.GaussValuations.FoundationsLemmas

noncomputable section

namespace Arithmetic.Parshin.Val

open Module FunctionFieldCurves IntermediateField Polynomial
open scoped NNReal Classical

namespace DivMulCancelLeftRpowInvNatCastPowTheory

theorem valuationEqOne_10 {K : Type} [Field K] (V : ValuationSubring K) {y : K} (hy : y ≠ 0)
    (h1 : y ∈ V) (h2 : y⁻¹ ∈ V) : V.valuation y = 1 := by
  have a := (V.valuation_le_one_iff y).mpr h1
  have c := (V.valuation_le_one_iff y⁻¹).mpr h2
  rw [map_inv₀] at c
  have hNeInProof : V.valuation y ≠ 0 := by simpa using hy
  exact le_antisymm a ((inv_le_one₀ (zero_lt_iff.mpr hNeInProof)).mp c)

theorem powLeUniv {k K : Type} [Field k] [Field K] [Algebra k K] (X : Frame k K) {s : ℕ}
    (b : Fin s → k) (hb : Function.Injective b) (β : Valuation k ℝ≥0) (w : ℕ) (φ : K)
    (subIff_4 : matrixInProof_26 (logHeightLeFinrank_2 β) X b w φ ≤ 1) (i j' : Fin s) (hj' : j' ≠ i) (j : Fin (asIdealEqP X)) :
    algebraicIndependentIdentity (logHeightLeFinrank_2 β) (algebraicIndependentEqZero X ((φ * endInProof_2 X b ^ w) ^ (j.1 + 1))) (b i) (β (b i - b j')) ≤
      ((∏ l ∈ Finset.univ.erase i, max (β (b i - b j')) (β (b i - b l)) : ℝ≥0) ^ (w * (j.1 + 1)) : ℝ≥0) := by
  set ρ : ℝ := (β (b i - b j') : ℝ) with hρ
  have hDominantModulusEqLtOfLeOfNe : 0 < ρ := by
    rw [hρ, NNReal.coe_pos, pos_iff_ne_zero, Ne, Valuation.zero_iff, sub_eq_zero]
    exact fun h => hj' (hb h).symm
  set g := algebraicIndependentIdentity (logHeightLeFinrank_2 β) (algebraicIndependentEqZero X ((φ * endInProof_2 X b ^ w) ^ (j.1 + 1))) (b i) ρ with hg
  have hg0 : 0 ≤ g := Real.iSup_nonneg fun _ => mul_nonneg (NNReal.coe_nonneg _) (pow_nonneg hDominantModulusEqLtOfLeOfNe.le _)
  set M : ℝ := ∏ l ∈ Finset.univ.erase i, max ρ (β (b i - b l)) with hM
  have hMPos : 0 < M := Finset.prod_pos fun l _ => lt_max_of_lt_left hDominantModulusEqLtOfLeOfNe
  have hprodImpl : ∏ l, max ρ (logHeightLeFinrank_2 β (b i - b l)) = ρ * M := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [logHeightLeFinrank_2, sub_self, map_zero, NNReal.coe_zero, max_eq_left hDominantModulusEqLtOfLeOfNe.le, hM]
  have hgs : valuationLtIsAlgebraic (logHeightLeFinrank_2 β) X b w φ (b i) ρ ≤ 1 := by
    refine le_trans ?_ subIff_4
    exact le_ciSup (f := fun π : Fin s × Fin s => valuationLtIsAlgebraic (logHeightLeFinrank_2 β) X b w φ (b π.1) (logHeightLeFinrank_2 β (b π.1 - b π.2)))
      (Set.finite_range _).bddAbove (i, j')
  have hsup : g ^ (1 / ((j.1 : ℝ) + 1)) ≤
      ⨆ i' : Fin (asIdealEqP X), algebraicIndependentIdentity (logHeightLeFinrank_2 β) (algebraicIndependentEqZero X ((φ * endInProof_2 X b ^ w) ^ (i'.1 + 1))) (b i) ρ ^ (1 / ((i'.1 : ℝ) + 1)) :=
    le_ciSup (f := fun i' : Fin (asIdealEqP X) =>
      algebraicIndependentIdentity (logHeightLeFinrank_2 β) (algebraicIndependentEqZero X ((φ * endInProof_2 X b ^ w) ^ (i'.1 + 1))) (b i) ρ ^ (1 / ((i'.1 : ℝ) + 1)))
      (Set.finite_range _).bddAbove j
  unfold valuationLtIsAlgebraic at hgs
  rw [hprodImpl, div_mul_cancel_left₀ hDominantModulusEqLtOfLeOfNe.ne'] at hgs
  have oneLeExpExp : g ^ (1 / ((j.1 : ℝ) + 1)) ≤ M ^ w := by
    have h := le_trans (mul_le_mul_of_nonneg_right hsup (by positivity)) hgs
    rw [inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)] at h
    exact h
  have hjj : ((j.1 + 1 : ℕ) : ℝ)⁻¹ = 1 / ((j.1 : ℝ) + 1) := by push_cast; rw [one_div]
  have key : g = (g ^ (1 / ((j.1 : ℝ) + 1))) ^ (j.1 + 1) := by
    rw [← hjj, Real.rpow_inv_natCast_pow hg0 (Nat.succ_ne_zero _)]
  rw [key]
  calc (g ^ (1 / ((j.1 : ℝ) + 1))) ^ (j.1 + 1) ≤ (M ^ w) ^ (j.1 + 1) :=
        pow_le_pow_left₀ (by positivity) oneLeExpExp _
    _ = _ := by rw [← pow_mul, hM]; push_cast; rfl

theorem algebraMapEqAeval_2 {k K : Type} [Field k] [Field K] [Algebra k K] (X : Frame k K) {s : ℕ}
    (b : Fin s → k) (hx : ∀ c, X.x ≠ algebraMap k K c) (w : ℕ) (φ : K) (i : Fin s) (n : ℕ)
    (htrImpl : AevalAdjoinSimpleCondition X ((φ * endInProof_2 X b ^ w) ^ n)) :
    algebraMap k⟮X.x⟯ K (Algebra.trace k⟮X.x⟯ K ((φ * (X.x - algebraMap k K (b i)) ^ w) ^ n)) =
      aeval X.x (algebraicIndependentEqZero X ((φ * endInProof_2 X b ^ w) ^ n)) /
        (∏ l ∈ Finset.univ.erase i, (X.x - algebraMap k K (b l))) ^ (w * n) := by
  set Q : k⟮X.x⟯ := ∏ l ∈ Finset.univ.erase i, (AdjoinSimple.gen k X.x - algebraMap k k⟮X.x⟯ (b l))
    with hQ
  have hCoeffMembership : algebraMap k⟮X.x⟯ K Q = ∏ l ∈ Finset.univ.erase i, (X.x - algebraMap k K (b l)) := by
    simp only [hQ, map_prod, map_sub, AdjoinSimple.algebraMap_gen, ← IsScalarTower.algebraMap_apply]
  have hValuePos_51 : (∏ l ∈ Finset.univ.erase i, (X.x - algebraMap k K (b l))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l _ => sub_ne_zero.mpr (hx (b l))
  have hψ : (φ * (X.x - algebraMap k K (b i)) ^ w) ^ n = (Q ^ (w * n))⁻¹ • (φ * endInProof_2 X b ^ w) ^ n := by
    rw [Algebra.smul_def, map_inv₀, map_pow, hCoeffMembership, endInProof_2,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    generalize ∏ l ∈ Finset.univ.erase i, (X.x - algebraMap k K (b l)) = P at hValuePos_51 ⊢
    generalize X.x - algebraMap k K (b i) = t
    field_simp
    ring
  rw [hψ, LinearMap.map_smul, smul_eq_mul, map_mul, map_inv₀, map_pow, hCoeffMembership, ← htrImpl,
    ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen, div_eq_inv_mul]

end DivMulCancelLeftRpowInvNatCastPowTheory

theorem formHeightCharZero_4 : ValuationConditionOrderOneCenters := by
  intro _ hPow hOrdNonneg formHeightImpl isWeightedHomogeneous_33 k K _ _ _ _ X s b hB β N w V hN hEvalEqNorm hV φ hφ subIff_4
  have : CharZero k := IrreducibleSubmoduleCondition.charZeroInProof (F := K)
  obtain ⟨htrans, hfin, -⟩ := hOrdNonneg k K X s b hB
  have hx : ∀ c, X.x ≠ algebraMap k K c := fun c h => htrans (by rw [h]; exact isAlgebraic_algebraMap c)
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ
    (fun j => V.valuation (X.x - algebraMap k K (b j)))
    ⟨⟨0, by have := hB.two; omega⟩, Finset.mem_univ _⟩
  refine ⟨i, (V.valuation_le_one_iff _).mp ?_⟩
  have : CharZero k⟮X.x⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮X.x⟯).injective
  have extInProof_15 : V.valuation (N.factorial : K) = 1 := by
    have hk0Impl : (N.factorial : k) ≠ 0 := fun h => by rw [h, map_zero] at hEvalEqNorm; exact zero_ne_one hEvalEqNorm
    rw [← map_natCast (algebraMap k K)]
    refine DivMulCancelLeftRpowInvNatCastPowTheory.valuationEqOne_10 V ((_root_.map_ne_zero _).mpr hk0Impl) ((hV _).mpr hEvalEqNorm.le) ?_
    rw [← map_inv₀, hV, map_inv₀, hEvalEqNorm, inv_one]
  refine hPow k⟮X.x⟯ K V.ValueGroup V.valuation (φ * (X.x - algebraMap k K (b i)) ^ w) 1 N hN extInProof_15 ?_
  intro j hj
  rw [one_pow, V.valuation_le_one_iff]
  obtain ⟨htrImpl, hdegImpl⟩ := formHeightImpl k K X s b hB w φ hφ (j + 1)
  rw [DivMulCancelLeftRpowInvNatCastPowTheory.algebraMapEqAeval_2 X b hx w φ i (j + 1) htrImpl]
  refine isWeightedHomogeneous_33 k K β V X.x s (w * (j + 1)) b i _ hV hB.inj hB.two hx ?_
    (fun l => hi l (Finset.mem_univ l)) ?_
  · refine hdegImpl.trans ?_
    rw [mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  · intro j' hj'
    exact DivMulCancelLeftRpowInvNatCastPowTheory.powLeUniv X b hB.inj β w φ subIff_4 i j' hj' ⟨j, hj⟩

end Arithmetic.Parshin.Val
