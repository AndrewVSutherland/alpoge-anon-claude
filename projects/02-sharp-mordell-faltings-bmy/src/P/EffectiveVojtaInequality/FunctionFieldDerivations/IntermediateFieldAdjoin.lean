module
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.ArgConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.MvPolynomialPolynomialRootClsData

theorem intermediateFieldAdjoin_12 : IntermediateFieldAdjoinCondition_18 := by
  intro X γ c hκ
  set L := IntermediateField.adjoin ℚ (Set.range (Sum.elim c X.T))
  have lAlgebraMap : X.κ ≤ L := by
    rw [hκ]
    exact IntermediateField.adjoin.mono _ _ _ (by rw [Set.Sum.elim_range]; exact Set.subset_union_left)
  have hAddOrderOfEqN : ∀ i, X.T i ∈ L := fun i => IntermediateField.subset_adjoin _ _ ⟨Sum.inr i, rfl⟩
  have hint : ∀ y : X.K, IsIntegral L y := by
    intro y
    have h1 : IsAlgebraic (Algebra.adjoin X.κ (Set.range X.T)) y := X.basis.isAlgebraic.isAlgebraic y
    have h2 : IsAlgebraic ((Algebra.adjoin X.κ (Set.range X.T)).restrictScalars ℚ) y := h1
    have hle : (Algebra.adjoin X.κ (Set.range X.T)).restrictScalars ℚ ≤ L.toSubalgebra := by
      intro z hz
      have hsub : Algebra.adjoin X.κ (Set.range X.T) ≤ (IntermediateField.extendScalars lAlgebraMap).toSubalgebra :=
        Algebra.adjoin_le (Set.range_subset_iff.2 hAddOrderOfEqN)
      exact hsub hz
    have h3 : IsAlgebraic L y := IsAlgebraic.tower_top_of_subalgebra_le hle h2
    exact h3.isIntegral
  obtain ⟨S, hS⟩ := X.fg
  have htop : IntermediateField.adjoin L (S : Set X.K) = ⊤ := by
    apply IntermediateField.restrictScalars_injective ℚ
    rw [IntermediateField.restrictScalars_adjoin, IntermediateField.restrictScalars_top, eq_top_iff]
    have hIntermediateFieldEqTop_4 : IntermediateField.restrictScalars ℚ (IntermediateField.adjoin X.κ (S : Set X.K)) = ⊤ := by
      rw [hS, IntermediateField.restrictScalars_top]
    rw [← hIntermediateFieldEqTop_4, IntermediateField.restrictScalars_adjoin]
    exact IntermediateField.adjoin.mono _ _ _ (Set.union_subset_union_left _ (SetLike.coe_subset_coe.2 lAlgebraMap))
  have hfin : FiniteDimensional L (IntermediateField.adjoin L (S : Set X.K)) :=
    IntermediateField.finiteDimensional_adjoin fun y _ => hint y
  rw [htop] at hfin
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

end Arithmetic.V.MvPolynomialPolynomialRootClsData
