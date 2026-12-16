import P.EffectiveFunctionFields.SpecialisationHeights.Height

noncomputable section

namespace Arithmetic.MilnorWood.Cone.CharZeroIntermediateFieldCondition_26
open MvPolynomial Module Arithmetic.V.EffectiveForm TupleHeightInequality

private theorem derivation_sum_apply {K : Type} [Field K] [CharZero K] {ι : Type} (s : Finset ι) (f : ι → Derivation ℚ K K)
    (x : K) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem matrixIdentity_42 (hD : V.DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_5) (hE : V.DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3)
    {K : Type} [Field K] [CharZero K] {n : ℕ} (τ : Fin n → K) (hτ : IsTranscendenceBasis ℚ τ) :
    ∃ D : Basis (Fin n) K (Derivation ℚ K K), ArithmeticCondition_11 D τ := by
  have hτ' : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) τ :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).1 hτ
  obtain ⟨D, hLamEqZero, hSpanGtWithLp⟩ := hD K ⊥ (Fin n) τ hτ'
  have hli : LinearIndependent K D := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have := congrArg (fun d : Derivation ℚ K K => d (τ j)) hc
    simpa [derivation_sum_apply, hSpanGtWithLp] using this
  have hspImpl : ⊤ ≤ Submodule.span K (Set.range D) := by
    intro d _
    have hd : d = ∑ i, d (τ i) • D i := by
      have h0 := hE K ⊥ K (Fin n) τ hτ' (d - ∑ i, d (τ i) • D i) ?_ ?_
      · exact sub_eq_zero.1 h0
      · intro x hx
        obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
        exact Derivation.map_algebraMap _ q
      · intro i
        simp [hSpanGtWithLp]
    rw [hd]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨Basis.mk hli hspImpl, fun i j => ?_⟩
  simp [Basis.mk_apply, hSpanGtWithLp]

end Arithmetic.MilnorWood.Cone.CharZeroIntermediateFieldCondition_26
