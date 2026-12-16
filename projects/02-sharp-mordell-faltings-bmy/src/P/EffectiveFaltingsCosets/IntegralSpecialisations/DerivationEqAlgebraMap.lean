module
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.CoeffConditionMemSubmodule

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.CorollariesLogCotangentCondition_6

private theorem finset_sum_derivation_apply {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {ι : Type}
    (t : Finset ι) (f : ι → Derivation R A A) (x : A) : (∑ i ∈ t, f i) x = ∑ i ∈ t, f i x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]

theorem derivationEqAlgebraMap_5 {E C K : Type} [Field E] [Field C] [Field K] [Algebra E C] [Algebra E K]
    [Algebra C K] [IsScalarTower E C K] [CharZero E] {m : ℕ} {y : Fin m → C} (hy : IsTranscendenceBasis E y)
    (D : Derivation E K K) :
    ∃ (Dc : Fin m → Derivation E C C) (Dt : Fin m → Derivation E K K) (v : Derivation C K K),
      (∀ i f, Dt i (algebraMap C K f) = algebraMap C K (Dc i f)) ∧
        ∀ x, D x = ∑ i, D (algebraMap C K (y i)) * Dt i x + v x := by
  classical
  choose Dc hDrestrict using fun i : Fin m => FiniteOfAlgebraicIndependentOreTheory.existsDerivation_2 (K := C) hy.1
    fun j => if i = j then (1 : C) else 0
  choose Dt hDt using fun i => FiniteOfAlgebraicIndependentOreTheory.algebraMapIdentity_16 (K := K) (Dc i)
  set D0Impl : Derivation E K K := D - ∑ i, D (algebraMap C K (y i)) • Dt i with hD0
  have hCompAlgebraMapIdentity : ∀ j, D0Impl.compAlgebraMap C (y j) = 0 := by
    intro j
    simp [hD0, Derivation.compAlgebraMap_apply, finset_sum_derivation_apply, hDt, hDrestrict]
  have hAlgebraMapIdentity_197 : ∀ f, D0Impl (algebraMap C K f) = 0 := fun f => by
    have := FiniteOfAlgebraicIndependentOreTheory.valueEqZero_34 (D0Impl.compAlgebraMap C) (S := Set.range y)
      (by rintro _ ⟨j, rfl⟩; exact hCompAlgebraMapIdentity j) (hy.isAlgebraic_field.isAlgebraic f)
    simpa [Derivation.compAlgebraMap_apply] using this
  obtain ⟨v, hvImpl⟩ := FiniteOfAlgebraicIndependentOreTheory.existsHeightOneSpectrumAsIdeal D0Impl hAlgebraMapIdentity_197
  refine ⟨Dc, Dt, v, hDt, fun x => ?_⟩
  rw [hvImpl, hD0]
  simp [Derivation.coe_sub, finset_sum_derivation_apply, smul_eq_mul]

end Corollaries.LogCotangent.CorollariesLogCotangentCondition_6
