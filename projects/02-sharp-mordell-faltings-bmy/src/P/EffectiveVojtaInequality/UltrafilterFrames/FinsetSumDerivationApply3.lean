module
public import P.EffectiveVojtaInequality.UltrafilterFrames.CharZeroAdjoinCondition
public import P.EffectiveVojtaInequality.UltrafilterFrames.MvPolynomialAeval
public import P.EffectiveVojtaInequality.UltrafilterFrames.IntermediateField

@[expose] public section

noncomputable section

namespace Arithmetic.AmpleCotangent.FilterCondition

open Module

variable {K : Type} [Field K] [CharZero K]

theorem existsIsTranscendenceBasis_5 (hK : (⊤ : IntermediateField ℚ K).FG) :
    ∃ (n : ℕ) (T : Fin n → K), IsTranscendenceBasis ℚ T := by
  obtain ⟨s, hs⟩ := hK
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (s : Set K)) K := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, hs, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨t, htsImpl, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (s : Set K)
  have : Finite t := (s.finite_toSet.subset htsImpl).to_subtype
  exact ⟨Nat.card t, _, ht.comp_equiv (Finite.equivFin t).symm⟩

theorem valueEqZero_402 (d : Derivation ℚ K K) {x : K} (hx : x ∈ (⊥ : IntermediateField ℚ K)) :
    d x = 0 := by
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
  exact d.map_algebraMap q

theorem finset_sum_derivation_apply {n : ℕ} (g : Fin n → K) (D : Fin n → Derivation ℚ K K) (x : K) :
    (∑ i, g i • D i) x = ∑ i, g i * D i x := by
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih,
      Derivation.smul_apply, smul_eq_mul]

theorem basisDerivation_6 {n : ℕ} {T : Fin n → K} (hT : IsTranscendenceBasis ℚ T) :
    Nonempty (Basis (Fin n) K (Derivation ℚ K K)) := by
  have hbot : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) T :=
    (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).1 hT
  obtain ⟨D, -, hD⟩ := Arithmetic.V.DerivationCharZeroTheory.mvPolynomialAeval K ⊥ (Fin n) T hbot
  have hli : LinearIndependent K D := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := congrArg (fun d : Derivation ℚ K K => d (T i)) hg
    simpa [finset_sum_derivation_apply, hD, Finset.sum_ite_eq'] using h
  have hspImpl : ⊤ ≤ Submodule.span K (Set.range D) := by
    intro d _
    have hzeroImpl : d - ∑ i, d (T i) • D i = 0 := by
      refine Arithmetic.V.DerivationCharZeroTheory.intermediateFieldAdjoin K ⊥ K (Fin n) T hbot _ (fun x hx => ?_) (fun j => ?_)
      · rw [Derivation.sub_apply, finset_sum_derivation_apply, valueEqZero_402 d hx]
        simp [valueEqZero_402 _ hx]
      · rw [Derivation.sub_apply, finset_sum_derivation_apply]
        simp [hD, Finset.sum_ite_eq']
    rw [sub_eq_zero.1 hzeroImpl]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact ⟨Basis.mk hli hspImpl⟩

theorem basisDerivation_5 : CharZeroIntermediateFieldCondition_26 := by
  intro K _ _ hK
  obtain ⟨n, T, hT⟩ := existsIsTranscendenceBasis_5 hK
  obtain ⟨b⟩ := basisDerivation_6 hT
  refine ⟨n, b, fun hn => ?_⟩
  subst hn
  exact hT.isEmpty_iff_isAlgebraic.1 inferInstance

end Arithmetic.AmpleCotangent.FilterCondition
