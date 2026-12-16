import P.TranscendenceValuations.TranscendenceBasisExistence.ValuationIffUniformBoundsCondition
import P.TranscendenceValuations.TranscendenceBasisExistence.IsDiscreteValuationRingTrdeg
import P.TranscendenceValuations.TranscendenceBasisExistence.ValuationIdentity

set_option autoImplicit false
noncomputable section
namespace UniformBounds.CompEquivPosIffTheory
open IntermediateField GT ValuationHeightToolkit Set MvPolynomial

theorem valuationBound_15 (evalEqSum : UniformBounds.MatrixLogAddSubgroupCondition) (uniformBounds : UniformBounds.UpdateSubringCondition) : UniformBounds.ValuationSubringMvPolynomial_2 := by
  intro k F L _ _ _ _ _ _ _ _ K _ _ j submoduleZMod_8 submoduleZMod_2 ge fr τ σ _ _ _ _ valuationSubringRatFunc_4 u i z natDegreeBound un tb
  obtain ⟨comapInProof, mulNotMemNonunits, -, -, -, submoduleInProof_2⟩ := uniformBounds k F submoduleZMod_2 τ valuationSubringRatFunc_4 u i natDegreeBound
  let _ : Algebra k valuationSubringRatFunc_4 := ((algebraMap k F).codRestrict valuationSubringRatFunc_4 comapInProof.2).toAlgebra
  obtain ⟨L', _, _, _, _, j', fr'⟩ := evalEqSum.2 k K submoduleZMod_8 (IsLocalRing.ResidueField valuationSubringRatFunc_4)
  obtain ⟨O, hc, hP, hs⟩ := valuationIdentity_66 j j' valuationSubringRatFunc_4 (fun _ => rfl) ⟨IsLocalRing.residue valuationSubringRatFunc_4, fun _ => rfl⟩
    (fun a h => (IsLocalRing.residue_eq_zero_iff a).2 ((valuationSubringRatFunc_4.valuation_lt_one_iff a).2 h))
    (evalEqSum.1 k F L K j submoduleZMod_8 ge fr).2.1 (evalEqSum.1 k _ L' K j' submoduleZMod_8 ge fr').2.1
  have E : valuationSubringRatFunc_4.valuation.IsEquiv (O.valuation.comap (algebraMap F L)) := Valuation.isEquiv_of_val_le_one (by
    intro x
    rw [valuationSubringRatFunc_4.valuation_le_one_iff, Valuation.comap_apply, O.valuation_le_one_iff, ← hc]
    rfl)
  have le : ∀ a b, valuationSubringRatFunc_4.valuation a ≤ valuationSubringRatFunc_4.valuation b ↔ O.valuation (algebraMap F L a) ≤ O.valuation (algebraMap F L b) := E
  have lt : ∀ a, valuationSubringRatFunc_4.valuation a < 1 ↔ O.valuation (algebraMap F L a) < 1 := fun a => by
    simpa only [map_one] using lt_iff_lt_of_le_iff_le (le 1 a)
  have polynomialMvPolynomial_3 : ∀ p ∈ Algebra.adjoin F (range j), ∃ a, O.valuation p = O.valuation (algebraMap F L a) := fun p hp => by
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (pMemSubmodule_10 j hp)
    obtain ⟨a, -, e, -⟩ := hs _ c.support c _ (Module.Basis.ofVectorSpace k K).linearIndependent
    exact ⟨a, e⟩
  refine ⟨O, hc, ⟨isTranscendenceBasisElim natDegreeBound.1 (ValuationSurjectivePosIffTheory.trdegEqCardinal fr.1 fr.2 tb), (lt _).1 natDegreeBound.2.1, fun P P0 hvImpl => ?_⟩,
    ⟨(map_ne_zero _).2 un.1, (lt _).1 un.2.1, fun x hx => ?_⟩, fun ι _ a f hf => ?_⟩
  · have w := (submoduleInProof_2 (IsLocalRing.ResidueField valuationSubringRatFunc_4) (IsLocalRing.residue valuationSubringRatFunc_4) (fun n => IsLocalRing.residue valuationSubringRatFunc_4 ⟨u n.1, mulNotMemNonunits _⟩)
      IsLocalRing.residue_surjective inferInstance (fun c => ⟨comapInProof.2 c, rfl⟩) fun n => ⟨mulNotMemNonunits _, rfl⟩).2
    obtain ⟨Q, rfl⟩ := exists_rename_eq_of_vars_subset_range P (Sum.map (Subtype.val : {n // n ≠ i} → τ) (id : σ → σ))
      (Sum.map_injective.2 ⟨Subtype.val_injective, Function.injective_id⟩) (by
        rintro (n | n) m
        · exact ⟨.inl ⟨n, fun e => hvImpl (e ▸ m)⟩, rfl⟩
        · exact ⟨.inr n, rfl⟩)
    have := hP {n // n ≠ i} σ (fun n => ⟨u n.1, mulNotMemNonunits _⟩) z Q fun h => P0 (by
      rw [algebraicIndependent_iff.1 (isTranscendenceBasisElim w (ValuationSurjectivePosIffTheory.trdegEqCardinal fr'.1 fr'.2 tb)).1 Q h, map_zero])
    rw [aeval_rename, Sum.elim_comp_map]
    exact this
  · obtain ⟨p, hp, q, hq, rfl⟩ := mem_adjoin_iff_div.1 (fr.1.ge (mem_top (x := x)))
    obtain ⟨a, singleIdentity⟩ := polynomialMvPolynomial_3 p hp
    obtain ⟨b, evalIdentity⟩ := polynomialMvPolynomial_3 q hq
    have e : O.valuation (p / q) = O.valuation (algebraMap F L (a / b)) := by rw [map_div₀, map_div₀, map_div₀, singleIdentity, evalIdentity]
    rw [e] at hx ⊢
    exact (le _ _).1 (un.2.2 _ ((lt _).2 hx))
  · obtain ⟨a₀, h0, e, m⟩ := hs ι Finset.univ a f hf
    rw [e]
    refine le_antisymm ?_ (Finset.sup_le m)
    rcases h0 with rfl | ⟨l, rfl⟩
    · rw [map_zero, map_zero]; exact zero_le
    · exact valuationBound_24 O (algebraMap F L ∘ a) l

end UniformBounds.CompEquivPosIffTheory
