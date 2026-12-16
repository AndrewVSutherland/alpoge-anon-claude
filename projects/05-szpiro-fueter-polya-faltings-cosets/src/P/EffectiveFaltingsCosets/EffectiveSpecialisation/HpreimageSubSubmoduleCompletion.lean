module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.ExistsSubmoduleSpan
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.GLeIsTranscendenceBasis
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.AlgOfSizeGt
import P.EffectiveFaltingsCosets.EffectiveSpecialisation.OptionElimBounded

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
namespace ValuationConditionGCondition
open MvPolynomial Arithmetic.V.EffectiveForm

private theorem algOfSizeIff {τ τ' K : Type} [CommRing K] (e : τ ≃ τ') {y : τ' → K} {a : K} {g : ℕ}
    (h : AlgOfSize g y a) : AlgOfSize g (y ∘ e) a := by
  obtain ⟨H, hH0, boundedDegree_138, hH⟩ := h
  refine ⟨rename (Option.map e.symm) H, fun h0 => hH0 ?_, boundedDegree_138.rename _, ?_⟩
  · exact rename_injective _ (Option.map_injective e.symm.injective) (h0.trans (map_zero _).symm)
  · rw [aeval_rename]
    refine (congrArg (fun v => aeval v H) ?_).trans hH
    funext o
    cases o <;> simp

end ValuationConditionGCondition

open MvPolynomial Arithmetic.V.EffectiveForm ValuationConditionGCondition in
theorem hpreimageSubSubmoduleCompletion : ValuationConditionGCondition := by
  intro hpreimageSub G G' hG hT logMax_19 g k _ _ θ r ι _ ρ hρ ω submoduleCompletion hS hC hD K _ _ _ o ξ hξ
  obtain ⟨Φ₀⟩ := hpreimageSub k r ι ρ hρ ω submoduleCompletion hS hC K o ξ hξ
  obtain ⟨Φ, a, ha⟩ := existsSubmoduleSpan_3 Φ₀
  obtain ⟨m, T, hgm, realInProof_59, hEqInProof_35, heightLeFinrank⟩ := gLeIsTranscendenceBasis hG logMax_19 hρ hD hξ
  have hmono : ∀ i ≤ 50, G^[i] m ≤ G' g := fun i hi => (powBoundInProof_6 hG hi m).trans realInProof_59
  have hDerivativeIdentity_2 : g ≤ G' g := hgm.trans ((mulLePow_3 hG m).trans (hmono 1 (by omega)))
  haveI : IsEmpty (∅ : Finset Unit) := ⟨fun x => Finset.notMem_empty _ x.2⟩
  let e : ((∅ : Finset Unit) ⊕ T) ≃ T := Equiv.emptySum _ _
  have transcendentalAlgebraMap_9 : depInProof_14 (fun _ : Unit => θ) ∅ ξ T = (fun t : T => ξ t) ∘ e := by
    funext x
    rcases x with x | x
    · exact isEmptyElim x
    · rfl
  refine ⟨Φ, T, ?_, ?_, ?_, ⟨a, ha⟩, ?_, ?_, fun l => ⟨?_, fun i => ?_⟩⟩
  · show IntermediateField.adjoin ℚ (Set.range fun _ : Unit => θ) = ⊤
    rw [Set.range_const]
    exact hD.1
  · have hrgImpl := hD.2.2.2.1
    have hgg := hD.2.2.2.2.2.1
    have h1 := addBound_165 hG m
    have h2 : G m ≤ G' g := by simpa using hmono 1 (by omega)
    simp only [Fintype.card_unit]
    omega
  · intro a' b l
    obtain ⟨q, hq, hqp⟩ := hD.2.2.2.2.2.2.2 a' b l
    let f : Option (Fin (r + 1)) → Unit ⊕ Fin (r + 1) := fun x => x.elim (Sum.inl ()) Sum.inr
    refine ⟨rename f q, Bounded.mono hDerivativeIdentity_2 (Bounded.rename f hq), ?_⟩
    rw [← hqp, aeval_rename]
    unfold GeneratedCotangent.specialise
    refine congrArg (fun v => aeval v q) ?_
    funext x
    cases x <;> rfl
  · rw [transcendentalAlgebraMap_9]
    exact hEqInProof_35.1.comp e e.injective
  · intro j
    obtain ⟨μ, hμ0, arithmeticEffectiveForm_60, hHbasis_15⟩ := hD.2.1
    refine ⟨rename (fun _ => none) μ, fun h0 => hμ0 ?_, (arithmeticEffectiveForm_60.rename _).mono hDerivativeIdentity_2, ?_⟩
    · exact rename_injective _ (fun _ _ _ => rfl) (h0.trans (map_zero _).symm)
    · rw [aeval_rename]
      exact hHbasis_15
  · rw [transcendentalAlgebraMap_9]
    exact algOfSizeIff e ((heightLeFinrank l).mono (by simpa using hmono 0 (by omega)))
  · rw [transcendentalAlgebraMap_9]
    exact algOfSizeIff e ((algOfSizeGt hG hT.1 hD Φ ha hEqInProof_35 hgm heightLeFinrank i l).mono (hmono 10 (by omega)))

end Corollaries.LogCotangent
