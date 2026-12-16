import P.ShafarevichVarieties.RegularPluriforms.TangentTangentSmoothHypersurfaces
import P.TranscendenceValuations.DerivativeValuationBounds.DataAt

set_option autoImplicit false
noncomputable section

namespace ProjectiveVarieties.B
theorem isAlgClosedIsAlgClosureMap : RingsProductRootAdaptData → ValuationSubringUniformBounds := by
  intro o K Ω _ _ _ _ _ _ p τ E fg hτ hE σ _ _ O u i hu
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have : Algebra.IsAlgebraic K Ω := IsAlgClosure.isAlgebraic
  rcases CharZeroSubmoduleCondition.split o.uniformBounds_20 fg hτ hu with h | ⟨q, u₀, w, i₀, a, b⟩
  · exact Or.inl fun z hz => h z ((hE z).1 hz)
  have hEImpl := fun z => (hE z).trans (b z)
  obtain ⟨hw, G, al⟩ := CharZeroSubmoduleCondition.valuationLtIsAlgebraic E hEImpl o.uniformBounds fg a
  obtain ⟨L, _, _, _, _, _, ρ, e, f2, e0, hρ, un, natDegreeBound, mvPolynomialIff⟩ := CharZeroSubmoduleCondition.dataAt o.uniformBounds o.eta fg a
  have : IsGalois K Ω := { }
  have : IsGalois L Ω := IsGalois.tower_top_of_isGalois K L Ω
  have mapDomainEqDegree : ∀ s, algebraMap L Ω (algebraMap K L s) = algebraMap K Ω s := fun s => (IsScalarTower.algebraMap_apply K L Ω s).symm
  have subInProof_14 : ∀ j, IsAlgebraic (Algebra.adjoin ℚ (Set.range (algebraMap K Ω ∘ u₀))) (algebraMap K Ω (u₀ j)) := fun j =>
    isAlgebraic_algebraMap (⟨_, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : Algebra.adjoin ℚ (Set.range (algebraMap K Ω ∘ u₀)))
  have hL : ∀ z, z ∈ E ↔ IsAlgebraic (Algebra.adjoin ℚ (Set.range (algebraMap L Ω ∘ algebraMap K L ∘ u₀))) z := by
    rw [show algebraMap L Ω ∘ algebraMap K L ∘ u₀ = algebraMap K Ω ∘ u₀ from funext fun j => mapDomainEqDegree _]
    exact hEImpl
  obtain ⟨V, hV⟩ : ∃ V : Subring E, ∀ a, a ∈ V ↔ algebraMap E Ω a ∈ O ∧ algebraMap E Ω a ∈ (algebraMap L Ω).fieldRange :=
    ⟨(O.toSubring ⊓ (algebraMap L Ω).fieldRange.toSubring).comap (algebraMap E Ω), fun _ => Iff.rfl⟩
  have he : ∀ P, MvPolynomial.eval₂Hom ((E.val : E →+* Ω).comp V.subtype) (algebraMap K Ω ∘ w) P = MvPolynomial.aeval (algebraMap K Ω ∘ w) (MvPolynomial.map V.subtype P) := fun P =>
    (MvPolynomial.eval₂_map V.subtype (algebraMap K Ω ∘ w) (algebraMap E Ω) P).symm
  obtain ⟨θ, χ, c1, c2, c3Impl, ofNatCond, ofNatCond_2⟩ := CharZeroSubmoduleCondition.algebraMapMemEval E hL o.existsMvPolynomialTotalDegree f2 natDegreeBound (by rwa [Function.update_self]) (fun j => (hEImpl _).2 (by
    by_cases z : j = i₀
    · rw [z, Function.update_self]
      refine IsAlgebraic.of_pow e0 ?_
      rw [hρ]
      exact subInProof_14 i₀
    · rw [Function.update_of_ne fun y => z (Sum.inl_injective y), Function.comp_apply, mapDomainEqDegree]
      exact subInProof_14 j)) (fun j => by
    rw [Function.update_of_ne Sum.inr_ne_inl, Function.comp_apply, mapDomainEqDegree]
    rfl) hw G V hV _ he
  refine Or.inr ⟨q, algebraMap K Ω ∘ w, θ, V, χ, _, rfl, (CharZeroSubmoduleCondition.adjoinEqTop hw G).isTranscendenceBasis_iff_isAlgebraic.2 al, fun a => ((hV _).1 a.2).1,
    fun P => ⟨fun l α => ?_, CharZeroSubmoduleCondition.cardDistinct ((E.val : E →+* Ω).comp V.subtype) hw P⟩, hw, c1, c2, c3Impl, ofNatCond, fun s m => ?_, fun D h a => mvPolynomialIff (D.restrictScalars ℤ) h _ ((hV _).1 a.2).2 ((hV _).1 a.2).1⟩
  · have := G (MvPolynomial.map V.subtype P) (fun β => by rw [MvPolynomial.coeff_map]; exact ((hV _).1 (P.coeff β).2).1) ((congrArg O.valuation (he P)).symm.trans_lt l) α
    rw [MvPolynomial.coeff_map] at this
    exact this
  · have := ofNatCond_2 (algebraMap K L s) (by rwa [mapDomainEqDegree])
    rw [mapDomainEqDegree] at this
    exact this
end ProjectiveVarieties.B
