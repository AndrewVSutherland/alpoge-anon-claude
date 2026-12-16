module
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.Tangent2

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.RelativeForm
open Arithmetic.AbelianHeights.Dual Arithmetic.AbelianHeights.SmoothPlaces
open scoped NNReal Cardinal

namespace SurjectiveDomRestrictOfIsAlgebraicTheory

theorem existsMvPolynomialRingHom (K : Type) [Field K] [Algebra K ℂ] [Countable K] (g : ℕ) :
    ∃ t : Fin g → ℂ, AlgebraicIndependent K t := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' K ℂ
  have : Infinite ι := by
    by_contra hfin
    have : Finite ι := not_infinite_iff_finite.mp hfin
    have : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range x)) ℂ := hx.isAlgebraic
    have hA : #(Algebra.adjoin K (Set.range x)) ≤ ℵ₀ := by
      rw [← Cardinal.mk_congr hx.1.aevalEquiv.toEquiv]
      refine MvPolynomial.cardinalMk_le_max.trans (max_le (max_le ?_ ?_) le_rfl)
      · exact Cardinal.mk_le_aleph0
      · exact Cardinal.mk_le_aleph0
    have hC := (Algebra.IsAlgebraic.cardinalMk_le_max (Algebra.adjoin K (Set.range x)) ℂ).trans
      (max_le hA le_rfl)
    exact not_countable_complex (Cardinal.mk_le_aleph0_iff.mp (by simpa using hC)).to_set
  let e : Fin g ↪ ι := Fin.valEmbedding.trans (Infinite.natEmbedding ι)
  exact ⟨x ∘ e, hx.1.comp e e.injective⟩

variable {F : Type} [Field F] [Algebra AlgebraicClosureCarrier F] [Algebra AlgebraicClosureCarrier ℂ] {g : ℕ}

theorem tIdentity_35 {T : Fin g → F} (hT : BijectiveOfRealCondition AlgebraicClosureCarrier T) {t : Fin g → ℂ}
    (ht : AlgebraicIndependent AlgebraicClosureCarrier t) : ∃ a : F →ₐ[AlgebraicClosureCarrier] ℂ, a ∘ T = t := by
  obtain ⟨hind, hfin⟩ := hT
  have : Algebra.IsAlgebraic (IntermediateField.adjoin AlgebraicClosureCarrier (Set.range T)) F := Algebra.IsAlgebraic.of_finite _ _
  let f : IntermediateField.adjoin AlgebraicClosureCarrier (Set.range T) →ₐ[AlgebraicClosureCarrier] ℂ := (IntermediateField.val _).comp
    (ht.aevalEquivField.toAlgHom.comp hind.aevalEquivField.symm.toAlgHom)
  obtain ⟨a, ha⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic
    (K := AlgebraicClosureCarrier) (L := IntermediateField.adjoin AlgebraicClosureCarrier (Set.range T)) (M := ℂ) (E := F) f
  refine ⟨a, funext fun i => ?_⟩
  have hTi : T i ∈ IntermediateField.adjoin AlgebraicClosureCarrier (Set.range T) :=
    IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)
  have hX : hind.aevalEquivField.symm ⟨T i, hTi⟩ =
      algebraMap (MvPolynomial (Fin g) AlgebraicClosureCarrier) (FractionRing (MvPolynomial (Fin g) AlgebraicClosureCarrier)) (MvPolynomial.X i) := by
    rw [AlgEquiv.symm_apply_eq]
    ext
    simp
  have := congrArg (fun φ => φ ⟨T i, hTi⟩) ha
  simp only [f, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hX] at this
  exact (by simpa using this :
    AlgHom.domRestrict (IntermediateField.adjoin AlgebraicClosureCarrier (Set.range T)) a ⟨T i, hTi⟩ = t i)

end SurjectiveDomRestrictOfIsAlgebraicTheory

theorem extendTIdentityMap : DualDualConditionExpansionData → ValuationCondition_22 → IntermediateFieldValuationCondition := by
  intro k extend _ F _ _ s v g T B w hT hB hw hLogBound_49
  obtain ⟨t, ht⟩ := SurjectiveDomRestrictOfIsAlgebraicTheory.existsMvPolynomialRingHom B g
  obtain ⟨a, ha⟩ := SurjectiveDomRestrictOfIsAlgebraicTheory.tIdentity_35 hT.frame.basis
    (ht.restrictScalars (algebraMap AlgebraicClosureCarrier B).injective)
  have hsep : Algebra.IsSeparable (IntermediateField.adjoin AlgebraicClosureCarrier (Set.range T)) F := by
    have := hT.frame.basis.2
    have : Algebra.IsAlgebraic (IntermediateField.adjoin AlgebraicClosureCarrier (Set.range T)) F :=
      Algebra.IsAlgebraic.of_finite _ _
    infer_instance
  have hdis : SmoothPlaces.LetIToAlgebraCondition a B.val := fun n x hx =>
    k.hcoeffHderivFreeRing_2 AlgebraicClosureCarrier F B ℂ a g T hsep (ha ▸ ht) n x hx
  obtain ⟨Φ, _, _, i₁, i₂, hprodImpl⟩ := (k.hcoeffHderivFreeRing F B).1 g T hT.frame.basis
  obtain ⟨l, hl₁, hl₂⟩ := ((k.hcoeffHderivFreeRing F B).2 ℂ a B.val).2.2 Φ i₁ i₂ hprodImpl hdis
  have hu : AlgebraMapCondition_9 s (filterInProof_3 w B.val) := ⟨fun c => by simpa using hw c, fun y => hLogBound_49 y y.2⟩
  obtain ⟨w₀, -, hw₁, hw₂, -⟩ := k.freeRingHruleMatrix F B Φ i₁ i₂ s g v (filterInProof_3 w B.val) hprodImpl ⟨T, hT⟩ hu
  obtain ⟨w', hw'⟩ := extend Φ (l : Φ →+* ℂ) w₀
  refine ⟨a, w', ha ▸ ht, fun y => ?_, fun y hy => ?_⟩
  · rw [← hl₁, ← hw₁]
    exact hw' (i₁ y)
  · have h := hw' (i₂ ⟨y, hy⟩)
    have h₂ := congrArg (fun u : Valuation B ℝ≥0 => u ⟨y, hy⟩) hw₂
    simp only [AlgHom.coe_toRingHom] at h h₂
    rw [← AlgHom.comp_apply, hl₂] at h
    exact h.trans h₂

end Arithmetic.AbelianHeights.RelativeForm
