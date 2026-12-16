import P.TranscendenceValuations.ResidueMaps.TransitionMap
import P.TranscendenceValuations.TaylorEmbeddings.OfVectorSpaceAlgebraicIndependentIffInjectiveAeval

set_option autoImplicit false
noncomputable section
namespace UniformBounds.CeilDivEqAddPredDivValRevTheory
open DynamicalSetting (AlgebraicClosureCarrier)
theorem uniformBounds_79 (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (rel : UniformBounds.MvPolynomialCardCondition) : UniformBounds.SubmoduleConditionValuationSubring := by
  intro wp F _ _ submoduleZMod_2 Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D permInProof_13 tb isHomogeneousIdentity aMemIntermediateField gt
  obtain ⟨σ, _, s, hs⟩ := UniformBounds.StopLinTheory.existsIsTranscendenceBasis submoduleZMod_2
  letI := Fintype.ofFinite σ
  letI := Classical.decEq σ
  letI : Algebra AlgebraicClosureCarrier Ω := ((algebraMap F Ω).comp (algebraMap AlgebraicClosureCarrier F)).toAlgebra
  letI : Algebra AlgebraicClosureCarrier R := ((algebraMap F R).comp (algebraMap AlgebraicClosureCarrier F)).toAlgebra
  haveI : IsScalarTower AlgebraicClosureCarrier F Ω := .of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower AlgebraicClosureCarrier Ω R := .of_algebraMap_eq fun c => IsScalarTower.algebraMap_apply F Ω R _
  obtain ⟨m, m0, c, l, r, b, ψ, h1, h2⟩ := wp Ω R (σ ⊕ τ) κ (Sum.elim (algebraMap F Ω ∘ s) t) y D (IntermediateFieldCharZeroCondition.trans submoduleZMod_2 permInProof_13) (isTranscendenceBasisElim hs tb) isHomogeneousIdentity aMemIntermediateField gt
  refine ⟨m, m0, c, l, r, b, ψ, h1, fun n L _ _ _ _ ι finrankEqSubmodule => ?_⟩
  letI : Algebra AlgebraicClosureCarrier L := ((algebraMap F L).comp (algebraMap AlgebraicClosureCarrier F)).toAlgebra
  haveI : IsScalarTower AlgebraicClosureCarrier F L := .of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower AlgebraicClosureCarrier Ω L := .of_algebraMap_eq fun c => IsScalarTower.algebraMap_apply F Ω L _
  obtain ⟨a, g, ne⟩ := h2 n L ι finrankEqSubmodule
  refine ⟨a, fun D' f' O o => ?_, ne⟩
  have tendstoGtAtTop_2 : IsTranscendenceBasis AlgebraicClosureCarrier (Z (Sum.elim (algebraMap F Ω ∘ s) t) y ι) := by
    have := (isTranscendenceBasisElim hs f'.tb).comp_equiv (Equiv.sumAssoc σ τ (Fin n × κ))
    convert this using 1
    ext ((i | i) | i)
    · exact (IsScalarTower.algebraMap_apply F Ω L _).symm
    · rfl
    · rfl
  obtain ⟨⟨D₁, f₁, -⟩, -⟩ := vEqZero AlgebraicClosureCarrier L (IntermediateFieldCharZeroCondition.trans submoduleZMod_2 f'.fg) _ _ tendstoGtAtTop_2
  let e : τ ⊕ Fin n × κ ↪ (σ ⊕ τ) ⊕ Fin n × κ := Function.Embedding.inr.sumMap (Function.Embedding.refl _)
  have ez : Z (Sum.elim (algebraMap F Ω ∘ s) t) y ι ∘ e = Z t y ι := by ext (i | i) <;> rfl
  refine ((rel AlgebraicClosureCarrier F L _ _ _ D₁ D' e f₁ (by rw [ez]; exact f') ?_).2 O o _ _ _).1 (g D₁ f₁ O o.transitionMapImpl)
  rintro ((i | i) | i) hi
  · exact ⟨s i, IsScalarTower.algebraMap_apply F Ω L _⟩
  · exact (hi ⟨.inl i, rfl⟩).elim
  · exact (hi ⟨.inr i, rfl⟩).elim
end UniformBounds.CeilDivEqAddPredDivValRevTheory
