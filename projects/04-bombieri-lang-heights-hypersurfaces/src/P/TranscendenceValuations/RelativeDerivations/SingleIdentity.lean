import P.TranscendenceValuations.RelativeDerivations.AddSubmonoidTotalDegreeCondition
import P.TranscendenceValuations.TaylorEmbeddings.OfVectorSpaceAlgebraicIndependentIffInjectiveAeval

set_option autoImplicit false
noncomputable section
namespace UniformPoints.ValuationLeOneIffPowLePowLeftTheory.V
open DynamicalSetting (AlgebraicClosureCarrier)
open UniformBounds
theorem singleIdentity_5 (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (rel : UniformBounds.MvPolynomialCardCondition) : UniformPoints.V.UniformBoundsSubringCondition := by
  intro wp F _ _ Q submoduleZMod_2 hQ Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D permInProof_13 tb isHomogeneousIdentity aMemIntermediateField gt
  obtain ⟨σ, _, s, hs⟩ := UniformBounds.StopLinTheory.existsIsTranscendenceBasis submoduleZMod_2
  letI := Fintype.ofFinite σ
  letI := Classical.decEq σ
  letI : Algebra AlgebraicClosureCarrier Ω := ((algebraMap F Ω).comp (algebraMap AlgebraicClosureCarrier F)).toAlgebra
  letI : Algebra AlgebraicClosureCarrier R := ((algebraMap F R).comp (algebraMap AlgebraicClosureCarrier F)).toAlgebra
  haveI : IsScalarTower AlgebraicClosureCarrier F Ω := .of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower AlgebraicClosureCarrier Ω R := .of_algebraMap_eq fun c => IsScalarTower.algebraMap_apply F Ω R _
  obtain ⟨m, m0, l, r, ψ, bi, h1, h2⟩ := wp Ω R (σ ⊕ τ) κ (Sum.elim (algebraMap F Ω ∘ s) t) y D (IntermediateFieldCharZeroCondition.trans submoduleZMod_2 permInProof_13) (isTranscendenceBasisElim hs tb) isHomogeneousIdentity aMemIntermediateField gt
  have countableAlgebraicNumbers : Fintype.card σ ≤ Q := by
    rw [← hs.cardinalMk_eq_trdeg, Cardinal.mk_fintype] at hQ
    exact_mod_cast hQ
  refine ⟨m, m0, l, r, ψ, bi, h1, fun Λ _ _ => (h2 Λ).imp fun a h => ⟨h.1, fun L _ _ _ _ ι finrankEqSubmodule D' f' O o => ?_⟩⟩
  letI : Algebra AlgebraicClosureCarrier L := ((algebraMap F L).comp (algebraMap AlgebraicClosureCarrier F)).toAlgebra
  haveI : IsScalarTower AlgebraicClosureCarrier F L := .of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower AlgebraicClosureCarrier Ω L := .of_algebraMap_eq fun c => IsScalarTower.algebraMap_apply F Ω L _
  have g := h.2 L ι finrankEqSubmodule
  have tendstoGtAtTop_2 : IsTranscendenceBasis AlgebraicClosureCarrier (Z (Sum.elim (algebraMap F Ω ∘ s) t) y ι) := by
    have := (isTranscendenceBasisElim hs f'.tb).comp_equiv (Equiv.sumAssoc σ τ ((Λ × Fin r) × κ))
    convert this using 1
    ext ((i | i) | i)
    · exact (IsScalarTower.algebraMap_apply F Ω L _).symm
    · rfl
    · rfl
  obtain ⟨⟨D₁, f₁, -⟩, -⟩ := vEqZero AlgebraicClosureCarrier L (IntermediateFieldCharZeroCondition.trans submoduleZMod_2 f'.fg) _ _ tendstoGtAtTop_2
  let e : τ ⊕ (Λ × Fin r) × κ ↪ (σ ⊕ τ) ⊕ (Λ × Fin r) × κ := Function.Embedding.inr.sumMap (Function.Embedding.refl _)
  have ez : Z (Sum.elim (algebraMap F Ω ∘ s) t) y ι ∘ e = Z t y ι := by ext (i | i) <;> rfl
  refine ((rel AlgebraicClosureCarrier F L _ _ _ D₁ D' e f₁ (by rw [ez]; exact f') ?_).2 O o _ _ _).1 ((g D₁ f₁ O o.transitionMapImpl).mono ((pow_le_pow_left' (heightLogHeight (oneBound_2 _ _) fun i => ?_) _).trans
    (pow_le_pow_right' (oneBound_2 _ _) (Nat.mul_le_mul_right _ (by rw [Fintype.card_sum]; omega)))))
  swap
  · show O.valuation (algebraMap Ω L (Sum.elim (algebraMap F Ω ∘ s) t ((Fintype.equivFin _).symm i))) ≤ _
    rcases (Fintype.equivFin (σ ⊕ τ)).symm i with j | j
    · exact ((O.valuation_le_one_iff _).2 (IsScalarTower.algebraMap_apply F Ω L (s j) ▸ o.2 _)).trans (oneBound_2 _ _)
    · simpa using heightBound (algebraMap Ω L ∘ UniformPoints.V.instMulIdentityCard t) O (Fintype.equivFin τ j)
  rintro ((i | i) | i) hi
  · exact ⟨s i, IsScalarTower.algebraMap_apply F Ω L _⟩
  · exact (hi ⟨.inl i, rfl⟩).elim
  · exact (hi ⟨.inr i, rfl⟩).elim
end UniformPoints.ValuationLeOneIffPowLePowLeftTheory.V
