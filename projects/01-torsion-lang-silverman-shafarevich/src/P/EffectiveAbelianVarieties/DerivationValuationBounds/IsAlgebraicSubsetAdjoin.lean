module
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.Tangent2

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.RelativeForm.DualAdjoinLeIffTheory
open Arithmetic.AbelianHeights.Neron Arithmetic.AbelianHeights.Dual Arithmetic.AbelianHeights.SmoothPlaces NumberField Polynomial IntermediateField
open scoped NNReal ENNReal
variable [Algebra AlgebraicClosureCarrier ℂ]

omit [Algebra AlgebraicClosureCarrier ℂ] in
theorem isAlgebraicInProof_129 {L F : Type} [Field L] [Field F] [Algebra L F] [Algebra L ℂ] {ι : Type}
    (x : ι → F) (χ : F →ₐ[L] ℂ) (M : IntermediateField L ℂ) (hM : ∀ i, χ (x i) ∈ M) {y : F}
    (hy : IsAlgebraic (adjoin L (Set.range x)) y) : IsAlgebraic M (χ y) := by
  have hle : (adjoin L (Set.range x)).map χ ≤ M := by
    rw [adjoin_map, adjoin_le_iff]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact hM i
  let f : adjoin L (Set.range x) →+* M :=
    (χ.toRingHom.comp (algebraMap (adjoin L (Set.range x)) F)).codRestrict M
      fun e => hle ((map_mem_map _ χ).mpr e.2)
  exact hy.ringHom_of_comp_eq f χ f.injective (by ext e; rfl)

theorem algebraicIndependent_20 {K : GroundImpl} {F : Type} [Field F] [Algebra K F] {g : ℕ} {x : Fin g → F} (hx : BijectiveOfRealCondition K x)
    (χ : F →+* ℂ) (hχ : χ.comp (algebraMap K F) = algebraMapIdentity K) :
    AlgebraicIndependent AlgebraicClosureCarrier (χ ∘ x) ∧ ∀ y, MvPolynomialBoundedDegreeCondition_4 (χ ∘ x) (χ y) := by
  let commutesRingHom_2 : F →ₐ[K] ℂ := { χ with commutes' := fun k => RingHom.congr_fun hχ k }
  refine ⟨(hx.1.map' (f := commutesRingHom_2) χ.injective).extendScalars AlgebraicClosureCarrier, fun y => ?_⟩
  have := hx.2
  exact isAlgebraicInProof_129 x commutesRingHom_2 ((adjoin AlgebraicClosureCarrier (Set.range (χ ∘ x))).restrictScalars K)
    (fun i => subset_adjoin AlgebraicClosureCarrier _ (Set.mem_range_self i)) (Algebra.IsAlgebraic.isAlgebraic y)

theorem isAlgebraicSubsetAdjoin {F : Type} [Field F] [Algebra AlgebraicClosureCarrier F] {g : ℕ} {T : Fin g → F} (hT : BijectiveOfRealCondition AlgebraicClosureCarrier T)
    (a : F →ₐ[AlgebraicClosureCarrier] ℂ) (y : F) : MvPolynomialBoundedDegreeCondition_4 (a ∘ T) (a y) := by
  have := hT.2
  exact isAlgebraicInProof_129 T a _ (fun i => subset_adjoin AlgebraicClosureCarrier _ (Set.mem_range_self i))
    (Algebra.IsAlgebraic.isAlgebraic y)

end Arithmetic.AbelianHeights.RelativeForm.DualAdjoinLeIffTheory
