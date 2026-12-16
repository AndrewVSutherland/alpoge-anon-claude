module
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.Tangent2

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.RelativeForm.DualAdjoinLeIffTheory
open Arithmetic.AbelianHeights.Neron Arithmetic.AbelianHeights.Dual Arithmetic.AbelianHeights.SmoothPlaces NumberField Polynomial IntermediateField
open scoped NNReal ENNReal
variable [Algebra AlgebraicClosureCarrier ℂ]

def intermediateFieldInProof_61 {J : Type} (t : J → ℂ) : IntermediateField AlgebraicClosureCarrier ℂ :=
  (algebraicClosure (adjoin AlgebraicClosureCarrier (Set.range t)) ℂ).restrictScalars AlgebraicClosureCarrier

theorem intermediateFieldIff_4 {J : Type} {t : J → ℂ} {z : ℂ} : z ∈ intermediateFieldInProof_61 t ↔ MvPolynomialBoundedDegreeCondition_4 t z :=
  mem_algebraicClosure_iff

def subfieldInProof_103 (B : IntermediateField AlgebraicClosureCarrier ℂ) {J : Type} (t : J → ℂ) : Subfield ℂ :=
  (algebraicClosure (adjoin B (Set.range t)) ℂ).toSubfield

theorem subfieldIffIsAlgebraic {B : IntermediateField AlgebraicClosureCarrier ℂ} {J : Type} {t : J → ℂ} {z : ℂ} :
    z ∈ subfieldInProof_103 B t ↔ IsAlgebraic (adjoin B (Set.range t)) z :=
  mem_algebraicClosure_iff

theorem zMemSubfield_2 {B : IntermediateField AlgebraicClosureCarrier ℂ} {J : Type} (t : J → ℂ) {z : ℂ} (hz : z ∈ B) :
    z ∈ subfieldInProof_103 B t :=
  subfieldIffIsAlgebraic.mpr ((isAlgebraic_algebraMap (⟨z, hz⟩ : B)).tower_top (adjoin B (Set.range t)))

theorem zMemSubfield (B : IntermediateField AlgebraicClosureCarrier ℂ) {J : Type} {t : J → ℂ} {z : ℂ}
    (hz : MvPolynomialBoundedDegreeCondition_4 t z) : z ∈ subfieldInProof_103 B t := by
  rw [subfieldIffIsAlgebraic]
  have hle : (adjoin AlgebraicClosureCarrier (Set.range t)).toSubfield ≤ (adjoin B (Set.range t)).toSubfield := fun x hx =>
    (adjoin_le_iff.mpr fun y hy => subset_adjoin B _ hy :
      adjoin AlgebraicClosureCarrier (Set.range t) ≤ (adjoin B (Set.range t)).restrictScalars AlgebraicClosureCarrier) hx
  let : Algebra (adjoin AlgebraicClosureCarrier (Set.range t)) (adjoin B (Set.range t)) :=
    (Subfield.inclusion hle).toAlgebra
  have : IsScalarTower (adjoin AlgebraicClosureCarrier (Set.range t)) (adjoin B (Set.range t)) ℂ :=
    .of_algebraMap_eq fun _ => rfl
  exact IsAlgebraic.tower_top (adjoin B (Set.range t)) (K := adjoin AlgebraicClosureCarrier (Set.range t)) hz

theorem countableIntermediateField_2 {J : Type} [Finite J] (t : J → ℂ) : Countable (adjoin AlgebraicClosureCarrier (Set.range t)) := by
  have hQ : Cardinal.mk AlgebraicClosureCarrier ≤ Cardinal.aleph0 :=
    (Algebra.IsAlgebraic.cardinalMk_le_max ℚ AlgebraicClosureCarrier).trans (by simp)
  have hs : Cardinal.mk (Set.range t) ≤ Cardinal.aleph0 :=
    Cardinal.mk_le_aleph0_iff.mpr (Set.finite_range t).countable.to_subtype
  exact Cardinal.mk_le_aleph0_iff.mp ((cardinalMk_adjoin_le AlgebraicClosureCarrier (Set.range t)).trans
    (max_le (max_le hQ hs) le_rfl))

theorem countableSubfield_4 (B : IntermediateField AlgebraicClosureCarrier ℂ) [Countable B] {J : Type} [Finite J] (t : J → ℂ) :
    Countable (subfieldInProof_103 B t) := by
  have hB : Cardinal.mk B ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  have hs : Cardinal.mk (Set.range t) ≤ Cardinal.aleph0 :=
    Cardinal.mk_le_aleph0_iff.mpr (Set.finite_range t).countable.to_subtype
  have hK : Cardinal.mk (adjoin B (Set.range t)) ≤ Cardinal.aleph0 :=
    (cardinalMk_adjoin_le B (Set.range t)).trans (max_le (max_le hB hs) le_rfl)
  have : Module.IsTorsionFree (adjoin B (Set.range t)) (algebraicClosure (adjoin B (Set.range t)) ℂ) :=
    DivisionSemiring.to_moduleIsTorsionFree
  have hL := Algebra.IsAlgebraic.cardinalMk_le_max (adjoin B (Set.range t))
    (algebraicClosure (adjoin B (Set.range t)) ℂ)
  exact Cardinal.mk_le_aleph0_iff.mp (hL.trans (max_le hK le_rfl))

theorem algebraicIndependentElim_5 {I J : Type} {u : I → ℂ} {t : J → ℂ} (hu : AlgebraicIndependent AlgebraicClosureCarrier u)
    (B : IntermediateField AlgebraicClosureCarrier ℂ) (huB : ∀ i, u i ∈ B) (ht : AlgebraicIndependent B t) :
    AlgebraicIndependent AlgebraicClosureCarrier (Sum.elim u t) := by
  have hsub : Set.range u ⊆ Set.range (algebraMap B ℂ) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨u i, huB i⟩, rfl⟩
  have h := hu.sumElim_of_tower hsub ht
  convert h.comp Sum.swap Sum.swap_leftInverse.injective using 1
  ext (i | j) <;> rfl

end Arithmetic.AbelianHeights.RelativeForm.DualAdjoinLeIffTheory
