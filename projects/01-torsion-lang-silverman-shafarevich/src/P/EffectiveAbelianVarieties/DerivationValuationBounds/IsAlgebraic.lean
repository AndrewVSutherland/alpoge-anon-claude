module
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.Tangent2
public import Mathlib.SetTheory.Cardinal.Subfield
public import Mathlib.FieldTheory.AlgebraicClosure

@[expose] public section

noncomputable section
open Arithmetic.AbelianHeights.RelativeForm Arithmetic.AbelianHeights.Dual NumberField IntermediateField Polynomial
open scoped NNReal
namespace Arithmetic.AbelianHeights.RelativeForm.DualSubfieldTheory

private theorem isAlgebraicInProof_56 {R S : Type*} [CommRing R] [CommRing S] [Algebra R ℂ]
    [Algebra S ℂ] (f : R →+* S) (hf : Function.Injective f)
    (hc : (algebraMap S ℂ).comp f = algebraMap R ℂ) {y : ℂ}
    (hy : IsAlgebraic R y) : IsAlgebraic S y := by
  obtain ⟨p, hp, hpy⟩ := hy
  refine ⟨p.map f, (Polynomial.map_ne_zero_iff hf).mpr hp, ?_⟩
  rw [aeval_def, eval₂_map, hc]
  exact hpy

variable [Algebra AlgebraicClosureCarrier ℂ]

theorem adjoinRange_4 {J : Type} {t : J → ℂ} {y : ℂ} (h : y ∈ adjoin AlgebraicClosureCarrier (Set.range t)) :
    MvPolynomialBoundedDegreeCondition_4 t y :=
  isAlgebraic_algebraMap (R := adjoin AlgebraicClosureCarrier (Set.range t)) (⟨y, h⟩ : adjoin AlgebraicClosureCarrier (Set.range t))

theorem adjoinRange_10 {I J : Type} {v : I → ℂ} {t : J → ℂ} {y : ℂ}
    (h : ∀ i, v i ∈ adjoin AlgebraicClosureCarrier (Set.range t)) (hy : MvPolynomialBoundedDegreeCondition_4 v y) : MvPolynomialBoundedDegreeCondition_4 t y := by
  have hle : adjoin AlgebraicClosureCarrier (Set.range v) ≤ adjoin AlgebraicClosureCarrier (Set.range t) :=
    adjoin_le_iff.mpr (Set.range_subset_iff.mpr h)
  exact isAlgebraicInProof_56 (IntermediateField.inclusion hle).toRingHom
    (IntermediateField.inclusion hle).toRingHom.injective (RingHom.ext fun _ => rfl) hy

theorem subfieldClosure_2 {J : Type} {t : J → ℂ} {S : Set ℂ} (hS : ∀ y ∈ S, MvPolynomialBoundedDegreeCondition_4 t y) :
    ∀ y ∈ Subfield.closure S, MvPolynomialBoundedDegreeCondition_4 t y := by
  intro y hy
  have hle : Subfield.closure S ≤ (algebraicClosure (adjoin AlgebraicClosureCarrier (Set.range t)) ℂ).toSubfield :=
    Subfield.closure_le.mpr fun z hz => mem_algebraicClosure_iff.mpr (hS z hz)
  exact mem_algebraicClosure_iff.mp (hle hy)

theorem adjoinRange_7 {G : ℕ} {u : Fin G → ℂ} {Φ : (MvPolynomial (Fin G) AlgebraicClosureCarrier)[X]}
    (hΦ : Φ.Monic) {y : ℂ}
    (hy : Φ.eval₂ (MvPolynomial.aeval u).toRingHom y = 0) : MvPolynomialBoundedDegreeCondition_4 u y := by
  set A := adjoin AlgebraicClosureCarrier (Set.range u)
  let φ : MvPolynomial (Fin G) AlgebraicClosureCarrier →+* A :=
    (MvPolynomial.aeval fun i => (⟨u i, subset_adjoin _ _ ⟨i, rfl⟩⟩ : A)).toRingHom
  have hc : (algebraMap A ℂ).comp φ = (MvPolynomial.aeval u).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [φ]
    · intro i
      simp [φ]
  refine ⟨Φ.map φ, (hΦ.map φ).ne_zero, ?_⟩
  rw [aeval_def, eval₂_map, hc]
  exact hy

private theorem adjoinLeAlgebraicClosure {J : Type} {T : J → ℂ} {E : Subfield ℂ}
    (hT : ∀ j, T j ∈ E) :
    (adjoin AlgebraicClosureCarrier (Set.range T)).toSubfield ≤ (algebraicClosure E ℂ).toSubfield := by
  rw [adjoin_toSubfield, Subfield.closure_le]
  rintro z (⟨a, rfl⟩ | ⟨j, rfl⟩)
  · rw [SetLike.mem_coe, IntermediateField.mem_toSubfield, mem_algebraicClosure_iff]
    obtain ⟨p, hp, hpa⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a
    have hq : IsAlgebraic ℚ (algebraMap AlgebraicClosureCarrier ℂ a) := by
      refine ⟨p, hp, ?_⟩
      rw [aeval_def,
        ← RingHom.ext_rat ((algebraMap AlgebraicClosureCarrier ℂ).comp (algebraMap ℚ AlgebraicClosureCarrier)) (algebraMap ℚ ℂ),
        ← hom_eval₂, ← aeval_def, hpa, map_zero]
    exact isAlgebraicInProof_56 (algebraMap ℚ E) (algebraMap ℚ E).injective
      (RingHom.ext_rat _ _) hq
  · rw [SetLike.mem_coe, IntermediateField.mem_toSubfield, mem_algebraicClosure_iff]
    exact isAlgebraic_algebraMap (R := E) (⟨T j, hT j⟩ : E)

theorem isAlgebraicInProof_42 {J : Type} {T : J → ℂ} {E : Subfield ℂ} (hT : ∀ j, T j ∈ E) {y : ℂ}
    (hy : MvPolynomialBoundedDegreeCondition_4 T y) : IsAlgebraic E y := by
  have hle := adjoinLeAlgebraicClosure hT
  let f : adjoin AlgebraicClosureCarrier (Set.range T) →+* algebraicClosure E ℂ :=
    { toFun := fun x => ⟨x.1, hle x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hC : IsAlgebraic (algebraicClosure E ℂ) y :=
    isAlgebraicInProof_56 f f.injective (RingHom.ext fun _ => rfl) hy
  exact hC.restrictScalars E

end Arithmetic.AbelianHeights.RelativeForm.DualSubfieldTheory
