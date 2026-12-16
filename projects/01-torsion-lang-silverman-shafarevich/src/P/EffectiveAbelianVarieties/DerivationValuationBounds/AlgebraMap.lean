module
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.Tangent2
public import Mathlib.SetTheory.Cardinal.Subfield
public import Mathlib.FieldTheory.AlgebraicClosure

@[expose] public section

noncomputable section
open Arithmetic.AbelianHeights.RelativeForm Arithmetic.AbelianHeights.Dual NumberField IntermediateField Polynomial
open scoped NNReal
namespace Arithmetic.AbelianHeights.RelativeForm.DualSubfieldTheory

variable [Algebra AlgebraicClosureCarrier ℂ]

theorem algebraMapIdentity_64 (σ : ℂ ≃+* ℂ) (q : AlgebraicClosureCarrier) :
    ∃ q' : AlgebraicClosureCarrier, σ (algebraMap AlgebraicClosureCarrier ℂ q) = algebraMap AlgebraicClosureCarrier ℂ q' := by
  set f := algebraMap AlgebraicClosureCarrier ℂ
  have hq : IsIntegral ℚ q := (Algebra.IsAlgebraic.isAlgebraic q).isIntegral
  have hp0 : (minpoly ℚ q).map (algebraMap ℚ AlgebraicClosureCarrier) ≠ 0 :=
    Polynomial.map_ne_zero (minpoly.ne_zero hq)
  have oneLeExpExp : (((minpoly ℚ q).map (algebraMap ℚ AlgebraicClosureCarrier)).map f).IsRoot (σ (f q)) := by
    rw [Polynomial.IsRoot, Polynomial.map_map, Polynomial.eval_map]
    have h1 : f.comp (algebraMap ℚ AlgebraicClosureCarrier) = (σ : ℂ →+* ℂ).comp (f.comp (algebraMap ℚ AlgebraicClosureCarrier)) :=
      RingHom.ext_rat _ _
    have h2 := minpoly.aeval ℚ q
    rw [Polynomial.aeval_def] at h2
    rw [h1, show σ (f q) = (σ : ℂ →+* ℂ) (f q) from rfl, ← Polynomial.hom_eval₂,
      ← Polynomial.hom_eval₂, h2, map_zero, map_zero]
  obtain ⟨q', hq'⟩ := (IsAlgClosed.splits _).mem_range_of_isRoot hp0 oneLeExpExp
  exact ⟨q', hq'.symm⟩

theorem algebraMapInProof_27 {J : Type} (σ : ℂ ≃+* ℂ) {t : J → ℂ} {y : ℂ} (hy : MvPolynomialBoundedDegreeCondition_4 t y) :
    MvPolynomialBoundedDegreeCondition_4 (fun j => σ (t j)) (σ y) := by
  set K := IntermediateField.adjoin AlgebraicClosureCarrier (Set.range t)
  set K' := IntermediateField.adjoin AlgebraicClosureCarrier (Set.range fun j => σ (t j))
  have hmem : ∀ x : K, σ (x : ℂ) ∈ K' := by
    have hle : K.toSubfield ≤ K'.toSubfield.comap (σ : ℂ →+* ℂ) := by
      rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro s (⟨q, rfl⟩ | ⟨j, rfl⟩)
      · obtain ⟨q', hq'⟩ := algebraMapIdentity_64 σ q
        change σ (algebraMap AlgebraicClosureCarrier ℂ q) ∈ K'
        rw [hq']
        exact K'.algebraMap_mem q'
      · exact IntermediateField.subset_adjoin AlgebraicClosureCarrier _ ⟨j, rfl⟩
    intro x
    exact hle x.2
  let φ : K →+* K' := RingHom.codRestrict ((σ : ℂ →+* ℂ).comp (algebraMap K ℂ)) K' hmem
  obtain ⟨p, hp, hpy⟩ := hy
  refine ⟨p.map φ, (Polynomial.map_ne_zero_iff φ.injective).mpr hp, ?_⟩
  have hcomp : (algebraMap K' ℂ).comp φ = (σ : ℂ →+* ℂ).comp (algebraMap K ℂ) := rfl
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, show σ y = (σ : ℂ →+* ℂ) y from rfl,
    ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hpy, map_zero]

end Arithmetic.AbelianHeights.RelativeForm.DualSubfieldTheory
