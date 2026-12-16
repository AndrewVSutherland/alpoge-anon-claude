module

public import P.EffectiveLogDerivatives.TangentVectorBounds.ArithmeticVariantsCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.LogDerivativeLemmas.Field.MatrixTranslateIsSymmPhaseCases
open MvPolynomial Module
open Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field
open Fintype (card)

namespace HzeroFieldRangeValTheory

variable {ι K : Type} [Field K] [CharZero K]

def restrictImpl (w : ι → K) (l : ι) : gen w :=
  ⟨w l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩

theorem algebraMapEqW (w : ι → K) : algebraMap (gen w) K ∘ restrictImpl w = w := rfl

theorem genEqTop_2 (w : ι → K) : gen (restrictImpl w) = ⊤ := by
  apply IntermediateField.map_injective (gen w).val
  rw [IntermediateField.adjoin_map, ← Set.range_comp, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]
  rfl

theorem intermediateFieldGen [Fintype ι] (w : ι → K) : (⊤ : IntermediateField ℚ (gen w)).FG := by
  classical
  refine ⟨Finset.univ.image (restrictImpl w), ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  exact genEqTop_2 w

omit [CharZero K] in
theorem mvPolynomialIdentity_7 {L : Type} [Field L] (f : L →+* K) (x : ι → L) (p : MvPolynomial ι ℤ) :
    f (aeval x p) = aeval (f ∘ x) p := by
  rw [MvPolynomial.map_aeval, aeval_def, coe_eval₂Hom]
  congr 1
  exact RingHom.ext_int _ _

end HzeroFieldRangeValTheory

open HzeroFieldRangeValTheory in
theorem htHzero : CharZeroMvPolynomialCondition_50 := by
  intro hTU hTB σ ν K _ _ _ _ _ _ ρ x' v' ht' hind
  have hzero' := ht'.1
  have hdet' := ht'.2.1
  set ι : gen x' →+* K := algebraMap (gen x') K
  have hinj : Function.Injective ι := ι.injective
  set x₀ := restrictImpl x'
  have hcomp : ι ∘ x₀ = x' := algebraMapEqW x'
  have logHeightLeFinrank : ∀ p : MvPolynomial (σ ⊕ ν) ℤ, ι (aeval x₀ p) = aeval x' p := fun p => by
    rw [mvPolynomialIdentity_7, hcomp]
  have hzeroImpl : ∀ i, aeval x₀ (ρ i) = 0 := fun i => hinj (by rw [logHeightLeFinrank, hzero', map_zero])
  have hdetImpl : (Matrix.of fun i j => aeval x₀ (pderiv (.inr j) (ρ i))).det ≠ 0 := by
    intro h
    apply hdet'
    have := congrArg ι h
    rw [RingHom.map_det, map_zero] at this
    rw [← this]
    congr 1
    ext i j
    simp [logHeightLeFinrank]
  have hAlgebraicIndependentIdentity_5 : AlgebraicIndependent ℚ (x₀ ∘ .inl) :=
    AlgebraicIndependent.of_comp (gen x').val (by exact hind)
  obtain ⟨aevalEqPolynomial, hderImpl⟩ := hTB σ ν (gen x') ρ x₀ (genEqTop_2 x') hzeroImpl hdetImpl hAlgebraicIndependentIdentity_5
  have hvImpl : (fun s l => ι (aevalEqPolynomial s (x₀ l))) = v' := by
    refine hTU σ ν K ρ x' _ v' ?_ ht'
    · obtain ⟨-, -, hδ, hsum⟩ := hderImpl
      refine ⟨hzero', hdet', fun s t => ?_, fun s i => ?_⟩
      · have h := hδ s t
        simp only at h ⊢
        rw [h]
        split_ifs <;> simp
      · have := congrArg ι (hsum s i)
        rw [map_zero, map_sum] at this
        rw [← this]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul, logHeightLeFinrank]
  refine ⟨gen x', inferInstance, inferInstance, ι, aevalEqPolynomial.reindex (Fintype.equivFin σ), x₀,
    (Fintype.equivFin σ).symm, intermediateFieldGen x', hcomp, fun I => ?_⟩
  rw [matrixDet_2, RingHom.map_det, matrixDet_3, ← Matrix.det_submatrix_equiv_self (Fintype.equivFin σ).symm]
  congr 1
  ext a i
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply,
    Basis.reindex_apply, Function.comp_apply, map_div₀]
  rw [← hvImpl]
  rfl

end Arithmetic.Variants.LogDerivativeLemmas.Field.MatrixTranslateIsSymmPhaseCases
