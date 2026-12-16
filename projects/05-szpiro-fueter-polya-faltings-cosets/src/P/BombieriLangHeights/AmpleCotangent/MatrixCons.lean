module
public import P.BombieriLangHeights.AmpleCotangent.LogCondition
public import P.BombieriLangHeights.AmpleCotangent.MatrixConsPush

@[expose] public section

noncomputable section

namespace Arithmetic.TangentFormHeights.NumberFieldMvPolynomialCondition_3

open MvPolynomial Module AmpleCotangent.HomogeneousSubmoduleIsHomogeneousTheory

namespace MvPolynomialIsHomogeneousCondition_42

theorem aevalNeZero_2 {K : Type} [Field K] {κ : Type} [Fintype κ] {m : ℕ} (w : Fin m → κ → K)
    (hw : LinearIndependent K w) : ∃ I : Fin m → κ, (Matrix.of fun j i => w j (I i)).det ≠ 0 := by
  classical
  set A : Matrix (Fin m) κ K := Matrix.of w
  obtain ⟨s, a, -, hspanImpl, hli⟩ := exists_linearIndependent' K A.col
  have hrank : finrank K (Submodule.span K (Set.range A.col)) = m := by
    rw [← Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_row]
    exact (finrank_span_eq_card hw).trans (Fintype.card_fin m)
  have : Finite s := hli.finite
  let : Fintype s := Fintype.ofFinite s
  have hcard : Fintype.card s = m := by
    rw [← finrank_span_eq_card hli, hspanImpl, hrank]
  let σ : Fin m ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ σ, ?_⟩
  have hcols : LinearIndependent K (Matrix.of fun j i => w j ((a ∘ σ) i)).col :=
    hli.comp σ σ.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_cols_iff_isUnit.mp hcols)).ne_zero

end MvPolynomialIsHomogeneousCondition_42

theorem matrixCons_7 : MvPolynomialIsHomogeneousCondition_42 := by
  intro K _ κ _ q z y
  refine ⟨fun p => mvPolynomialIsHomogeneous_20 z y p, fun hind j => ?_⟩
  obtain ⟨I, hI⟩ := MvPolynomialIsHomogeneousCondition_42.aevalNeZero_2 _ hind
  set A : Matrix (Fin (q + 1)) (Fin (q + 1)) K :=
    Matrix.of fun a b => (Fin.cons z y : Fin (q + 1) → κ → K) a (I b)
  have hdetImpl : A.det ≠ 0 := hI
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra h
    push Not at h
    exact hdetImpl (Matrix.det_eq_zero_of_row_eq_zero 0 fun b => by simp [A, h])
  rw [mvPolynomialEqSucc z y I A⁻¹ (Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdetImpl)) hi j]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

end Arithmetic.TangentFormHeights.NumberFieldMvPolynomialCondition_3
