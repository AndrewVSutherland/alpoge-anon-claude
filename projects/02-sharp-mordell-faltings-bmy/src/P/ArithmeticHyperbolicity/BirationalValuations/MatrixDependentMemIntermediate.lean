import P.ArithmeticHyperbolicity.SpecializationHeights.ArithmeticCondition
import Mathlib.RingTheory.Derivation.MapCoeffs

noncomputable section

open MvPolynomial Arithmetic.V Arithmetic.V.SchemeSetting

namespace Arithmetic.BombieriLang.IsSomeDetEqZeroOfColumnEqZeroTheory

section ChartVanishingPolynomial

open Polynomial

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem intermediateFieldMembership (D : Derivation k K K) {S : Set K}
    (hS : ∀ s ∈ S, D s ∈ IntermediateField.adjoin k S) {x : K}
    (hx : x ∈ IntermediateField.adjoin k S) : D x ∈ IntermediateField.adjoin k S := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap c => rw [Derivation.map_algebraMap]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | inv x hx ih =>
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hx) 2)) ih
  | mul x y hx hy ihx ihy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx ihy) (mul_mem hy ihx)

theorem aevalMemAdjoin {F E : IntermediateField k K} (hFE : F ≤ E) {y : K} (hy : y ∈ E) (P : F[X]) :
    aeval y P ∈ E := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add]; exact add_mem hP hQ
  | monomial n c => rw [Polynomial.aeval_monomial]; exact mul_mem (hFE c.2) (pow_mem hy n)

theorem polynomialModuleMemE (D : Derivation k K K) {F E : IntermediateField k K}
    (hF : ∀ x ∈ F, D x ∈ E) {y : K} (hy : y ∈ E) (P : F[X]) :
    PolynomialModule.eval y
      (PolynomialModule.map K LinearMap.id ((D.compAlgebraMap F).mapCoeffs P)) ∈ E := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add]; exact add_mem hP hQ
  | monomial n c =>
    rw [Derivation.mapCoeffs_monomial, PolynomialModule.map_single, PolynomialModule.eval_single,
      LinearMap.id_apply, smul_eq_mul, Derivation.compAlgebraMap_apply]
    exact mul_mem (pow_mem hy n) (hF _ c.2)

theorem lMembership_3 [CharZero K] (D : Derivation k K K) {F E : IntermediateField k K}
    (hFE : F ≤ E) (hF : ∀ x ∈ F, D x ∈ E) {y : K} (hy : y ∈ E) (halImpl : IsAlgebraic F y) :
    D y ∈ E := by
  have hP : aeval y (minpoly F y) = 0 := minpoly.aeval F y
  have hNeInProof := ((minpoly.irreducible halImpl.isIntegral).separable).aeval_derivative_ne_zero hP
  have key := D.apply_aeval_eq y (minpoly F y)
  rw [hP, map_zero, smul_eq_mul] at key
  have hrestImpl := polynomialModuleMemE D hF hy (minpoly F y)
  have hDy : D y = -PolynomialModule.eval y
      (PolynomialModule.map K LinearMap.id ((D.compAlgebraMap F).mapCoeffs (minpoly F y))) *
      (aeval y (derivative (minpoly F y)))⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hNeInProof]
    linear_combination -key
  rw [hDy]
  exact mul_mem (neg_mem hrestImpl) (inv_mem (aevalMemAdjoin hFE hy _))

end ChartVanishingPolynomial

theorem matrixDependentMemIntermediate {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K] {p q : ℕ} (τ : Fin p → K)
    (f : Fin q → K) (D : Fin p → Derivation k K K) (hD : ∀ a i, D a (τ i) = if a = i then 1 else 0)
    (hf : ∀ i, IsAlgebraic (IntermediateField.adjoin k (Set.range τ)) (f i)) (u : Fin p → K)
    (hu : ∀ i, u i ∈ IntermediateField.adjoin k (Set.range τ ∪ Set.range f)) :
    matrixDependent D u ∈ IntermediateField.adjoin k (Set.range τ ∪ Set.range f) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  set E := IntermediateField.adjoin k (Set.range τ ∪ Set.range f)
  have hτ : ∀ (F : IntermediateField k K) a i, D a (τ i) ∈ F := fun F a i => by
    rw [hD]; split_ifs
    · exact one_mem F
    · exact zero_mem F
  have hFE : IntermediateField.adjoin k (Set.range τ) ≤ E :=
    IntermediateField.adjoin_le_iff.mpr fun x hx => IntermediateField.subset_adjoin _ _ (Or.inl hx)
  have hDE : ∀ a x, x ∈ E → D a x ∈ E := by
    intro a x hx
    refine intermediateFieldMembership (D a) ?_ hx
    rintro s (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact hτ E a i
    · refine lMembership_3 (D a) hFE (fun x hx => hFE (intermediateFieldMembership (D a) ?_ hx))
        (IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, rfl⟩)) (hf i)
      rintro s ⟨j, rfl⟩
      exact hτ _ a j
  have hM : ∀ a i, D a (u i) / u i ∈ E := fun a i => div_mem (hDE a _ (hu i)) (hu i)
  let M : Matrix (Fin p) (Fin p) E := Matrix.of fun a i => ⟨_, hM a i⟩
  have hmapImpl : (Matrix.of fun a i => D a (u i) / u i) = (algebraMap E K).mapMatrix M := by
    ext; rfl
  rw [Arithmetic.BombieriLang.matrixDependent, hmapImpl, ← RingHom.map_det]
  exact (Matrix.det M).2

end Arithmetic.BombieriLang.IsSomeDetEqZeroOfColumnEqZeroTheory
