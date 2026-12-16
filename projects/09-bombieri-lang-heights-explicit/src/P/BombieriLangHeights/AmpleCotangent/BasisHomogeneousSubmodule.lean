module

public import P.BombieriLangHeights.AmpleCotangent.ArithmeticAmpleCotangentCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AmpleCotangent.HomogeneousSubmoduleIsHomogeneousTheory

open MvPolynomial Finset

abbrev finsuppAntidiagUniv_3 (n N : ℕ) : Finset (Fin n →₀ ℕ) := finsuppAntidiag univ N

lemma degreeIdentity_14 (n N : ℕ) :
    (finsuppAntidiagUniv_3 n N : Set (Fin n →₀ ℕ)) = {μ | μ.degree = N} := by
  ext μ
  simp [Finsupp.degree_eq_sum]

def basisHomogeneousSubmodule (K : Type) [Field K] (n N : ℕ) :
    Module.Basis (finsuppAntidiagUniv_3 n N : Set (Fin n →₀ ℕ)) K (homogeneousSubmodule (Fin n) K N) :=
  Finsupp.basisSingleOne.map
    ((AddMonoidAlgebra.supportedEquivFinsupp (R := K) (S := K) _).symm ≪≫ₗ
      LinearEquiv.ofEq _ _ (by rw [homogeneousSubmodule_eq_finsupp_supported, degreeIdentity_14]))

lemma mvPolynomialEqMonomial_21 (K : Type) [Field K] (n N : ℕ) (μ : (finsuppAntidiagUniv_3 n N : Set (Fin n →₀ ℕ))) :
    (basisHomogeneousSubmodule K n N μ : MvPolynomial (Fin n) K) = monomial (μ : Fin n →₀ ℕ) 1 := by
  ext m
  simp only [basisHomogeneousSubmodule, coeff_monomial, AddMonoidAlgebra.supportedEquivFinsupp]
  simp
  rw [Finsupp.supportedEquivFinsupp_symm_single, Finsupp.single_apply]

lemma matrixEqMonomial {K : Type} [Field K] {n : ℕ} (d : Fin n → K) (μ : Fin n →₀ ℕ) :
    subst (Matrix.diagonal d) (monomial μ (1 : K)) = C (∏ i, d i ^ μ i) * monomial μ 1 := by
  have h : (fun i => ∑ j, C (Matrix.diagonal d i j) * X j) = fun i => C (d i) * (X i : MvPolynomial (Fin n) K) := by
    funext i
    simp [Matrix.diagonal_apply, apply_ite C, ite_mul]
  simp [subst, h, monomial_eq, Finsupp.prod_fintype, mul_pow, Finset.prod_mul_distrib]

lemma mvPolynomialToSumCoordinateRingEq {K : Type} [Field K] {n : ℕ} (d : Fin n → K) (N : ℕ)
    (μ : (finsuppAntidiagUniv_3 n N : Set (Fin n →₀ ℕ))) :
    mvPolynomialToSumCoordinateRing (Matrix.diagonal d) N (basisHomogeneousSubmodule K n N μ) =
      (∏ i, d i ^ (μ : Fin n →₀ ℕ) i) • basisHomogeneousSubmodule K n N μ := by
  apply Subtype.ext
  change subst (Matrix.diagonal d) (basisHomogeneousSubmodule K n N μ : MvPolynomial (Fin n) K) = _
  rw [Submodule.coe_smul, mvPolynomialEqMonomial_21, matrixEqMonomial, smul_eq_C_mul]

lemma linearMapEqSum_2 {K : Type} [Field K] {n : ℕ} (d : Fin n → K) (N : ℕ) :
    LinearMap.det (mvPolynomialToSumCoordinateRing (Matrix.diagonal d) N) = ∏ i, d i ^ ∑ μ ∈ finsuppAntidiagUniv_3 n N, μ i := by
  classical
  have hM : LinearMap.toMatrix (basisHomogeneousSubmodule K n N) (basisHomogeneousSubmodule K n N) (mvPolynomialToSumCoordinateRing (Matrix.diagonal d) N) =
      Matrix.diagonal fun μ : (finsuppAntidiagUniv_3 n N : Set (Fin n →₀ ℕ)) => ∏ i, d i ^ (μ : Fin n →₀ ℕ) i := by
    ext μ ν
    rw [LinearMap.toMatrix_apply, mvPolynomialToSumCoordinateRingEq, map_smul, Module.Basis.repr_self,
      Matrix.diagonal_apply, Finsupp.smul_apply, Finsupp.single_apply]
    by_cases h : μ = ν
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [← LinearMap.det_toMatrix (basisHomogeneousSubmodule K n N), hM, Matrix.det_diagonal, Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  exact Finset.sum_coe_sort (finsuppAntidiagUniv_3 n N) fun μ => μ i

lemma sumIdentity_489 (n N : ℕ) (i j : Fin n) :
    ∑ μ ∈ finsuppAntidiagUniv_3 n N, μ i = ∑ μ ∈ finsuppAntidiagUniv_3 n N, μ j := by
  have hmem : ∀ μ ∈ finsuppAntidiagUniv_3 n N, Finsupp.equivMapDomain (Equiv.swap i j) μ ∈ finsuppAntidiagUniv_3 n N := by
    intro μ hμ
    simp only [mem_finsuppAntidiag, subset_univ, and_true] at hμ ⊢
    rw [← hμ]
    exact Equiv.sum_comp (Equiv.swap i j).symm μ
  refine Finset.sum_nbij' (fun μ => Finsupp.equivMapDomain (Equiv.swap i j) μ)
    (fun μ => Finsupp.equivMapDomain (Equiv.swap i j) μ) hmem hmem ?_ ?_ ?_
  · intro μ _
    ext k
    simp [Finsupp.equivMapDomain_apply]
  · intro μ _
    ext k
    simp [Finsupp.equivMapDomain_apply]
  · intro μ _
    simp [Finsupp.equivMapDomain_apply]

lemma sumEqMul_19 (n N : ℕ) (i : Fin n) :
    n * ∑ μ ∈ finsuppAntidiagUniv_3 n N, μ i = N * #(finsuppAntidiagUniv_3 n N) := by
  calc n * ∑ μ ∈ finsuppAntidiagUniv_3 n N, μ i = ∑ j, ∑ μ ∈ finsuppAntidiagUniv_3 n N, μ j := by
        simp [sumIdentity_489 n N _ i]
    _ = ∑ μ ∈ finsuppAntidiagUniv_3 n N, ∑ j, μ j := Finset.sum_comm
    _ = ∑ μ ∈ finsuppAntidiagUniv_3 n N, N :=
        Finset.sum_congr rfl fun μ hμ => (mem_finsuppAntidiag.1 hμ).1
    _ = N * #(finsuppAntidiagUniv_3 n N) := by simp [mul_comm]

theorem finrankHomogeneousSubmodule : LinearMapDetCondition := by
  intro K _ n N d
  have hD : Module.finrank K (homogeneousSubmodule (Fin n) K N) = #(finsuppAntidiagUniv_3 n N) := by
    rw [Module.finrank_eq_card_basis (basisHomogeneousSubmodule K n N)]
    simp
  rw [linearMapEqSum_2, hD, ← Finset.prod_pow, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_mul, mul_comm, sumEqMul_19]

end Arithmetic.AmpleCotangent.HomogeneousSubmoduleIsHomogeneousTheory
