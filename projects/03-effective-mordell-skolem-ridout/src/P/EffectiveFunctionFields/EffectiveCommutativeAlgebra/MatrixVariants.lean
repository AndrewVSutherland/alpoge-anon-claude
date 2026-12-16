module
public import P.EffectiveFunctionFields.EffectiveCommutativeAlgebra.Regular
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

@[expose] public section

noncomputable section
namespace Arithmetic.EffectiveAlgebra
open MvPolynomial Arithmetic.V.EffectiveForm Fintype Matrix
open scoped Nat

namespace EtaleCoordinates

variable {σ κ : Type}

def matrixVariants {ι : Type} (T : Finset σ) (e : ι → MvPolynomial σ ℤ) (x : σ → ℂ) : Matrix ι T ℂ :=
  Matrix.of fun i j => aeval x (pderiv (j : σ) (e i))

theorem aevalEqMatrix_2 [DecidableEq σ] (T : Finset σ) (e : T → MvPolynomial σ ℤ) (x : σ → ℂ) :
    aeval x (Matrix.of fun i j : T => pderiv (j : σ) (e i)).det = (matrixVariants T e x).det := by
  rw [AlgHom.map_det]
  rfl

theorem mvPolynomialEqZero_15 [Fintype κ] {f : κ → MvPolynomial σ ℤ} {x : σ → ℂ}
    (hf : ∀ j, aeval x (f j) = 0) {F : MvPolynomial σ ℤ} (hF : F ∈ Ideal.span (Set.range f)) :
    aeval x F = 0 := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hF
  simp [map_sum, hf]

theorem aevalIdentity_501 [Fintype κ] {c Q : κ → MvPolynomial σ ℤ} {x : σ → ℂ}
    (hQ : ∀ k, aeval x (Q k) = 0) (v : σ) :
    aeval x (pderiv v (∑ k, c k * Q k)) = ∑ k, aeval x (c k) * aeval x (pderiv v (Q k)) := by
  simp [map_sum, hQ]

theorem detSubmatrix {n m R : Type} [Fintype n] [DecidableEq n] [Fintype m] [CommRing R]
    (C : Matrix n m R) (D : Matrix m n R) :
    (C * D).det = ∑ s : n → m, (∏ i, C i (s i)) * (D.submatrix s id).det := by
  classical
  have mulLeAdd : C * D = fun i => ∑ k, C i k • D k := by
    ext i j
    simp [Matrix.mul_apply, Finset.sum_apply]
  calc (C * D).det = Matrix.detRowAlternating (fun i => ∑ k, C i k • D k) := by rw [← mulLeAdd]; rfl
    _ = ∑ s : n → m, Matrix.detRowAlternating (fun i => C i (s i) • D (s i)) :=
        (Matrix.detRowAlternating : (n → R) [⋀^n]→ₗ[R] R).toMultilinearMap.map_sum _
    _ = _ := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← smul_eq_mul]
        exact (Matrix.detRowAlternating : (n → R) [⋀^n]→ₗ[R] R).toMultilinearMap.map_smul_univ
          (fun i => C i (s i)) (fun i => D (s i))

theorem matrixVariantsNeZero [DecidableEq σ] [Fintype κ] {T : Finset σ} {f : κ → MvPolynomial σ ℤ}
    {x : σ → ℂ} (hf : ∀ j, aeval x (f j) = 0) {e : T → MvPolynomial σ ℤ}
    (he : ∀ i, e i ∈ Ideal.span (Set.range f)) (hdetImpl : (matrixVariants T e x).det ≠ 0) :
    ∃ s : T → κ, (matrixVariants T (f ∘ s) x).det ≠ 0 := by
  choose c hc using fun i => Ideal.mem_span_range_iff_exists_fun.mp (he i)
  have hM : matrixVariants T e x = Matrix.of (fun i k => aeval x (c i k)) * matrixVariants T f x := by
    ext i j
    simp only [matrixVariants, Matrix.of_apply, Matrix.mul_apply]
    rw [← hc i]
    exact aevalIdentity_501 hf j
  rw [hM, detSubmatrix] at hdetImpl
  obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdetImpl
  exact ⟨s, right_ne_zero_of_mul hs⟩

theorem aevalNeIdeal_3 [DecidableEq σ] [Fintype κ] {T : Finset σ} {f : κ → MvPolynomial σ ℤ} {x : σ → ℂ}
    (hf : ∀ j, aeval x (f j) = 0) {e : T → MvPolynomial σ ℤ} {h : MvPolynomial σ ℤ}
    (hc : IdealSpanCondition_5 (Ideal.span (Set.range f)) T e h x) {s : T → κ} (hs : (matrixVariants T (f ∘ s) x).det ≠ 0) :
    ∃ u : MvPolynomial σ ℤ, aeval x u ≠ 0 ∧ ∀ j, f j * u ∈ Ideal.span (Set.range (f ∘ s)) := by
  obtain ⟨he, hh, hx⟩ := hc
  rw [map_mul, aevalEqMatrix_2] at hx
  have hhx : aeval x h ≠ 0 := left_ne_zero_of_mul hx
  have hMatrixVariantsNeRightNeZeroOfMul : (matrixVariants T e x).det ≠ 0 := right_ne_zero_of_mul hx
  have hex : ∀ i, aeval x (e i) = 0 := fun i => mvPolynomialEqZero_15 hf (he i)
  choose a ha using fun t : T =>
    Ideal.mem_span_range_iff_exists_fun.mp (hh _ (Ideal.subset_span ⟨s t, rfl⟩))
  set A : Matrix T T (MvPolynomial σ ℤ) := Matrix.of a with hA
  have hM : aeval x h • matrixVariants T (f ∘ s) x = A.map (aeval x) * matrixVariants T e x := by
    ext t j
    have hd := aevalIdentity_501 (c := a t) hex j
    rw [ha t] at hd
    simp only [pderiv_mul, map_add, map_mul, hf, mul_zero, zero_add] at hd
    simpa [matrixVariants, Matrix.mul_apply, hA] using hd
  have hδ : aeval x A.det ≠ 0 := by
    have hdetImpl := congrArg Matrix.det hM
    rw [Matrix.det_smul, Matrix.det_mul] at hdetImpl
    rw [AlgHom.map_det]
    intro h0
    have h0Impl : (A.map (aeval x)).det = 0 := h0
    rw [h0Impl, zero_mul] at hdetImpl
    exact mul_ne_zero (pow_ne_zero _ hhx) hs hdetImpl
  have hMatrixNonneg : A *ᵥ e = fun t => h * f (s t) := by
    funext t
    simp only [Matrix.mulVec, dotProduct, hA, Matrix.of_apply]
    exact ha t
  have hmem : ∀ i, A.det * e i ∈ Ideal.span (Set.range (f ∘ s)) := by
    intro i
    have hvImpl : A.det * e i = (A.adjugate *ᵥ fun t => h * f (s t)) i := by
      rw [← hMatrixNonneg, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      rfl
    rw [hvImpl]
    exact Ideal.sum_mem _ fun t _ =>
      Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨t, rfl⟩))
  refine ⟨A.det * h, by rw [map_mul]; exact mul_ne_zero hδ hhx, fun j => ?_⟩
  obtain ⟨b, hb⟩ := Ideal.mem_span_range_iff_exists_fun.mp (hh _ (Ideal.subset_span ⟨j, rfl⟩))
  have hsum : f j * (A.det * h) = ∑ i, b i * (A.det * e i) := by
    rw [show f j * (A.det * h) = A.det * (h * f j) by ring, ← hb, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hmem i)

theorem evalEqAeval_19 (x : σ → ℂ) (P : MvPolynomial σ ℤ) : eval x (mvPolynomialInProof_39 ℂ P) = aeval x P := by
  simp [mvPolynomialInProof_39, MvPolynomial.eval_map, MvPolynomial.aeval_def, algebraMap_int_eq]

end EtaleCoordinates

open EtaleCoordinates in
theorem hGGHcard_3 : GermCondition := by
  intro G G' hGG' hLead_2 g σ κ _ _ _ f T x hcard hf hfx ⟨e, h, hc⟩
  have hdetImpl : (matrixVariants T e x).det ≠ 0 := by
    have hx := hc.2.2
    rw [map_mul, aevalEqMatrix_2] at hx
    exact right_ne_zero_of_mul hx
  obtain ⟨s, hs⟩ := matrixVariantsNeZero hfx hc.1 hdetImpl
  obtain ⟨u, tendstoAtTop_26, hu⟩ := aevalNeIdeal_3 hfx hc hs
  have hT : card (↥T) ≤ g + 1 := by
    have := T.card_le_univ
    simp only [Fintype.card_coe]
    omega
  obtain ⟨m, B, hBs, hAB, hB⟩ := hLead_2 (g + 1) σ κ Unit (↥T) (Matrix.of fun j _ => f j) (f ∘ s)
    ⟨by simp only [Fintype.card_unit]; omega, fun j _ => (boundedDegree_2 σ σ g (g + 1) (f j) (f j)).1 (Nat.le_succ g) (hf j)⟩ hT
    (fun t => (boundedDegree_2 σ σ g (g + 1) (f (s t)) (f (s t))).1 (Nat.le_succ g) (hf (s t)))
  have hunit : IsUnit ((G (g + 1))! : ℂ) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hmapImpl : ∀ P ∈ Ideal.span (Set.range (f ∘ s)), mvPolynomialInProof_39 ℂ P ∈ idealMvPolynomial_13 ℂ (f ∘ s) := by
    intro P hP
    have hP' := Ideal.mem_map_of_mem (mvPolynomialInProof_39 ℂ) hP
    rwa [Ideal.map_span, ← Set.range_comp] at hP'
  obtain ⟨z, hz⟩ := hB ℂ hunit (fun _ => mvPolynomialInProof_39 ℂ u) fun j => by
    have hj := hmapImpl _ (hu j)
    simpa [Matrix.mulVec, dotProduct] using hj
  have h1 := congrArg (fun v => eval x (v ())) hz
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, evalEqAeval_19] at h1
  obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1 ▸ tendstoAtTop_26)
  have hl' : aeval x (B () l) ≠ 0 := left_ne_zero_of_mul hl
  refine ⟨s, B () l, (boundedDegree_2 σ σ _ _ (B () l) (B () l)).1 ?_ (hBs.2 () l), fun i => Ideal.subset_span ⟨s i, rfl⟩, fun F hF => ?_, ?_⟩
  · exact hGG'.le (hGG'.1.powBoundInProof_4 (i := 1) (by simpa using hGG'.1.valuationStrictBound_2 g)) (by norm_num)
  · obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hF
    rw [Finset.mul_sum]
    refine Ideal.sum_mem _ fun j _ => ?_
    have hj := hAB j l
    simp only [Matrix.mul_apply, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton] at hj
    rw [show B () l * (c j * f j) = c j * (f j * B () l) by ring]
    exact Ideal.mul_mem_left _ _ hj
  · rw [map_mul, aevalEqMatrix_2]
    exact mul_ne_zero hl' hs

end Arithmetic.EffectiveAlgebra
