module
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.ArithmeticCondition

@[expose] public section

namespace Arithmetic.V.DerivationCharZeroTheory

variable {K : Type} [Field K] [CharZero K]

noncomputable def matrixInProof_224 {ι μ : Type} (d : μ → Derivation ℚ K K) (u : ι → K) : Matrix ι μ K :=
  Matrix.of fun i j => d j (u i) / u i

theorem matrixIdentity_1091 {ι μ m : Type} [DecidableEq m] (d : μ → Derivation ℚ K K) (u : ι → K) (B : m → ι)
    (k : m) (i : ι) :
    matrixInProof_224 d (u ∘ Function.update B k i) = (matrixInProof_224 d (u ∘ B)).updateRow k (matrixInProof_224 d u i) := by
  ext k' j
  by_cases h : k' = k
  · subst h
    simp [matrixInProof_224]
  · simp [matrixInProof_224, h]

theorem updateRowIdentity_6 {s : ℕ} (M : Matrix (Fin s) (Fin s) K) (hM : M.det ≠ 0) (r : Fin s → K)
    (j : Fin s) : ∑ k, (M.updateRow k r).det / M.det * M k j = r j := by
  have h := congrFun (Matrix.mulVec_cramer M.transpose r) j
  have h2 : ∀ k, (M.transpose.updateCol k r).det = (M.updateRow k r).det := fun k => by
    rw [Matrix.updateCol_transpose, Matrix.det_transpose]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.cramer_apply, h2, Pi.smul_apply, smul_eq_mul,
    Matrix.det_transpose] at h
  calc ∑ k, (M.updateRow k r).det / M.det * M k j = (∑ k, M k j * (M.updateRow k r).det) / M.det := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = r j := by rw [h]; field_simp

theorem sum_smul_derivation_apply {μ : Type} [Fintype μ] (C : μ → K) (D : μ → Derivation ℚ K K) (y : K) :
    (∑ j, C j • D j) y = ∑ j, C j * D j y := by
  classical
  refine Finset.induction_on (Finset.univ : Finset μ) (by simp) ?_
  intro j t hj ih
  rw [Finset.sum_insert hj, Finset.sum_insert hj, Derivation.add_apply, ih, Derivation.smul_apply, smul_eq_mul]

theorem detEqMatrix_19 {c s : ℕ} (M : Matrix (Fin c ⊕ Fin s) (Fin c ⊕ Fin s) K)
    (N : Matrix (Fin c ⊕ Fin s) (Fin c) K) (L L' : Matrix (Fin c ⊕ Fin s) (Fin s) K) (L₀ : Matrix (Fin s) (Fin s) K)
    (C : Matrix (Fin c) (Fin s) K) (hL : L = L' * L₀) (hM : ∀ i a, M i (Sum.inl a) = N i a + ∑ j, C a j * L i j)
    (hM' : ∀ i j, M i (Sum.inr j) = L i j) :
    M.det = (Matrix.of fun i => Sum.elim (N i) (L' i)).det * L₀.det := by
  have key : M = (Matrix.of fun i => Sum.elim (N i) (L' i)) * Matrix.fromBlocks 1 0 (L₀ * C.transpose) L₀ := by
    ext i j
    cases j with
    | inl a =>
      rw [hM, hL]
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.one_apply, Matrix.transpose_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum,
        Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    | inr j =>
      rw [hM', hL]
      simp [Matrix.mul_apply, Fintype.sum_sum_type]
  rw [key, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]

theorem detMemO {n : Type} [Fintype n] [DecidableEq n] (O : ValuationSubring K) (X : Matrix n n K)
    (h : ∀ i j, X i j ∈ O) : X.det ∈ O := by
  have hX : X = (Matrix.of fun i j => (⟨X i j, h i j⟩ : O)).map O.subtype := by
    ext i j
    rfl
  rw [hX, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact SetLike.coe_mem _

theorem placeMatrix : ArithmeticCondition_474 := by
  intro place K _ _ κ hfg c s δ D hδ hD ξ B₀ h₀
  change (matrixInProof_224 D (ξ ∘ B₀)).det ≠ 0 at h₀
  by_contra hρ
  have hAdjoinRange : (Algebra.adjoin κ (Set.range fun B : Fin s → Fin c ⊕ Fin s =>
      matrixDet D (ξ ∘ B) / matrixDet D (ξ ∘ B₀))).FG := by
    classical
    rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image]
    exact Subalgebra.fg_adjoin_finset _
  obtain ⟨O, hAO, hAbsurdIdentity, hO⟩ := place K κ hfg _ hAdjoinRange _ hρ
  choose E updateRowInProof_4 hAlgebraMapMemO_2 using fun a => hO (δ a) (hδ a)
  choose C hC using fun a => (Submodule.mem_span_range_iff_exists_fun K).1 (hD (E a) (updateRowInProof_4 a))
  have hdetImpl := detEqMatrix_19 (matrixInProof_224 (Sum.elim δ D) ξ) (Matrix.of fun i a => (δ a - E a) (ξ i) / ξ i) (matrixInProof_224 D ξ)
    (Matrix.of fun i k => ((matrixInProof_224 D (ξ ∘ B₀)).updateRow k (matrixInProof_224 D ξ i)).det / (matrixInProof_224 D (ξ ∘ B₀)).det)
    (matrixInProof_224 D (ξ ∘ B₀)) (Matrix.of C)
    (by
      ext i j
      rw [Matrix.mul_apply]
      exact (updateRowIdentity_6 _ h₀ (matrixInProof_224 D ξ i) j).symm)
    (by
      intro i a
      simp only [matrixInProof_224, Matrix.of_apply, Sum.elim_inl]
      rw [← hC a, Derivation.sub_apply, sum_smul_derivation_apply, sub_div, Finset.sum_div]
      simp only [mul_div_assoc]
      ring)
    (fun i j => rfl)
  have hmem : (Matrix.of fun i => Sum.elim (fun a => (δ a - E a) (ξ i) / ξ i)
      (fun k => ((matrixInProof_224 D (ξ ∘ B₀)).updateRow k (matrixInProof_224 D ξ i)).det / (matrixInProof_224 D (ξ ∘ B₀)).det)).det ∈ O := by
    refine detMemO O _ fun i j => ?_
    cases j with
    | inl a => exact hAlgebraMapMemO_2 a (ξ i)
    | inr k =>
      refine hAO _ (Algebra.subset_adjoin ⟨Function.update B₀ k i, ?_⟩)
      change (matrixInProof_224 D (ξ ∘ Function.update B₀ k i)).det / (matrixInProof_224 D (ξ ∘ B₀)).det = _
      rw [matrixIdentity_1091]
      rfl
  apply hAbsurdIdentity
  change (matrixInProof_224 (Sum.elim δ D) ξ).det / (matrixInProof_224 D (ξ ∘ B₀)).det ∈ O
  rw [hdetImpl, mul_div_cancel_right₀ _ h₀]
  exact hmem

end Arithmetic.V.DerivationCharZeroTheory
