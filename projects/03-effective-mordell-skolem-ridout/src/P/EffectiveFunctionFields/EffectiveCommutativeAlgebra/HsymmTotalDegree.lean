module
public import P.EffectiveFunctionFields.EffectiveCommutativeAlgebra.Regular

@[expose] public section

noncomputable section

namespace Arithmetic.EffectiveAlgebra

open MvPolynomial Matrix

private theorem matrixMulVecGt_6 {k σ μ ι : Type} [Field k] [Fintype ι]
    (φ : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k) (B : Matrix μ ι (MvPolynomial σ k))
    (x : ι → MvPolynomial σ k) (m : μ) : (B.map φ *ᵥ fun i => φ (x i)) m = φ ((B *ᵥ x) m) := by
  simp [Matrix.mulVec, dotProduct, map_sum]

theorem SubmoduleSpanCondition_22.hsymmTotalDegree {k σ μ ι : Type} [Field k] [Fintype ι] {A : Matrix μ ι (MvPolynomial σ k)} {β : ℕ}
    (ψ : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k) (hψ : ∀ Q, (ψ Q).totalDegree = Q.totalDegree)
    (h : SubmoduleSpanCondition_22 (A.map ψ) β) : SubmoduleSpanCondition_22 A β := by
  have hsymm : ∀ Q, (ψ.symm Q).totalDegree = Q.totalDegree := fun Q => by
    simpa using (hψ (ψ.symm Q)).symm
  have hback : (A.map ψ).map ψ.symm = A := by
    ext i j
    simp
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun x hx => ?_, fun x e he => ?_⟩
  · have hx' : A.map ψ *ᵥ (fun i => ψ (x i)) = 0 := by
      funext m
      rw [matrixMulVecGt_6, hx]
      simp
    have hpullImpl : ∀ v ∈ Submodule.span (MvPolynomial σ k)
        {v | A.map ψ *ᵥ v = 0 ∧ ∀ i, (v i).totalDegree ≤ β},
        (fun i => ψ.symm (v i)) ∈
          Submodule.span (MvPolynomial σ k) {v | A *ᵥ v = 0 ∧ ∀ i, (v i).totalDegree ≤ β} := by
      intro v hvImpl
      induction hvImpl using Submodule.span_induction with
      | mem v hvImpl =>
        obtain ⟨hv1, hv2Impl⟩ := hvImpl
        apply Submodule.subset_span
        refine ⟨?_, fun i => (hsymm _).trans_le (hv2Impl i)⟩
        funext m
        rw [← hback, matrixMulVecGt_6, hv1]
        simp
      | zero =>
        convert Submodule.zero_mem _ using 1
        funext i
        simp
      | add v w _ _ hvImpl hw =>
        convert Submodule.add_mem _ hvImpl hw using 1
        funext i
        simp
      | smul a v _ hvImpl =>
        convert Submodule.smul_mem _ (ψ.symm a) hvImpl using 1
        funext i
        simp
    simpa using hpullImpl _ (h1 _ hx')
  · have heImpl : ∀ m, ((A.map ψ *ᵥ fun i => ψ (x i)) m).totalDegree ≤ e := by
      intro m
      rw [matrixMulVecGt_6, hψ]
      exact he m
    obtain ⟨x', hEvalIffIdentity, hHe_2⟩ := h2 _ e heImpl
    refine ⟨fun i => ψ.symm (x' i), ?_, fun i => (hsymm _).trans_le (hHe_2 i)⟩
    funext m
    conv_lhs => rw [← hback]
    rw [matrixMulVecGt_6, hEvalIffIdentity, matrixMulVecGt_6]
    simp

end Arithmetic.EffectiveAlgebra
