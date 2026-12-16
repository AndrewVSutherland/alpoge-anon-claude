module
public import P.EffectiveFunctionFields.EffectiveCommutativeAlgebra.HsymmTotalDegree
public import P.EffectiveFunctionFields.EffectiveCommutativeAlgebra.MvPolynomial2

@[expose] public section

noncomputable section

namespace Arithmetic.EffectiveAlgebra

open MvPolynomial Matrix Fintype

theorem matrixMulVecGt_7 {k σ μ ι : Type} [Field k] [Fintype ι] (ψ : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k)
    (M : Matrix μ ι (MvPolynomial σ k)) (x : ι → MvPolynomial σ k) :
    M.map ψ *ᵥ x = fun m => ψ ((M *ᵥ fun i => ψ.symm (x i)) m) := by
  funext m
  simp [Matrix.mulVec, dotProduct, map_sum, map_mul]

theorem hsizeHdiag : LiftIsFieldCondition_3 := by
  intro baseChangeInProof_6 hdivImpl hPowEqCoord n β hβ g k μ ι _ _ _ _ A hsize hdegImpl
  classical
  show SubmoduleSpanCondition_22 A (β (10 * (g + 1) ^ 3) + 10 * (g + 1) ^ 3)
  obtain ⟨T, Δ, a, hValueNonneg_26, hTotalDegreeLePow_2, ha, hc, hdiag, hkerImpl⟩ :=
    hPowEqCoord k (Fin (n + 1)) μ ι g A (by omega) hdegImpl
  obtain ⟨ψ, hψ, hCast_2⟩ := baseChangeInProof_6 k n Δ hValueNonneg_26
  refine SubmoduleSpanCondition_22.hsymmTotalDegree ψ hψ ?_
  have hmul : a.map ψ * A.map ψ = (a * A).map ψ := (Matrix.map_mul).symm
  refine powBoundHcard hdivImpl hβ (A.map ψ) (by omega) T (ψ Δ) (a.map ψ) ?_ ?_ ?_ ?_ ?_ ?_
  · rwa [hψ]
  · rw [hψ]; exact hTotalDegreeLePow_2
  · intro i m; rw [Matrix.map_apply, hψ]; exact ha i m
  · intro i j; rw [hmul, Matrix.map_apply, hψ]; exact hc i j
  · intro i j; rw [hmul, Matrix.map_apply, hdiag]; split_ifs <;> simp
  · intro x hx
    rw [hmul, matrixMulVecGt_7] at hx
    have h1 : (a * A) *ᵥ (fun i => ψ.symm (x i)) = 0 := by
      funext m
      have := congrFun hx m
      simpa using this
    rw [matrixMulVecGt_7, hkerImpl _ h1]
    funext m
    simp

end Arithmetic.EffectiveAlgebra
