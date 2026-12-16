module
public import P.ThetaIntegralModels.ThetaConstants.ProdGt

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

private theorem ofRealInProof_6 (U : Matrix (Fin g) (Fin g) ℤ) (u : Fin g → ℝ) :
    (fun j => ((U.map ((↑) : ℤ → ℝ) *ᵥ u) j : ℂ)) = U.map ((↑) : ℤ → ℂ) *ᵥ fun j => (u j : ℂ) := by
  funext j
  simp [mulVec, dotProduct]

private theorem oneIdentity_395 {U V : Matrix (Fin g) (Fin g) ℤ} (h : U * V = 1) (R : Type*) [Ring R] :
    U.map ((↑) : ℤ → R) * V.map ((↑) : ℤ → R) = 1 := by
  have := congrArg (fun M => M.map (Int.castRingHom R)) h
  simp only [Matrix.map_mul] at this
  simpa using this

private theorem cexpInProof_17 {U V : Matrix (Fin g) (Fin g) ℤ} (hVU : V * U = 1)
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (u : Fin g → ℝ) :
    cexpInProof ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) z u =
      cexpInProof τ ((V.map ((↑) : ℤ → ℂ))ᵀ *ᵥ z) (U.map ((↑) : ℤ → ℝ) *ᵥ u) := by
  have hV := oneIdentity_395 hVU ℂ
  simp only [cexpInProof, ofRealInProof_6]
  set w : Fin g → ℂ := fun j => (u j : ℂ)
  have hq : w ⬝ᵥ ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) *ᵥ w =
      (U.map ((↑) : ℤ → ℂ) *ᵥ w) ⬝ᵥ τ *ᵥ (U.map ((↑) : ℤ → ℂ) *ᵥ w) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hl : w ⬝ᵥ z = (U.map ((↑) : ℤ → ℂ) *ᵥ w) ⬝ᵥ (V.map ((↑) : ℤ → ℂ))ᵀ *ᵥ z := by
    rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hV, one_mulVec]
  rw [hq, hl]

private def toFunInvFun_10 {U V : Matrix (Fin g) (Fin g) ℤ} (hUV : U * V = 1) (hVU : V * U = 1) :
    (Fin g → ℤ) ≃ (Fin g → ℤ) where
  toFun n := U *ᵥ n
  invFun m := V *ᵥ m
  left_inv n := by simp [mulVec_mulVec, hVU]
  right_inv m := by simp [mulVec_mulVec, hUV]

private theorem addGt_123 (U : Matrix (Fin g) (Fin g) ℤ) (n : Fin g → ℤ) (a : Fin g → ℝ) :
    (fun j => ((U *ᵥ n) j : ℝ) + (U.map ((↑) : ℤ → ℝ) *ᵥ a) j) =
      U.map ((↑) : ℤ → ℝ) *ᵥ fun j => (n j : ℝ) + a j := by
  funext j
  simp [mulVec, dotProduct, mul_add, Finset.sum_add_distrib]

theorem convRhsTsumEqEq {U V : Matrix (Fin g) (Fin g) ℤ} (hUV : U * V = 1) (hVU : V * U = 1)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) (a : Fin g → ℝ) (z : Fin g → ℂ) :
    prodCexp_2 0 ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * (U.map ((↑) : ℤ → ℂ))) a z =
      prodCexp_2 0 τ (U.map ((↑) : ℤ → ℝ) *ᵥ a) ((V.map ((↑) : ℤ → ℂ))ᵀ *ᵥ z) := by
  simp only [prodCexp_2]
  conv_rhs => rw [← (toFunInvFun_10 hUV hVU).tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [toFunInvFun_10, Equiv.coe_fn_mk, prodInProof, Multiset.map_zero, Multiset.prod_zero, one_mul]
  rw [addGt_123, cexpInProof_17 hVU]

theorem univSummableEq {U V : Matrix (Fin g) (Fin g) ℤ} (hUV : U * V = 1) (hVU : V * U = 1)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) (a : Fin g → ℝ) (z : Fin g → ℂ) (j : Fin g) :
    prodCexp_2 {j} ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * (U.map ((↑) : ℤ → ℂ))) a z =
      ∑ k, (V j k : ℂ) * prodCexp_2 {k} τ (U.map ((↑) : ℤ → ℝ) *ᵥ a) ((V.map ((↑) : ℤ → ℂ))ᵀ *ᵥ z) := by
  have hs : ∀ k ∈ Finset.univ, Summable fun m : Fin g → ℤ => (V j k : ℂ) *
      (prodInProof {k} (fun i => m i + (U.map ((↑) : ℤ → ℝ) *ᵥ a) i) *
        cexpInProof τ ((V.map ((↑) : ℤ → ℂ))ᵀ *ᵥ z) fun i => m i + (U.map ((↑) : ℤ → ℝ) *ᵥ a) i) :=
    fun k _ => ((prodGt_4 {k} hτ _ _).of_norm).mul_left _
  simp only [prodCexp_2]
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum hs]
  conv_rhs => rw [← (toFunInvFun_10 hUV hVU).tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [toFunInvFun_10, Equiv.coe_fn_mk]
  rw [addGt_123, cexpInProof_17 hVU]
  set u : Fin g → ℝ := fun i => (n i : ℝ) + a i
  have hu : u j = ∑ k, (V j k : ℝ) * (U.map ((↑) : ℤ → ℝ) *ᵥ u) k := by
    have h := congrFun (mulVec_mulVec u (V.map ((↑) : ℤ → ℝ)) (U.map ((↑) : ℤ → ℝ))) j
    rw [oneIdentity_395 hVU ℝ, one_mulVec] at h
    rw [← h]
    simp [mulVec, dotProduct]
  simp only [prodInProof, Multiset.map_singleton, Multiset.prod_singleton, ← mul_assoc, ← Finset.sum_mul]
  rw [hu]
  push_cast
  rfl

end Arithmetic.AbelianHeights
