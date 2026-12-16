import P.EffectiveAbelianVarieties.HermiteReduction.FoundationsLemmas

namespace Arithmetic.AbelianHeights

open Complex Matrix

theorem summableGtExp_3 {t : ℂ} (ht : 0 < t.im) (a b : ℂ) : Summable fun n : ℤ =>
    ‖exp (Real.pi * I * ((n + a) * (t * (n + a))) + 2 * Real.pi * I * ((n + a) * b))‖ := by
  refine (((summable_jacobiTheta₂_term_iff (a * t + b) t).2 ht).mul_left
    (exp (Real.pi * I * (a * t * a + 2 * a * b)))).norm.congr fun n => ?_
  rw [jacobiTheta₂_term, ← exp_add]
  congr 2
  ring

theorem diagPosIsSymmDiagonal : MatrixSiegelCondition_47 := fun M τ _ hτ => by
  have ht : 0 < (τ 0 0).im := hτ.2.diag_pos (i := 0)
  refine ⟨⟨isSymm_diagonal _, ?_⟩, fun c => ?_⟩
  · rw [matrixInProof_377, diagonal_map rfl]
    exact PosDef.diagonal fun _ => ht
  simp only [expInProof, expInProof_2, ← (Equiv.funUnique (Fin 1) ℤ).symm.tsum_eq,
    ← (piFinTwoEquiv fun _ => ℤ).symm.tsum_eq, dotProduct, mulVec, Fin.sum_univ_one]
  refine Eq.trans (tsum_congr fun n => ?_)
    (tsum_mul_tsum_of_summable_norm (summableGtExp_3 ht _ _) (summableGtExp_3 ht _ _)).symm
  rw [← exp_add]
  simp [matrixInProof_377, toFunInvFun_7]
  ring_nf

end Arithmetic.AbelianHeights
