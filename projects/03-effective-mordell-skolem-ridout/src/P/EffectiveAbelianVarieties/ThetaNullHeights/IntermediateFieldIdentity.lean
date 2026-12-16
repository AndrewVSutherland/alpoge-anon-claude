import P.EffectiveAbelianVarieties.ThetaNullHeights.SpaceNeMvPolynomial
import P.EffectiveAbelianVarieties.ThetaNullHeights.ExistsMatrix
import P.EffectiveAbelianVarieties.ThetaNullHeights.OneDivNeZeroPowMul

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ}

theorem MatrixTranslateIsSymmPhaseCases.pNeEval (s : MatrixTranslateIsSymmPhaseCases Ω W) (h : subringMvPolynomial Ω) : subringMvPolynomial W := by
  cases s with
  | translate S hS => exact symMap h hS
  | rotate U hU => exact isSymmTransposeMul h hU
  | invert i => exact siegel h i

theorem intermediateFieldIdentity_32 (h : subringMvPolynomial Ω) (S : Matrix ν ν ℤ) (hS : S.IsSymm) (c : V ν) :
    ∃ a, ‖intermediateFieldInProof (Ω + S.map (↑)) c‖ = ‖intermediateFieldInProof Ω a‖ := by
  obtain ⟨T, hT⟩ := existsMatrix_3 hS
  obtain ⟨a, ha⟩ := (hT Ω h).spaceNeMvPolynomial c
  exact ⟨a, by simp [ha]⟩

theorem intermediateFieldIdentity_29 (h : subringMvPolynomial Ω) (U : Matrix ν ν ℤ) (hU : IsUnit U.det) (c : V ν) :
    ∃ a, ‖intermediateFieldInProof ((U.map (↑))ᵀ * Ω * U.map (↑)) c‖ = ‖intermediateFieldInProof Ω a‖ := by
  obtain ⟨T, hT⟩ := existsMatrix_2 hU
  obtain ⟨a, ha⟩ := (hT Ω h).spaceNeMvPolynomial c
  exact ⟨a, by simp [ha]⟩

theorem intermediateFieldIdentity_25 (h : subringMvPolynomial Ω) (i : ν) (c : V ν) :
    ∃ a, ‖intermediateFieldInProof (matrixInProof_116 i Ω) c‖ ^ 2 = ‖Ω i i‖ * ‖intermediateFieldInProof Ω a‖ ^ 2 := by
  obtain ⟨a, ha⟩ := (oneDivNeZeroPowMul h i).spaceNeMvPolynomial c
  have h0 : Ω i i ≠ 0 := fun e => by simpa [e] using valuePos_46 h i
  have h1 : ‖(-I * Ω i i) ^ (1 / 2 : ℂ)‖ ^ 2 = ‖Ω i i‖ := by
    rw [← norm_pow, one_div, cpow_ofNat_inv_pow]
    simp
  refine ⟨a, ?_⟩
  rw [ha, mul_pow, norm_div, div_pow, h1, norm_one, one_pow, ← mul_assoc, mul_one_div_cancel (norm_ne_zero_iff.2 h0),
    one_mul]

end ExplicitAbelianVarieties
