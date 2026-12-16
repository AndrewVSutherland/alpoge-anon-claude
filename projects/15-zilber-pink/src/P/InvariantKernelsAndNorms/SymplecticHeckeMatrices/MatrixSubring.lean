import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.FromBlocksFromBlocksMultiply
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.ForallImpCoe
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.hMap_24
open Matrix SiegelModularVarieties
open InvariantKernel (traceLeMul TrdegOverCondition SubmoduleMvPolynomialCondition_2 MatrixSubringCondition_14)
variable {κ ι ν μ R R' : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [CommRing R] [CommRing R'] {g g' m N N' : ℕ}
section
variable {Ψ M M' A A' E E' : Matrix κ κ R} {S T : Matrix (idealMvPowerSeries_2 g) κ R} {S' T' : Matrix κ (idealMvPowerSeries_2 g) R} {φ φ' : matrixSymplecticGroup g R}
variable (F : subringInProof_4 Ψ E S S') (F' : subringInProof_4 Ψ E' T T')
include F
include F'
end
theorem matrixSubring_18 (h : MatrixSubringCondition_14) (m : ℕ) : PureShimuraBounds.SizeBounds.matrixInProof_7 (PureShimuraBounds.SizeBounds.subringInProof_5 m) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 9) PureShimuraBounds.SizeBounds.subringInProof_5 fun (c : ℕ) => ∀ (ψ e : FlipCondition m ℚ) g g' B, ψᵀ = -ψ → ψ.det ≠ 0 → TrdegOverCondition B ψ → TrdegOverCondition B ψ⁻¹ → TrdegOverCondition B e → e * e = e →
    castAddInProof_2 ψ e e → e.rank = 2 * g → ∃ S S', subringInProof_4 (g := g + g') (fromBlocks ψ 0 0 (-J (Fin g') ℚ)) (fromBlocks e 0 0 1) S S' ∧
      TrdegOverCondition ((B + 2) ^ c) S ∧ TrdegOverCondition ((B + 2) ^ c) S' := (h m).instMaxInProof fun c h ψ e g g' B s d b b' b'' i j r => by
  obtain ⟨σ, σ', a1, a2, a3, a4Impl, ackBound_2⟩ := h (-ψ) e g B (by rw [transpose_neg, s]) (s ▸ (det_transpose ψ).trans_ne d)
    (b.imp fun _ k => ⟨k.1, k.2.1, fun i j => k.2.2 i j⟩)
    (by rw [← s, ← transpose_nonsing_inv]; exact b'.imp fun _ k => ⟨k.1, k.2.1, fun i j => k.2.2 j i⟩) b'' i
    (by rw [mul_neg, neg_mul, j]) r
  have k1Impl : σ'ᵀ * ψ = -(J (Fin g) ℚ * σ) := by
    rw [← a3, Matrix.mul_assoc, a2, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc, ← j, ← Matrix.mul_assoc, ← transpose_mul,
      ← a2, Matrix.mul_assoc, a1, Matrix.mul_one]
  have k2Impl : σᵀ * J (Fin g) ℚ = -(ψ * σ') := by simpa [s] using (congrArg transpose k1Impl).symm
  let P : idealMvPowerSeries_2 (g + g') ≃ idealMvPowerSeries_2 g ⊕ idealMvPowerSeries_2 g' := (finSumFinEquiv.symm.sumCongr finSumFinEquiv.symm).trans (Equiv.sumSumSumComm _ _ _ _)
  have hAddEqFromBlocks : J (Fin (g + g')) ℚ = (fromBlocks (J (Fin g) ℚ) 0 0 (J (Fin g') ℚ)).submatrix P P := Matrix.ext (by
    rintro (a | a) (b | b) <;> obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective a <;> obtain ⟨b | b, rfl⟩ := finSumFinEquiv.surjective b <;>
      simp [P, J, one_apply, -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right])
  have l1 : (fromBlocks σ' 0 0 (1 : matrixSymplecticGroup g' ℚ))ᵀ * fromBlocks ψ 0 0 (-J (Fin g') ℚ) =
      -(fromBlocks (J (Fin g) ℚ) 0 0 (J (Fin g') ℚ) * fromBlocks σ 0 0 (1 : matrixSymplecticGroup g' ℚ)) := by
    simp [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg, k1Impl]
  have l2Impl : (fromBlocks σ 0 0 (1 : matrixSymplecticGroup g' ℚ))ᵀ * fromBlocks (J (Fin g) ℚ) 0 0 (J (Fin g') ℚ) =
      -(fromBlocks ψ 0 0 (-J (Fin g') ℚ) * fromBlocks σ' 0 0 (1 : matrixSymplecticGroup g' ℚ)) := by
    simp [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg, k2Impl]
  refine ⟨(fromBlocks σ 0 0 1).submatrix P id, (fromBlocks σ' 0 0 1).submatrix id P, ⟨?_, ?_, ?_, ?_⟩,
    (fromBlocksInProof_4 a4Impl z1Impl).imp fun _ k => ⟨k.1, k.2.1, fun _ _ => k.2.2 _ _⟩, (fromBlocksInProof_4 ackBound_2 z1Impl).imp fun _ k => ⟨k.1, k.2.1, fun _ _ => k.2.2 _ _⟩⟩
  · exact (submatrix_mul_equiv _ _ _ (.refl _) _).trans (by simp [fromBlocks_multiply, a1])
  · simp [fromBlocks_multiply, a2]
  · rw [hAddEqFromBlocks, submatrix_mul_equiv]
    exact congrArg (submatrix · P id) l1
  · rw [hAddEqFromBlocks, transpose_submatrix, submatrix_mul_equiv]
    exact congrArg (submatrix · id P) l2Impl
end PureShimura.FixedLocusForms.hMap_24
