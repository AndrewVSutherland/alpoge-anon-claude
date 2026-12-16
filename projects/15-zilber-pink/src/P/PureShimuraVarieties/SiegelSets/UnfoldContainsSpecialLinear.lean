import P.PureShimuraVarieties.SiegelSets.SeminormedAddGroupFrequently
import P.PureShimuraVarieties.SiegelSets.UpMax
import P.PureShimuraVarieties.SiegelSets.PolynomialIdentitySubmodule
import P.SiegelSubdomainBounds.SiegelReductionTheory.HcCardFactorial2

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.SiegelSetBounds
open Matrix
open SiegelModularVarieties (matrixInProof_33 submoduleInProof_3)

theorem unfoldContainsSpecialLinear : aevalIdentityEqArithmeticAction := fun κ _ _ R hR hκ Q B P P' Z χ ν e z w d s h0 t => by
  have R1Impl : 1 ≤ R := by unfold ContainsSpecialLinearImpl at hR; omega
  have subsemiringMvPolynomial : (0 : ℝ) < R := by exact_mod_cast R1Impl
  obtain ⟨C, hC, H⟩ := SiegelModularVarieties.hcCardFactorial κ (1 / R) (by positivity) R hR hκ (by rw [one_div, inv_inv])
  have e' : P' * P = 1 := mul_eq_one_comm.1 e
  have e2 : ∀ X : Matrix κ κ ℝ, P * (P' * X) = X := fun X => by rw [← Matrix.mul_assoc, e, Matrix.one_mul]
  have e3Impl : ∀ X : Matrix κ κ ℝ, P'ᵀ * (Pᵀ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, ← transpose_mul, e, transpose_one, Matrix.one_mul]
  have u : IsUnit (Pᵀ * Q * P).det := by
    have := isUnit_det_of_right_inverse e
    rw [det_mul, det_mul, det_transpose]; exact (this.mul d.isUnit).mul this
  have s' : (matrixInProof_33 Z)ᵀ * (Pᵀ * Q * P) = Pᵀ * Q * P * matrixInProof_33 Z := by
    rw [z]
    simp only [transpose_mul, Matrix.mul_assoc, e2, e3Impl]
    rw [← Matrix.mul_assoc _ Q, s, Matrix.mul_assoc]
  have tendstoGtAtTop_2 : (matrixInProof_33 Z * matrixInProof_33 Z).trace ≤ ν := by
    rw [z]
    simp only [Matrix.mul_assoc, e2]
    rwa [trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, e, Matrix.mul_one]
  have B' := H (Pᵀ * Q * P) χ ν {Z} w h0 (fun A h => by
      rw [Set.mem_singleton_iff.1 h, s', trace_mul_comm, Matrix.mul_assoc _ _ (matrixInProof_33 Z), nonsing_inv_mul_cancel_left _ _ u]
      exact tendstoGtAtTop_2) Z rfl
    (Submodule.subset_span ⟨Z, rfl, by rw [Matrix.mul_assoc _⁻¹, s', nonsing_inv_mul_cancel_left _ _ u]⟩)
  have C1 : C ≤ A 1 R := hC.trans (by exact_mod_cast ackBoundLtAckRightLe (k := 5) R1Impl le_rfl)
  exact fun i j => (B' i j).trans (mul_le_mul_of_nonneg_right C1 h0.le)

end PureShimuraBounds.SiegelSetBounds
