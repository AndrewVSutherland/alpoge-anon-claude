module

public import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.MatrixSymplecticGroupCondition3
import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.HVHcong

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

private lemma dvdTrans {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : ArithmeticAbelianHeightsCondition_3 4 γ) : ArithmeticAbelianHeightsCondition_3 2 γ := fun i j =>
  dvd_trans ⟨2, by norm_num⟩ (h i j)

private lemma powEqDet_6 (hC : MatrixSymplecticGroupCondition_7) (hV : MatrixSymplecticGroupCondition_25)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    (h4 : ArithmeticAbelianHeightsCondition_3 4 γ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) {s : ℂ}
    (hs : ExpMatrixCondition γ τ s) : s ^ 2 = (matrixInProof_87 γ τ).det := by
  obtain ⟨c, hc⟩ := hC g γ hγ (dvdTrans h4)
  obtain ⟨τ₀, isSymmInProof_32, s₀, hs₀, hSymplecticGroup_5⟩ := hV g γ hγ h4
  have hdetImpl : (matrixInProof_87 γ τ₀).det ≠ 0 :=
    (castToBlocks_2 g γ hγ τ₀ isSymmInProof_32).1.ne_zero
  have hc₀ := hc τ₀ isSymmInProof_32 s₀ hs₀
  rw [hSymplecticGroup_5] at hc₀
  have hc1 : c = 1 := by
    have h0 : (c - 1) * (matrixInProof_87 γ τ₀).det = 0 := by linear_combination -hc₀
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hdetImpl)
  rw [hc τ hτ s hs, hc1, one_mul]

theorem dvdTransCast : ArithmeticAbelianHeightsCondition_148 := by
  intro hC hV g γ hγ h4 τ hτ z
  obtain ⟨s, -, hs⟩ := sDistinct_3 hγ (dvdTrans h4) hτ
  have hsq := powEqDet_6 hC hV hγ h4 hτ hs
  set q := z ⬝ᵥ ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ * (matrixInProof_87 γ τ)⁻¹ᵀ) *ᵥ z
  have hθ : expInProof_18 (matrixInProof_64 γ τ) 0 0 ((matrixInProof_87 γ τ)⁻¹ᵀ *ᵥ z) =
      s * expInProof_18 τ 0 0 z * Complex.exp (Real.pi * I * q) := by
    rw [← hs z, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hexpImpl : Complex.exp (2 * Real.pi * I * q) = Complex.exp (Real.pi * I * q) ^ 2 := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hθ, ← hsq, hexpImpl]
  ring

end Arithmetic.AbelianHeights
