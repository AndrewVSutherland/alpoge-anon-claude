module

public import P.EllipticGaloisImages.AuxiliaryFunctions.SummableEqExp2

@[expose] public section

namespace LargeGaloisImage.E
open Corollaries hiding matrixZMod_3 DetModularGroupCondition finsuppSingle iccZMod_3 zModFinsuppSingle zModMatrixZMod iccZMod qParamIccZMod qParamIccZMod_2
  icc modularFormDiscriminant_3 iccZMod_2 iccZModIcc mvPowerSeriesSubring zModStdAddChar_2 mvPolynomialInProof_27 univFilter CoreMatrixZModSubringQParamData

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : matrixZMod_3 p}
  {F : CardZModCondition p → matrixZMod_2 p → ℍ → ℂ} {ψ : CardZModCondition p}

theorem DetModularGroupCondition.zModIdentity_48 (H : DetModularGroupCondition t N₀ m₀ c F) (hψ : ψ.subalgebraInProof t)
    (g : SL(2, ℤ)) (τ₂ : ℍ) : ∃ Y : ℝ, ∀ τ₁ : ℍ, Y < τ₁.im →
      qParamIccZMod_2 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ τ₁ (g • τ₂) = qParamIccZMod_2 c ψ m₀ τ₁ τ₂ := by
  obtain ⟨h, -, hPowEqMatrix, differentiableOnEqExp⟩ := H.summableEqExp
  have hdetImpl : (g.1.map ((↑) : ℤ → ZMod p) * ψ).subalgebraInProof t := by
    refine hψ.left ?_
    have h1 : (g.1.map ((↑) : ℤ → ZMod p)).det = ((g.1.det : ℤ) : ZMod p) :=
      ((Int.castRingHom (ZMod p)).map_det g.1).symm
    rw [h1, g.2, Int.cast_one]; exact one_ne_zero
  obtain ⟨Y₁, hCoeffMemExpBound_2⟩ := differentiableOnEqExp ψ hψ τ₂
  obtain ⟨Y₂, hPowBound_84⟩ := differentiableOnEqExp _ hdetImpl (g • τ₂)
  refine ⟨max Y₁ Y₂, fun τ₁ hτ₁ => ?_⟩
  rw [(hPowBound_84 τ₁ (lt_of_le_of_lt (le_max_right _ _) hτ₁)).2,
    (hCoeffMemExpBound_2 τ₁ (lt_of_le_of_lt (le_max_left _ _) hτ₁)).2]
  simp only [hPowEqMatrix ψ hψ g]

end LargeGaloisImage.E
