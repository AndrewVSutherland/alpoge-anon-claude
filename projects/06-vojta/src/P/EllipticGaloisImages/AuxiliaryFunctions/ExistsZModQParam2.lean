module

public import P.EllipticGaloisImages.AuxiliaryFunctions.ZModIdentity3
public import P.EllipticGaloisImages.AuxiliaryFunctions.ExpEqModularForm2
public import P.EllipticGaloisImages.AuxiliaryFunctions.ZModEqModularForm
public import P.EllipticGaloisImages.FrickeFunctions.ModularFormDenomEq

@[expose] public section

namespace LargeGaloisImage.E
open Corollaries hiding matrixZMod_3 DetModularGroupCondition finsuppSingle iccZMod_3 zModFinsuppSingle zModMatrixZMod iccZMod qParamIccZMod qParamIccZMod_2
  icc modularFormDiscriminant_3 iccZMod_2 iccZModIcc mvPowerSeriesSubring zModStdAddChar_2 mvPolynomialInProof_27 univFilter CoreMatrixZModSubringQParamData

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : matrixZMod_3 p}
  {F : CardZModCondition p → matrixZMod_2 p → ℍ → ℂ} {ψ : CardZModCondition p}

theorem CardZModCondition.subalgebraInProof.idealInProof (hψ : ψ.subalgebraInProof t) (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p) * ψ).subalgebraInProof t := by
  have h : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    have h' := (RingHom.map_det (Int.castRingHom (ZMod p)) g.1).symm
    rw [g.2, map_one] at h'
    exact h'
  exact hψ.left (h ▸ one_ne_zero)

private lemma DetModularGroupCondition.zModEqIcc (H : DetModularGroupCondition t N₀ m₀ c F) (hψ : ψ.subalgebraInProof t)
    (g : SL(2, ℤ)) : icc c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ = icc c ψ m₀ := by
  unfold icc
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := (H.2.2 ψ hψ).2.2.2.2.2.2.2.1
    (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g) 1 (-((p * k : ℕ) : ℤ) ^ 2) 0
  simpa using h

private lemma qParamIdentity_3 (c : matrixZMod_3 p) (ψ : CardZModCondition p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) :
    qParamIccZMod c ψ m₀ τ₁ τ₂ = qParam p τ₁ ^ (-iccZMod 0 c ψ m₀) * qParamIccZMod_2 c ψ m₀ τ₁ τ₂ *
      Complex.exp (-zModMatrixZMod 0 c ψ τ₁) := by
  have he := Complex.exp_ne_zero (zModMatrixZMod 0 c ψ τ₁)
  rw [qParamIccZMod, qParamIccZMod_2, Complex.exp_add, Complex.exp_neg]
  field_simp

theorem DetModularGroupCondition.qParamIdentity_2 (H : DetModularGroupCondition t N₀ m₀ c F) (hψ : ψ.subalgebraInProof t) (τ₁ τ₂ : ℍ) :
    modularFormDiscriminant_3 c ψ m₀ N₀ τ₁ τ₂ = qParam p τ₁ ^ iccZMod_2 c ψ m₀ N₀ *
      (qParamIccZMod_2 c ψ m₀ τ₁ τ₂ ^ 24 * ((p : ℂ) ^ (12 * coeffEqSupport 0 c ψ none) * qParamInProof 1 c ψ N₀ τ₂) *
        ((p : ℂ) ^ (12 * ext 0 ψ N₀ none) * zModMatrix_3 (ext 0 ψ N₀) τ₁) / (modularFormDiscriminant τ₁ - modularFormDiscriminant τ₂) ^ icc c ψ m₀ /
        (ModularForm.discriminant τ₁ / qParam p τ₁ ^ p) ^ c ψ 0 0) := by
  have hU := H.expEqModularForm hψ τ₁
  have hT : qParam p τ₁ ≠ 0 := Complex.exp_ne_zero _
  have hE := zpow_ne_zero (c ψ 0 0) (div_ne_zero (ModularForm.discriminant_ne_zero τ₁) (pow_ne_zero p hT))
  have he := Complex.exp_ne_zero (zModMatrixZMod 0 c ψ τ₁)
  have zModCastHom_3 : Complex.exp (24 * zModMatrixZMod 0 c ψ τ₁) = Complex.exp (zModMatrixZMod 0 c ψ τ₁) ^ 24 := by
    rw [← Complex.exp_nat_mul]
    norm_num
  have hA : qParam p τ₁ ^ iccZMod 0 c ψ m₀ ≠ 0 := zpow_ne_zero _ hT
  rw [modularFormDiscriminant_3, qParamIdentity_3, iccZMod_2, zpow_sub₀ hT, mul_comm (24 : ℤ), _root_.zpow_mul, zpow_ofNat,
    _root_.zpow_neg, Complex.exp_neg, qParamInProof, addEqMul_36, ← (div_eq_iff hE).2 hU, zModCastHom_3]
  generalize (ModularForm.discriminant τ₁ / qParam p τ₁ ^ p) ^ c ψ 0 0 = E at hE ⊢
  generalize (modularFormDiscriminant τ₁ - modularFormDiscriminant τ₂) ^ icc c ψ m₀ = J
  generalize qParam p τ₁ ^ iccZMod 0 c ψ m₀ = A at hA ⊢
  simp only [div_eq_mul_inv _ J]
  generalize J⁻¹ = K
  field_simp

theorem DetModularGroupCondition.existsZModQParam (H : DetModularGroupCondition t N₀ m₀ c F) (_ht : t ≠ 0)
    (hψ : ψ.subalgebraInProof t) (g : SL(2, ℤ)) (τ₂ : ℍ) : ∃ Y : ℝ, ∀ τ₁ : ℍ, Y < τ₁.im →
      modularFormDiscriminant_3 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ τ₁ (g • τ₂) =
        qParam p τ₁ ^ (iccZMod_2 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ -
          iccZMod_2 c ψ m₀ N₀) * modularFormDiscriminant_3 c ψ m₀ N₀ τ₁ τ₂ := by
  obtain ⟨Y, hY⟩ := H.zModIdentity_48 hψ g τ₂
  refine ⟨Y, fun τ₁ hτ₁ => ?_⟩
  have hψ' : (g.1.map ((↑) : ℤ → ZMod p) * ψ).subalgebraInProof t := hψ.idealInProof g
  have hT : qParam p τ₁ ≠ 0 := Complex.exp_ne_zero _
  have h0 : c (g.1.map ((↑) : ℤ → ZMod p) * ψ) 0 0 = c ψ 0 0 := by
    simpa using (H.2.2 ψ hψ).2.2.2.2.2.2.2.1
      (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g) 1 0 0
  rw [H.qParamIdentity_2 hψ', H.qParamIdentity_2 hψ, h0, hY τ₁ hτ₁,
    H.zModEqPow_3 hψ g τ₂, fEqG_2 (g := g.1.map ((↑) : ℤ → ZMod p)) (by simp [LargeGaloisImage.H.polynomialIdentityEqDet]), modularFormDenomEq, H.zModEqIcc hψ g, ← mul_assoc (qParam p τ₁ ^ (_ : ℤ)),
    ← zpow_add₀ hT, sub_add_cancel]

end LargeGaloisImage.E
