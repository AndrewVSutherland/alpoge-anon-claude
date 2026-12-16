module
public import P.EllipticGaloisImages.AuxiliaryFunctions.ZModIdentity2
public import P.EllipticGaloisImages.AuxiliaryFunctions.ExpEqModularForm
public import P.EllipticGaloisImages.AuxiliaryFunctions.ZModEqModularForm
public import P.EllipticGaloisImages.FrickeFunctions.ModularFormDenomEq

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : matrixZMod_3 p}
  {F : matrixZMod_2 p → matrixZMod_2 p → ℍ → ℂ} {ψ : matrixZMod_2 p}

private lemma zModEqDet (g : SL(2, ℤ)) (ψ : matrixZMod_2 p) :
    (g.1.map ((↑) : ℤ → ZMod p) * ψ).det = ψ.det := by
  have h : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    have h' := (RingHom.map_det (Int.castRingHom (ZMod p)) g.1).symm
    rw [g.2, map_one] at h'
    exact h'
  rw [Matrix.det_mul, h, one_mul]

private lemma DetModularGroupCondition.zModEqIcc (H : DetModularGroupCondition t N₀ m₀ c F) (hψ : ψ.det = t)
    (g : SL(2, ℤ)) : icc c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ = icc c ψ m₀ := by
  unfold icc
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := (H.2.2 ψ hψ).2.2.2.2.2.2.2.1
    (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g) 1 (-((p * k : ℕ) : ℤ) ^ 2) 0
  simpa using h

private lemma qParamIdentity_3 (c : matrixZMod_3 p) (ψ : matrixZMod_2 p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) :
    qParamIccZMod c ψ m₀ τ₁ τ₂ = qParam p τ₁ ^ (-iccZMod 0 c ψ m₀) * qParamIccZMod_2 c ψ m₀ τ₁ τ₂ *
      Complex.exp (-zModMatrixZMod 0 c ψ τ₁) := by
  have he := Complex.exp_ne_zero (zModMatrixZMod 0 c ψ τ₁)
  rw [qParamIccZMod, qParamIccZMod_2, Complex.exp_add, Complex.exp_neg]
  field_simp

private lemma DetModularGroupCondition.qParamIdentity_2 (H : DetModularGroupCondition t N₀ m₀ c F) (ht : t ≠ 0) (hψ : ψ.det = t)
    (τ₁ τ₂ : ℍ) :
    modularFormDiscriminant_3 c ψ m₀ N₀ τ₁ τ₂ = qParam p τ₁ ^ iccZMod_2 c ψ m₀ N₀ *
      (qParamIccZMod_2 c ψ m₀ τ₁ τ₂ ^ 24 * ((p : ℂ) ^ (if ψ 1 0 = 0 then 12 else 0) * modularFormDiscriminant_4 1 ψ τ₂ /
        ModularForm.discriminant τ₂) ^ N₀ / (ModularForm.discriminant τ₁ ^ 2) ^ N₀ /
        (modularFormDiscriminant τ₁ - modularFormDiscriminant τ₂) ^ icc c ψ m₀ /
        (ModularForm.discriminant τ₁ / qParam p τ₁ ^ p) ^ (c ψ 0 0 - 2 * N₀)) := by
  have hU := H.expEqModularForm ht hψ 0 τ₁
  have hT : qParam p τ₁ ≠ 0 := Complex.exp_ne_zero _
  have hΔ₁ := ModularForm.discriminant_ne_zero τ₁
  have hValueNeZero_20 := ModularForm.discriminant_ne_zero τ₂
  have hE : (ModularForm.discriminant τ₁ / qParam p τ₁ ^ p) ^ (c ψ 0 0 - 2 * N₀) ≠ 0 :=
    zpow_ne_zero _ (div_ne_zero hΔ₁ (pow_ne_zero _ hT))
  generalize (ModularForm.discriminant τ₁ / qParam p τ₁ ^ p) ^ (c ψ 0 0 - 2 * N₀) = E at hU hE ⊢
  have he := Complex.exp_ne_zero (zModMatrixZMod 0 c ψ τ₁)
  have hP : (p : ℂ) ^ (if ψ 1 0 = 0 then 12 * N₀ else 0) =
      ((p : ℂ) ^ (if ψ 1 0 = 0 then 12 else 0)) ^ N₀ := by
    split_ifs <;> simp [pow_mul]
  have zModCastHom_3 : Complex.exp (24 * zModMatrixZMod 0 c ψ τ₁) = Complex.exp (zModMatrixZMod 0 c ψ τ₁) ^ 24 := by
    rw [← Complex.exp_nat_mul]
    norm_num
  have hM : qParam p τ₁ ^ iccZMod_2 c ψ m₀ N₀ =
      qParam p τ₁ ^ (N₀ * (corollariesInProof_8 ψ + p)) / (qParam p τ₁ ^ iccZMod 0 c ψ m₀) ^ 24 := by
    have hn : (N₀ : ℤ) * ((corollariesInProof_8 ψ : ℤ) + p) = ((N₀ * (corollariesInProof_8 ψ + p) : ℕ) : ℤ) := by
      push_cast
      ring
    rw [iccZMod_2, zpow_sub₀ hT, hn, zpow_natCast,
      show (24 : ℤ) * iccZMod 0 c ψ m₀ = iccZMod 0 c ψ m₀ * ((24 : ℕ) : ℤ) by
        push_cast
        ring,
      _root_.zpow_mul, zpow_natCast]
  have hn : qParam p τ₁ ^ (N₀ * (corollariesInProof_8 ψ + p)) =
      (modularFormDiscriminant_4 0 ψ τ₁ * ModularForm.discriminant τ₁) ^ N₀ * E /
        Complex.exp (zModMatrixZMod 0 c ψ τ₁) ^ 24 := by
    rw [← hU, zModCastHom_3]
    field_simp
  have hA : qParam p τ₁ ^ iccZMod 0 c ψ m₀ ≠ 0 := zpow_ne_zero _ hT
  rw [modularFormDiscriminant_3, qParamIdentity_3, hP, hM, hn, _root_.zpow_neg, Complex.exp_neg]
  generalize (modularFormDiscriminant τ₁ - modularFormDiscriminant τ₂) ^ icc c ψ m₀ = J
  generalize qParam p τ₁ ^ iccZMod 0 c ψ m₀ = A at hA ⊢
  simp only [div_eq_mul_inv _ J]
  generalize J⁻¹ = K
  have key : ModularForm.discriminant τ₁ ^ (N₀ * 2) * (ModularForm.discriminant τ₁)⁻¹ ^ N₀ =
      ModularForm.discriminant τ₁ ^ N₀ := by
    rw [pow_mul', ← mul_pow, sq, mul_assoc, mul_inv_cancel₀ hΔ₁, mul_one]
  field_simp
  linear_combination ((p : ℂ) ^ ((if ψ 1 0 = 0 then 12 else 0) * N₀) * qParamIccZMod_2 c ψ m₀ τ₁ τ₂ ^ 24 *
    modularFormDiscriminant_4 0 ψ τ₁ ^ N₀ * modularFormDiscriminant_4 1 ψ τ₂ ^ N₀ * (ModularForm.discriminant τ₂)⁻¹ ^ N₀ * K) * key

theorem DetModularGroupCondition.existsZModQParam (H : DetModularGroupCondition t N₀ m₀ c F) (ht : t ≠ 0)
    (hψ : ψ.det = t) (g : SL(2, ℤ)) (τ₂ : ℍ) : ∃ Y : ℝ, ∀ τ₁ : ℍ, Y < τ₁.im →
      modularFormDiscriminant_3 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ τ₁ (g • τ₂) =
        qParam p τ₁ ^ (iccZMod_2 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ -
          iccZMod_2 c ψ m₀ N₀) * modularFormDiscriminant_3 c ψ m₀ N₀ τ₁ τ₂ := by
  obtain ⟨Y, hY⟩ := H.zModIdentity_48 hψ g τ₂
  refine ⟨Y, fun τ₁ hτ₁ => ?_⟩
  have hψ' : (g.1.map ((↑) : ℤ → ZMod p) * ψ).det = t := (zModEqDet g ψ).trans hψ
  have hT : qParam p τ₁ ≠ 0 := Complex.exp_ne_zero _
  have h0 : c (g.1.map ((↑) : ℤ → ZMod p) * ψ) 0 0 = c ψ 0 0 := by
    simpa using (H.2.2 ψ hψ).2.2.2.2.2.2.2.1
      (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g) 1 0 0
  rw [H.qParamIdentity_2 ht hψ', H.qParamIdentity_2 ht hψ, h0, hY τ₁ hτ₁,
    zModEqModularForm (hψ ▸ ht) g τ₂, modularFormDenomEq, H.zModEqIcc hψ g, ← mul_assoc,
    ← zpow_add₀ hT, sub_add_cancel]

end Corollaries
