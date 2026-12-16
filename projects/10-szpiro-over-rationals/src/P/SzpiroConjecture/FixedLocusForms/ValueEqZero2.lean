module
public import P.SzpiroConjecture.FixedLocusForms.MatrixGeneralLinearGroup
public import P.SzpiroConjecture.FixedLocusForms.QExpansionEqZero

@[expose] public section

namespace Corollaries

open AbcStatement Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal
theorem valueEqZero_650 {M p : ℕ} [NeZero p] (hp : p.Prime)
    (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (hf : QExpansionCoeffCondition f a)
    (hT : (⇑f ∣[(2 : ℤ)] matrixGeneralLinearGroup_4 p) ∣[(2 : ℤ)] ModularGroup.T = ⇑f ∣[(2 : ℤ)] matrixGeneralLinearGroup_4 p) :
    a 1 = 0 := by
  have hpos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hPowLeJ_6 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hdetImpl : (matrixGeneralLinearGroup_4 p).det.val = p := by
    simp [Matrix.GeneralLinearGroup.val_det_apply, matrixIdentity_361, Matrix.det_fin_two]
  have hsmulImpl : ∀ z : ℍ, ((matrixGeneralLinearGroup_4 p • z : ℍ) : ℂ) = (z : ℂ) / p := fun z ↦ by
    rw [coe_smul_of_det_pos (hdetImpl ▸ hpos)]
    simp [num, denom, matrixIdentity_361]
  have integerInProof_20 : ∀ z : ℍ,
      (⇑f ∣[(2 : ℤ)] matrixGeneralLinearGroup_4 p) z = f (matrixGeneralLinearGroup_4 p • z) * (p : ℂ)⁻¹ := fun z ↦ by
    rw [ModularForm.slash_apply, hdetImpl]
    simp [σ, hdetImpl, hpos, denom, matrixIdentity_361]
    field_simp
  have hvadd : ∀ τ : ℍ, f ((((1 : ℤ) : ℝ) / p) +ᵥ τ) = f τ := fun τ ↦ by
    let w : ℍ := ⟨(p : ℂ) * τ, by simpa [hpos] using τ.im_pos⟩
    have e1 : matrixGeneralLinearGroup_4 p • w = τ := by
      ext
      rw [hsmulImpl]
      simp [w]
      field_simp
    have e2 : matrixGeneralLinearGroup_4 p • ((1 : ℝ) +ᵥ w) = (((1 : ℤ) : ℝ) / p) +ᵥ τ := by
      ext
      rw [hsmulImpl, coe_vadd, coe_vadd]
      simp [w]
      field_simp
    have hdT : denom (ModularGroup.T : GL (Fin 2) ℝ) (w : ℂ) = 1 := by
      rw [ModularGroup.denom_apply]
      simp [ModularGroup.coe_T]
    have h1 := congrFun hT w
    rw [ModularForm.SL_slash_apply, integerInProof_20, integerInProof_20, modular_T_smul, e1, e2] at h1
    rw [hdT, one_zpow, mul_one] at h1
    exact mul_right_cancel₀ (inv_ne_zero hPowLeJ_6) (by simpa using h1)
  have h₁ := qExpansionEqZero hp f 1 (by exact_mod_cast hp.not_dvd_one) hvadd
  rw [hf 1] at h₁
  exact_mod_cast h₁

end Corollaries
