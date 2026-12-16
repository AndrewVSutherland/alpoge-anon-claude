module
public import P.SerreUniformityBounds.WeilRepresentationForms.ArithmeticVariantsCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.Variants.ModularFormHeights.ArithmeticVariantsCondition_72

open Corollaries UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm

def arithmeticVariants_33 (γ : SL(2, ℤ)) (τ : ℍ) : ℂ := ((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)

lemma denomIdentity_2 (γ : SL(2, ℤ)) (τ : ℍ) :
    denom (γ : GL (Fin 2) ℝ) τ = arithmeticVariants_33 γ τ := by
  simp [arithmeticVariants_33, ModularGroup.denom_apply]

lemma valueNeZero_385 (γ : SL(2, ℤ)) (τ : ℍ) : arithmeticVariants_33 γ τ ≠ 0 := by
  rw [← denomIdentity_2]
  exact denom_ne_zero _ τ

lemma mulIdentity_940 (α β : SL(2, ℤ)) (τ : ℍ) :
    arithmeticVariants_33 (α * β) τ = arithmeticVariants_33 α (β • τ) * arithmeticVariants_33 β τ := by
  have hβ := valueNeZero_385 β τ
  have hz : ((β • τ : ℍ) : ℂ) * arithmeticVariants_33 β τ = ((β 0 0 : ℤ) : ℂ) * τ + ((β 0 1 : ℤ) : ℂ) := by
    rw [coe_specialLinearGroup_apply]
    simp only [arithmeticVariants_33] at hβ ⊢
    simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
    exact div_mul_cancel₀ _ hβ
  simp only [arithmeticVariants_33, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Int.cast_add, Int.cast_mul] at hz ⊢
  linear_combination (-((α 1 0 : ℤ) : ℂ)) * hz

lemma arithmeticVariantsIdentity (γ : SL(2, ℤ)) (F : ℍ × ℂ → ℂ) (x : ℍ × ℂ) :
    arithmeticVariants_13 γ F x = F (γ • x.1, x.2 / arithmeticVariants_33 γ x.1) := rfl

lemma arithmeticVariantsEqF (F : ℍ × ℂ → ℂ) : arithmeticVariants_13 1 F = F := by
  funext x
  simp [arithmeticVariantsIdentity, arithmeticVariants_33]

lemma mulIdentity_1446 (α β : SL(2, ℤ)) (F : ℍ × ℂ → ℂ) :
    arithmeticVariants_13 (α * β) F = arithmeticVariants_13 β (arithmeticVariants_13 α F) := by
  funext x
  simp only [arithmeticVariantsIdentity, mul_smul, mulIdentity_940, div_div, mul_comm]

end Arithmetic.Variants.ModularFormHeights.ArithmeticVariantsCondition_72

namespace Arithmetic.Variants.ModularFormHeights

open Corollaries UpperHalfPlane Matrix CongruenceSubgroup ArithmeticVariantsCondition_72
open scoped MatrixGroups ModularForm

theorem hspanHstab : ArithmeticVariantsCondition_72 := by
  intro hconstInProof hdiscInProof_3 hInv circleMapInProof_8 N ι _ k g σ u hN hk hspanImpl hσ c₄ c₆ τ τ' μ μ' hmodImpl discriminantInProof_6
  have hstab : ∀ F ∈ subalgebraInProof_54 k (fun i => g i), ∀ γ : SL(2, ℤ),
      arithmeticVariants_13 γ F ∈ subalgebraInProof_54 k (fun i => g i) ∧ (γ ∈ Gamma N → arithmeticVariants_13 γ F = F) :=
    hdiscInProof_3 N ι k g hN hspanImpl
  let B := subalgebraInProof_54 k (fun i => g i)
  let action : MulSemiringAction SL(2, ℤ) B :=
    { smul := fun γ b => ⟨arithmeticVariants_13 γ⁻¹ b, (hstab b b.2 γ⁻¹).1⟩
      one_smul := fun b => Subtype.ext (by
        change arithmeticVariants_13 1⁻¹ (b : ℍ × ℂ → ℂ) = b
        rw [inv_one, arithmeticVariantsEqF])
      mul_smul := fun α β b => Subtype.ext (by
        change arithmeticVariants_13 (α * β)⁻¹ (b : ℍ × ℂ → ℂ) = arithmeticVariants_13 α⁻¹ (arithmeticVariants_13 β⁻¹ b)
        rw [_root_.mul_inv_rev, mulIdentity_1446])
      smul_zero := fun _ => rfl
      smul_add := fun _ _ _ => rfl
      smul_one := fun _ => rfl
      smul_mul := fun _ _ _ => rfl }
  have : SMulCommClass SL(2, ℤ) ℂ B := ⟨fun _ _ _ => rfl⟩
  have : NeZero N := ⟨by omega⟩
  have hsmulImpl : ∀ (γ : SL(2, ℤ)) (b : B), ((γ • b : B) : ℍ × ℂ → ℂ) = arithmeticVariants_13 γ⁻¹ b := fun _ _ => rfl
  obtain ⟨φ, hφ, hToAffine_2, hToAffine⟩ := circleMapInProof_8 N ι k g σ u τ μ hN hk hσ
  let ψ : B →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ : ℍ × ℂ => ℂ) (τ', μ')).comp B.val
  have hψ : ∀ b : B, ψ b = (b : ℍ × ℂ → ℂ) (τ', μ') := fun _ => rfl
  have htrivImpl : ∀ h ∈ Gamma N, ∀ b : B, h • b = b := fun h hh b =>
    Subtype.ext ((hstab b b.2 h⁻¹).2 (inv_mem hh))
  have hagreeImpl : ∀ b : B, (∀ γ : SL(2, ℤ), γ • b = b) → φ b = ψ b := by
    intro b hb
    have hfix : ∀ γ : SL(2, ℤ), arithmeticVariants_13 γ (b : ℍ × ℂ → ℂ) = b := fun γ => by
      simpa [hsmulImpl] using congrArg Subtype.val (hb γ⁻¹)
    have hmem := hInv N ι k g hN b b.2 hfix
    let s : Set B := {subalgebraInProof_90 k (fun i => g i) (.inr 0), subalgebraInProof_90 k (fun i => g i) (.inr 1)}
    have himgImpl : B.val '' s = {polynomialMvPolynomial_14 4 ModularForm.E₄, polynomialMvPolynomial_14 6 ModularForm.E₆} := by
      simp [s, subalgebraInProof_90, elimModularForm]
    rw [← himgImpl, Algebra.adjoin_image] at hmem
    obtain ⟨c, hc, hcb⟩ := hmem
    have hCoeffDistinct_2 : c = b := Subtype.val_injective hcb
    subst hCoeffDistinct_2
    have hle : Algebra.adjoin ℂ s ≤ AlgHom.equalizer φ ψ := by
      refine Algebra.adjoin_le ?_
      rintro _ (rfl | rfl)
      · change φ _ = ψ _
        rw [hToAffine_2, hψ, ← hmodImpl.2.1, discriminantInProof_6.2.1]
        simp [subalgebraInProof_90, elimModularForm, polynomialMvPolynomial_14]
      · change φ _ = ψ _
        rw [hToAffine, hψ, ← hmodImpl.2.2, discriminantInProof_6.2.2]
        simp [subalgebraInProof_90, elimModularForm, polynomialMvPolynomial_14]
    exact hle hc
  obtain ⟨γ, hγ⟩ := hconstInProof SL(2, ℤ) (Gamma N) B φ ψ inferInstance htrivImpl hagreeImpl
  refine ⟨γ, fun i => ?_⟩
  have hvalImpl := hγ (γ⁻¹ • subalgebraInProof_90 k (fun i => g i) (.inl (u i)))
  rw [smul_inv_smul, hφ, hψ, hsmulImpl, inv_inv, arithmeticVariantsIdentity] at hvalImpl
  rw [hvalImpl]
  simp only [subalgebraInProof_90, elimModularForm, Sum.elim_inl, polynomialMvPolynomial_14, ModularForm.SL_slash_apply, hk]
  rw [show denom (SpecialLinearGroup.toGL ((SpecialLinearGroup.map (Int.castRingHom ℝ)) γ)) τ' =
      arithmeticVariants_33 γ τ' from denomIdentity_2 γ τ', _root_.zpow_neg, zpow_natCast, div_pow,
    div_eq_mul_inv]
  ring

end Arithmetic.Variants.ModularFormHeights
