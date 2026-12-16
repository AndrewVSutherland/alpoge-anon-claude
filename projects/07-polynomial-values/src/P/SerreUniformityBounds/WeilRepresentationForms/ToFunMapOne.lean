module
public import P.SerreUniformityBounds.WeilRepresentationForms.ArithmeticVariantsCondition2

@[expose] public section

namespace Arithmetic.Variants.ModularFormHeights

open UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace ModularFormGammaCondition_4

noncomputable def toFunMapOne_11 (γ : SL(2, ℤ)) : (ℍ × ℂ → ℂ) →ₐ[ℂ] (ℍ × ℂ → ℂ) where
  toFun := arithmeticVariants_13 γ
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem denomDenomNeZeroEq (γ : SL(2, ℤ)) (k : ℕ) (f : ℍ → ℂ) :
    arithmeticVariants_13 γ (polynomialMvPolynomial_14 k f) = polynomialMvPolynomial_14 k (f ∣[(k : ℤ)] γ) := by
  funext x
  have hd : denom γ x.1 ≠ 0 := denom_ne_zero _ _
  simp only [arithmeticVariants_13, polynomialMvPolynomial_14, ModularForm.SL_slash_apply, _root_.zpow_neg, zpow_natCast, div_pow,
    ← ModularGroup.denom_apply]
  field_simp

theorem addIdentity_895 (k : ℕ) (f f' : ℍ → ℂ) : polynomialMvPolynomial_14 k (f + f') = polynomialMvPolynomial_14 k f + polynomialMvPolynomial_14 k f' := by
  funext x; simp [polynomialMvPolynomial_14, mul_add]

theorem modularFormEq (k : ℕ) (c : ℂ) (f : ℍ → ℂ) : polynomialMvPolynomial_14 k (c • f) = c • polynomialMvPolynomial_14 k f := by
  funext x; simp [polynomialMvPolynomial_14]; ring

theorem submoduleSpanInductionMem_2 {ι : Type} (k : ι → ℕ) (g : ι → ℍ → ℂ) (i : ι) {f : ℍ → ℂ}
    (hf : f ∈ Submodule.span ℂ {f : ℍ → ℂ | ∃ j, k j = k i ∧ f = g j}) :
    polynomialMvPolynomial_14 (k i) f ∈ subalgebraInProof_54 k g := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨j, hj, rfl⟩ := hf
    rw [← hj]
    exact Algebra.subset_adjoin ⟨Sum.inl j, rfl⟩
  | zero =>
    have h0 : polynomialMvPolynomial_14 (k i) 0 = 0 := by funext x; simp [polynomialMvPolynomial_14]
    rw [h0]; exact zero_mem _
  | add f f' _ _ hf hf' => rw [addIdentity_895]; exact add_mem hf hf'
  | smul c f _ hf => rw [modularFormEq]; exact Subalgebra.smul_mem _ hf c

theorem modularFormIdentity_10 (γ : SL(2, ℤ)) : (ModularForm.E₄ : ℍ → ℂ) ∣[((4 : ℕ) : ℤ)] γ = ModularForm.E₄ := by
  rw [ModularForm.SL_slash]
  exact SlashInvariantForm.slash_action_eqn ModularForm.E₄ _ ⟨γ, rfl⟩

theorem modularFormIdentity_15 (γ : SL(2, ℤ)) : (ModularForm.E₆ : ℍ → ℂ) ∣[((6 : ℕ) : ℤ)] γ = ModularForm.E₆ := by
  rw [ModularForm.SL_slash]
  exact SlashInvariantForm.slash_action_eqn ModularForm.E₆ _ ⟨γ, rfl⟩

theorem fIdentity_60 {N : ℕ} {k : ℕ} (f : ModularForm (Gamma N) k) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma N) :
    (f : ℍ → ℂ) ∣[(k : ℤ)] γ = f := by
  rw [ModularForm.SL_slash]
  exact SlashInvariantForm.slash_action_eqn f _ (Subgroup.mem_map_of_mem _ hγ)

end ModularFormGammaCondition_4

open ModularFormGammaCondition_4 in
theorem hspanGamma : ModularFormGammaCondition_4 := by
  intro N ι _ k g _ hspanImpl F hF γ
  set A := subalgebraInProof_54 k (fun i => g i)
  have hgen : ∀ j, arithmeticVariants_13 γ (elimModularForm k (fun i => g i) j) ∈ A ∧
      (γ ∈ Gamma N → arithmeticVariants_13 γ (elimModularForm k (fun i => g i) j) = elimModularForm k (fun i => g i) j) := by
    rintro (i | j)
    · simp only [elimModularForm, Sum.elim_inl, denomDenomNeZeroEq]
      exact ⟨submoduleSpanInductionMem_2 k _ i (hspanImpl i γ), fun hγ => by rw [fIdentity_60 _ hγ]⟩
    · fin_cases j
      · have h : elimModularForm k (fun i => g i) (.inr 0) = polynomialMvPolynomial_14 4 ModularForm.E₄ := rfl
        simp only [Fin.zero_eta, h]
        rw [denomDenomNeZeroEq, modularFormIdentity_10]
        exact ⟨Algebra.subset_adjoin ⟨.inr 0, h⟩, fun _ => rfl⟩
      · have h : elimModularForm k (fun i => g i) (.inr 1) = polynomialMvPolynomial_14 6 ModularForm.E₆ := rfl
        simp only [Fin.mk_one, h]
        rw [denomDenomNeZeroEq, modularFormIdentity_15]
        exact ⟨Algebra.subset_adjoin ⟨.inr 1, h⟩, fun _ => rfl⟩
  refine ⟨?_, fun hγ => ?_⟩
  · have hle : A ≤ A.comap (toFunMapOne_11 γ) := Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact (hgen j).1)
    exact hle hF
  · have hle : A ≤ AlgHom.equalizer (toFunMapOne_11 γ) (AlgHom.id ℂ _) :=
      Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact (hgen j).2 hγ)
    exact hle hF

end Arithmetic.Variants.ModularFormHeights
