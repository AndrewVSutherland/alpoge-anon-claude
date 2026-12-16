module
public import P.SerreUniformityBounds.WeilRepresentationForms.ArithmeticVariantsCondition2

@[expose] public section

namespace Arithmetic.Variants.ModularFormHeights

open Corollaries AbcStatement UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

namespace ArithmeticVariantsCondition_63

noncomputable def qExpansionInProof {ι : Type} (k : ι → ℕ) (g : ι → ℍ → ℂ) (σ : ℂ ≃+* ℂ) (u : Equiv.Perm ι)
    (x : ℍ × ℂ) (j : ι ⊕ Fin 2) : ℂ :=
  σ (elimModularForm k g (Sum.map (⇑u⁻¹) id j) x)

theorem mvPolynomialIdentity_543 {ι : Type} (k : ι → ℕ) (g : ι → ℍ → ℂ) (σ : ℂ ≃+* ℂ) (u : Equiv.Perm ι)
    (x : ℍ × ℂ) (P : MvPolynomial (ι ⊕ Fin 2) ℂ) :
    MvPolynomial.aeval (qExpansionInProof k g σ u x) P =
      σ (MvPolynomial.aeval (elimModularForm k g)
        (MvPolynomial.rename (Sum.map (⇑u⁻¹) id) (P.map (σ.symm : ℂ →+* ℂ))) x) := by
  have key : (MvPolynomial.aeval (qExpansionInProof k g σ u x) : MvPolynomial (ι ⊕ Fin 2) ℂ →ₐ[ℂ] ℂ).toRingHom =
      (σ : ℂ →+* ℂ).comp ((Pi.evalRingHom (fun _ : ℍ × ℂ => ℂ) x).comp
        ((MvPolynomial.aeval (elimModularForm k g)).toRingHom.comp
          ((MvPolynomial.rename (Sum.map (⇑u⁻¹) id)).toRingHom.comp
            (MvPolynomial.map (σ.symm : ℂ →+* ℂ))))) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp
    · intro j
      simp [qExpansionInProof]
  exact congrArg (fun F : MvPolynomial (ι ⊕ Fin 2) ℂ →+* ℂ => F P) key

theorem mvPolynomialEqZero_110 (hIndepGt_2 : ModularFormGammaCondition_2) {N : ℕ} {ι : Type} [Fintype ι] {k : ι → ℕ}
    {g : ∀ i, ModularForm (Gamma N) (k i)} {σ : ℂ ≃+* ℂ} {u : Equiv.Perm ι} (x : ℍ × ℂ) (hN : 1 ≤ N)
    (hk : ∀ i, k (u i) = k i)
    (hcoeff : ∀ i m, σ ((qExpansion N (g i)).coeff m) = (qExpansion N (g (u i))).coeff m)
    {P : MvPolynomial (ι ⊕ Fin 2) ℂ} (hP : MvPolynomial.aeval (elimModularForm k fun i => g i) P = 0) :
    MvPolynomial.aeval (qExpansionInProof k (fun i => g i) σ u x) P = 0 := by
  have hk' : ∀ i, k (u⁻¹ i) = k i := fun i => by
    simpa using (hk (u⁻¹ i)).symm
  have hg : ∀ a b, a = b → ∀ m, (qExpansion N (g a)).coeff m = (qExpansion N (g b)).coeff m := by
    rintro a b rfl m
    rfl
  have hQExpansionIdentity_2 : ∀ i m, σ.symm ((qExpansion N (g i)).coeff m) = (qExpansion N (g (u⁻¹ i))).coeff m := by
    intro i m
    rw [RingEquiv.symm_apply_eq, hcoeff]
    exact hg _ _ (by simp) m
  have h := hIndepGt_2 N ι k g σ.symm u⁻¹ hN hk' hQExpansionIdentity_2 P hP
  rw [mvPolynomialIdentity_543]
  rw [h]
  simp

end ArithmeticVariantsCondition_63

open ArithmeticVariantsCondition_63 in
theorem hcoeffMvPolynomial : ArithmeticVariantsCondition_63 := by
  intro hIndepGt_2 N ι _ k g σ u τ μ hN hk hcoeff
  set rangeEqTop := elimModularForm k fun i => g i
  let Φ : MvPolynomial (ι ⊕ Fin 2) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval (qExpansionInProof k (fun i => g i) σ u (τ, μ))
  have hA : subalgebraInProof_54 k (fun i => g i) = (MvPolynomial.aeval rangeEqTop).range :=
    Algebra.adjoin_range_eq_range_aeval ℂ rangeEqTop
  let f : MvPolynomial (ι ⊕ Fin 2) ℂ →ₐ[ℂ] subalgebraInProof_54 k (fun i => g i) :=
    (Subalgebra.equivOfEq _ _ hA).symm.toAlgHom.comp (MvPolynomial.aeval rangeEqTop).rangeRestrict
  have hf : Function.Surjective f :=
    (Subalgebra.equivOfEq _ _ hA).symm.surjective.comp (MvPolynomial.aeval rangeEqTop).rangeRestrict_surjective
  have hvalImpl : ∀ P, (f P : ℍ × ℂ → ℂ) = MvPolynomial.aeval rangeEqTop P := fun P => rfl
  have hkerImpl : RingHom.ker f.toRingHom ≤ RingHom.ker Φ.toRingHom := by
    intro P hP
    rw [RingHom.mem_ker] at hP ⊢
    have h0 : MvPolynomial.aeval rangeEqTop P = 0 := by
      rw [← hvalImpl]
      exact congrArg Subtype.val hP
    exact mvPolynomialEqZero_110 hIndepGt_2 (τ, μ) hN hk hcoeff h0
  let ψ := AlgHom.liftOfSurjective f hf Φ hkerImpl
  have hgen : ∀ j, ψ (subalgebraInProof_90 k (fun i => g i) j) = qExpansionInProof k (fun i => g i) σ u (τ, μ) j := by
    intro j
    have he : subalgebraInProof_90 k (fun i => g i) j = f (MvPolynomial.X j) := by
      apply Subtype.ext
      rw [hvalImpl]
      simp [subalgebraInProof_90, rangeEqTop]
    rw [he, AlgHom.liftOfSurjective_apply]
    simp [Φ]
  refine ⟨ψ, fun i => ?_, ?_, ?_⟩
  · rw [hgen]; simp [qExpansionInProof, elimModularForm, polynomialMvPolynomial_14]
  · rw [hgen]; simp [qExpansionInProof, elimModularForm, polynomialMvPolynomial_14]
  · rw [hgen]; simp [qExpansionInProof, elimModularForm, polynomialMvPolynomial_14]

end Arithmetic.Variants.ModularFormHeights
