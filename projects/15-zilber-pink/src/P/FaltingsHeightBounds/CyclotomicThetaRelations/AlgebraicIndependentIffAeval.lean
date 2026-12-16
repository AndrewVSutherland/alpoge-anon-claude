module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

private def mvPolynomialInProof_1015 {ι : Type} (φ : ℂ ≃+* ℂ) :
    MvPolynomial ι ℂ ≃+* MvPolynomial ι ℂ :=
  RingEquiv.ofRingHom (MvPolynomial.map (φ : ℂ →+* ℂ)) (MvPolynomial.map (φ.symm : ℂ →+* ℂ))
    (by ext <;> simp) (by ext <;> simp)

private def mvPolynomialIdeal_9 {ι : Type} (φ : ℂ ≃+* ℂ) (I : Ideal (MvPolynomial ι ℂ)) :
    MvPolynomial ι ℂ ⧸ I ≃+* MvPolynomial ι ℂ ⧸ Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ)) I :=
  Ideal.quotientEquiv I _ (mvPolynomialInProof_1015 φ) (by congr 1)

private lemma aevalIdentity_897 {ι : Type} (φ : ℂ ≃+* ℂ) (I : Ideal (MvPolynomial ι ℂ))
    {n : ℕ} (v : Fin n → MvPolynomial ι ℂ ⧸ I) (F : MvPolynomial (Fin n) ℂ) :
    aeval (mvPolynomialIdeal_9 φ I ∘ v) F =
      mvPolynomialIdeal_9 φ I (aeval v (F.map (φ.symm : ℂ →+* ℂ))) := by
  have key : (aeval (mvPolynomialIdeal_9 φ I ∘ v)).toRingHom =
      ((mvPolynomialIdeal_9 φ I).toRingHom.comp
        ((aeval v).toRingHom.comp (MvPolynomial.map (φ.symm : ℂ →+* ℂ)))) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, RingHom.coe_comp,
        Function.comp_apply, map_C, RingEquiv.toRingHom_eq_coe]
      rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial ι ℂ) (MvPolynomial ι ℂ ⧸ I),
        IsScalarTower.algebraMap_apply ℂ (MvPolynomial ι ℂ)
          (MvPolynomial ι ℂ ⧸ Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ)) I),
        Ideal.Quotient.algebraMap_eq, Ideal.Quotient.algebraMap_eq, mvPolynomialIdeal_9,
        Ideal.quotientEquiv_mk]
      simp [mvPolynomialInProof_1015]
    · intro i
      simp
  exact congrArg (fun f => f F) key

theorem algebraicIndependentIffAeval : IdealMvPolynomialCondition_51 := by
  intro ι _ φ I n ⟨v, hvImpl⟩
  refine ⟨mvPolynomialIdeal_9 φ I ∘ v, ?_⟩
  rw [algebraicIndependent_iff]
  intro F hF
  rw [aevalIdentity_897, map_eq_zero_iff _ (mvPolynomialIdeal_9 φ I).injective] at hF
  have h0 := hvImpl.eq_zero_of_aeval_eq_zero _ hF
  exact MvPolynomial.map_injective _ φ.symm.injective (by simpa using h0)

end Arithmetic.AbelianHeights
