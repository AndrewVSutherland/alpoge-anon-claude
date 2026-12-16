import P.AbcRelativeForms.TowerExponentBounds.Tangent

noncomputable section
namespace Arithmetic.RelativeForm.PderivCInrInjectiveTheory
open MvPolynomial Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.RelativeForm.PderivXSubstitutionTheory
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)

variable {k : Type} [Field k] {d N : ℕ} {𝓛 : IsAlgClosedCharZeroCondition_2 (Fin d) 0} {a : Fin d → k} (ξ : Fin N → MvPolynomial (Fin d) ℤ)

omit [Field k] in
theorem aevalIdentity_152 {ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (x w : ι → k) (n : ι) :
    ∑ l, aeval x (pderiv l (X n : MvPolynomial ι ℤ)) * w l = w n := by
  simp [pderiv_X, Pi.single_apply]

omit [Field k] in
theorem derivationPderivIdentity_2 {γ ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (c : γ → k) (x w : ι → k) (n : ι) :
    derivationPderiv c x w (X (.inr n) : MvPolynomial (γ ⊕ ι) ℤ) = w n := by
  classical
  simp [derivationPderiv, pderiv_X, Pi.single_apply]

theorem derivationPderivEqDerivation (c : 𝓛.γ → k) (w : ArithmeticRelativeFormCarrier 𝓛 a ξ → k) (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) :
    derivationPderiv c (valuationIdentity_4 𝓛 a ξ) w (lift 𝓛 a ξ P) =
      ∑ m, derivationInProof_2 c a (pderiv (.inr m) P) * ∑ l, aeval (valuationIdentity_4 𝓛 a ξ) (pderiv l (coordImpl 𝓛 a ξ m)) * w l := by
  classical
  have hvImpl : (fun n => derivationInProof_2 c (valuationIdentity_4 𝓛 a ξ)
      (Sum.elim (fun g => X (.inl g)) (fun l => rename .inr (coordImpl 𝓛 a ξ l)) n : MvPolynomial _ ℤ)) =
      Sum.elim c a := by
    simp only [derivationEqAeval]
    exact aevalEqElim 𝓛 a ξ c
  rw [lift, derivationPderivEqAeval, hvImpl, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, derivationPderivEqZero_2, mul_zero, Finset.sum_const_zero, zero_add,
    derivationPderivEqAeval_2, derivationEqAeval]

theorem aevalIdentity_367 {v : Matrix (Fin 𝓛.s) (Fin d) k} (hvImpl : ∀ i j, v i (𝓛.e j) = if i = j then 1 else 0)
    (i : Fin 𝓛.s) (m : Fin d) :
    ∑ l, aeval (valuationIdentity_4 𝓛 a ξ) (pderiv l (coordImpl 𝓛 a ξ m)) * tangentImpl 𝓛 a ξ v i l = v i m := by
  by_cases h : m ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    rw [coordEqInl, aevalIdentity_152, hvImpl]
    rfl
  · rw [coordEqMvPolynomial 𝓛 a ξ ⟨m, h⟩]
    simp only [map_sub, pderiv_C, sub_zero, mvPolynomialInProof_197, aevalIdentity_152, tangentImpl, Sum.elim_inr,
      Equiv.apply_symm_apply, variantsInProof]

theorem derivationEqAeval_5 (c : 𝓛.γ → k) (Q : MvPolynomial (Fin d) ℤ) (m : Fin d) :
    derivationInProof_2 c a (pderiv (.inr m) (rename .inr Q : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ)) = aeval a (pderiv m Q) := by
  rw [pderiv_rename Sum.inr_injective, derivationEqAeval, aeval_rename]
  rfl

theorem derivationPderivEqZero (c : 𝓛.γ → k) {v : Matrix (Fin 𝓛.s) (Fin d) k} (hvImpl : UnivDerivationCondition 𝓛 c a v)
    (i : Fin 𝓛.s) (δ : VariantsImpl 𝓛 a ξ) : derivationPderiv c (valuationIdentity_4 𝓛 a ξ) (tangentImpl 𝓛 a ξ v i) (matrixCard 𝓛 a ξ δ) = 0 := by
  classical
  rcases δ with u | _ | z
  · rw [matrixCard, derivationPderivEqDerivation]
    simp only [aevalIdentity_367 ξ hvImpl.1]
    exact hvImpl.2 i u.1 u.2
  · rw [matrixCard, derivationPderivIdentity, derivationPderivEqZero_3, mvPolynomialInProof_197, rename_X, derivationPderivIdentity_2]
    simp [tangentImpl, variantsInProof]
  · rw [matrixCard, derivationPderivIdentity, derivationPderivEqDerivation, mvPolynomialInProof_197, rename_X, derivationPderivIdentity_2]
    simp only [aevalIdentity_367 ξ hvImpl.1, derivationEqAeval_5]
    simp [tangentImpl, variantsInProof]

end Arithmetic.RelativeForm.PderivCInrInjectiveTheory
