module
public import P.ArithmeticVariants.GrowthSteps.Regular
public import P.ArithmeticVariants.GrowthSteps.DomainGtForm
public import P.ArithmeticVariants.GrowthSteps.MvPolynomialCardCondition
public import P.ArithmeticVariants.GrowthSteps.MvPolynomial2

@[expose] public section

noncomputable section
namespace Arithmetic.V.GrowthSteps
open MvPolynomial NumberField AbcStatement Arithmetic.V.EffectiveForm
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst CharZeroPointCondition)
open Fintype (card)
open FinsetProdPowSubTheory InverseInverseMulCancelRightTheory
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (LiftCondition_6.valueNonneg_2)

namespace EtaleVarsRenameTheory

theorem elimIdentity_9 {γ ι κ F : Type} [CommRing F] (c : γ → F) (f : ι → κ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    subst c (rename (Sum.map id f) P) = rename f (subst c P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [map_add, subst] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [subst] at hp
    rcases k with k | k <;> simp [subst, hp]

theorem inlUniv : NumberFieldRelativeInequalityAt_3 := by
  intro σ _ _ r 𝓛 x V A isIntegralInProof_181
  classical
  have hT : ∀ i, Sum.inl (𝓛.e i) ∈ Finset.univ.map (vEqAlgebraicIndependent 𝓛) := fun i =>
    Finset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩
  have hSubmoduleLeH : ∀ i, Sum.inl i ∈ Finset.univ.map (vEqAlgebraicIndependent 𝓛) ↔ i ∈ Finset.univ.map 𝓛.e := fun i => by
    simp [vEqAlgebraicIndependent]
  have hTr : ∀ k, Sum.inr k ∉ Finset.univ.map (vEqAlgebraicIndependent 𝓛) := fun k => by simp [vEqAlgebraicIndependent]
  have hMatrixCardEqRename : ∀ i, subst 𝓛.c (matrixCard 𝓛 (.inl i)) = rename Sum.inl (subst 𝓛.c (𝓛.R i)) := fun i =>
    elimIdentity_9 _ _ _
  have hMvPolynomial_15 : ∀ (y : σ ⊕ Fin r → ℚ) (P : MvPolynomial (𝓛.γ ⊕ σ ⊕ Fin r) ℤ),
      aeval y (subst 𝓛.c P) = derivationInProof_2 𝓛.c y P := fun y P => by
    exact (derivationEqAeval_2 (S := ℚ) 𝓛.c y P).symm
  refine ⟨?_, fun v hvT hvImpl => ?_⟩
  · rintro (i | k) hi
    · beta_reduce
      rw [hMatrixCardEqRename, aeval_rename]
      exact isIntegralInProof_181.etale.1 i (by rwa [← hSubmoduleLeH])
    · beta_reduce
      exact (hMvPolynomial_15 x _).trans (isIntegralInProof_181.zero k)
  have hl : v ∘ Sum.inl = 0 := by
    refine isIntegralInProof_181.etale.2 (v ∘ Sum.inl) (fun l hl => hvT _ ((hSubmoduleLeH l).2 hl)) (fun i hi => ?_)
    have h := hvImpl (.inl i) (by rwa [hSubmoduleLeH])
    beta_reduce at h ⊢
    rw [hMatrixCardEqRename, Fintype.sum_sum_type] at h
    simp only [pderiv_rename Sum.inl_injective, aeval_rename] at h
    have h0 : ∀ k, pderiv (Sum.inr k) (rename Sum.inl (subst 𝓛.c (𝓛.R i)) : MvPolynomial (σ ⊕ Fin r) ℚ) = 0 :=
      fun k => pderiv_eq_zero_of_notMem_vars fun hk => by
        obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (vars_rename _ _ hk)
        exact Sum.inl_ne_inr ha
    simpa [h0] using h
  have hr : v ∘ Sum.inr = 0 := by
    let M : Matrix (Fin r) (Fin r) ℚ := Matrix.of fun j k => aeval x (pderiv (.inr k) (subst 𝓛.c (𝓛.ρ j)))
    have hM : M.det ≠ 0 := by
      have h := isIntegralInProof_181.hAevalNeZero
      rw [matrixDependent, ← AlgHom.coe_toRingHom, RingHom.map_det] at h
      exact h
    refine Matrix.eq_zero_of_mulVec_eq_zero hM (funext fun j => ?_)
    have h := hvImpl (.inr j) (hTr j)
    beta_reduce at h
    rw [Fintype.sum_sum_type] at h
    simp only [show ∀ l, v (.inl l) = 0 from fun l => congrFun hl l, zero_mul, Finset.sum_const_zero,
      zero_add] at h
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.zero_apply]
    rw [← h]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  funext l
  rcases l with l | l
  · exact congrFun hl l
  · exact congrFun hr l

end EtaleVarsRenameTheory
end Arithmetic.V.GrowthSteps
