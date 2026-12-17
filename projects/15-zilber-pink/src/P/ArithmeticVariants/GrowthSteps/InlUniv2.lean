import P.ArithmeticVariants.GrowthSteps.ArithmeticVariantsCondition5
import P.ArithmeticVariants.GrowthSteps.InlUniv

noncomputable section
namespace Arithmetic.Variants.PointsImpl.HeightTransferCondition_2
open MvPolynomial NumberField AbcStatement Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps Arithmetic.V.GrowthSteps.InverseInverseMulCancelRightTheory
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)
open Arithmetic.V.GrowthSteps.EtaleVarsRenameTheory (elimIdentity_9)
open Arithmetic.RelativeForm (EtalePointTangentFrames)

private theorem aevalEqDerivation_7 {γ ι F : Type} [Field F] (c : γ → F) (y : ι → F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : aeval y (subst c P) = derivationInProof_2 c y P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst, derivationInProof_2]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [subst] at hp
    simp only [subst, map_mul, aeval_X, hp]
    rcases k with k | k <;> simp [derivationInProof_2]

theorem inlUniv : NumberFieldRelativeInequalityAt_3 := by
  intro F _ _ σ _ _ r 𝓛 c₀ x V A isIntegralInProof_181
  classical
  have hSubmoduleLeH : ∀ i, Sum.inl i ∈ Finset.univ.map (vEqAlgebraicIndependent 𝓛) ↔ i ∈ Finset.univ.map 𝓛.e := fun i => by
    simp [vEqAlgebraicIndependent]
  have hTr : ∀ k, Sum.inr k ∉ Finset.univ.map (vEqAlgebraicIndependent 𝓛) := fun k => by simp [vEqAlgebraicIndependent]
  have hMatrixCardEqRename : ∀ i, subst c₀ (matrixCard 𝓛 (.inl i)) = rename Sum.inl (subst c₀ (𝓛.R i)) := fun i =>
    elimIdentity_9 _ _ _
  refine ⟨?_, fun v hvT hvImpl => ?_⟩
  · rintro (i | k) hi
    · beta_reduce
      rw [hMatrixCardEqRename, aeval_rename]
      exact isIntegralInProof_181.etale.1 i (by rwa [← hSubmoduleLeH])
    · beta_reduce
      exact (aevalEqDerivation_7 c₀ x _).trans (isIntegralInProof_181.zero k)
  have hl : v ∘ Sum.inl = 0 := by
    refine isIntegralInProof_181.etale.2 (v ∘ Sum.inl) (fun l hl => hvT _ ((hSubmoduleLeH l).2 hl)) (fun i hi => ?_)
    have h := hvImpl (.inl i) (by rwa [hSubmoduleLeH])
    beta_reduce at h ⊢
    rw [hMatrixCardEqRename, Fintype.sum_sum_type] at h
    simp only [pderiv_rename Sum.inl_injective, aeval_rename] at h
    have h0 : ∀ k, pderiv (Sum.inr k) (rename Sum.inl (subst c₀ (𝓛.R i)) : MvPolynomial (σ ⊕ Fin r) F) = 0 :=
      fun k => pderiv_eq_zero_of_notMem_vars fun hk => by
        obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (vars_rename _ _ hk)
        exact Sum.inl_ne_inr ha
    simpa [h0] using h
  have hr : v ∘ Sum.inr = 0 := by
    let M : Matrix (Fin r) (Fin r) F := Matrix.of fun j k => aeval x (pderiv (.inr k) (subst c₀ (𝓛.ρ j)))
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

end Arithmetic.Variants.PointsImpl.HeightTransferCondition_2
