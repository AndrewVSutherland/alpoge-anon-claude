module
public import P.SmallPlaneModels.DifferentialsAndResidues.SumEqResidue

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V IntermediateField
open scoped WithZero

namespace FunctionFieldDifferentials

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [submoduleInProof_4 k F]

private theorem valueEqZero_633 {x : F} (hx : CoeffSubfieldCondition k x) (P : valuationSubringInProof k F) :
    existsPresheafStalk k x P 0 = 0 :=
  valueEqZero_67 hx P (by simp)

private theorem valueEqZero_482 {x : F} (hx : CoeffSubfieldCondition k x) {D : Dv k F}
    {α : valuationSubringInProof k F → F} (hα : α ∈ AdImpl D) {P : valuationSubringInProof k F} (hP : D P ≤ supportValuationSubring k x P) :
    existsPresheafStalk k x P (α P) = 0 := by
  refine valueEqZero_67 hx P ?_
  rw [map_mul]
  rcases eq_or_ne (derivationRatFunc k P.u x) 0 with hd | hd
  · simp [hd]
  have hordImpl : valuationIdentity_12 k x P = P.valuationIdentity (derivationRatFunc k P.u x) := rfl
  rw [supportValuationSubringEq hx P, hordImpl] at hP
  calc P.1 (α P) * P.1 (derivationRatFunc k P.u x)
      ≤ WithZero.exp (D P) * WithZero.exp (-P.valuationIdentity (derivationRatFunc k P.u x)) := by
        rw [← P.subtypeIdentity hd]
        exact mul_le_mul' (hα P) le_rfl
    _ ≤ 1 := by
        rw [← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]
        omega

private theorem supportGt_3 {x : F} (hx : CoeffSubfieldCondition k x) {α : valuationSubringInProof k F → F}
    (hα : α ∈ submoduleValuationSubring k F) : (Function.support fun P => existsPresheafStalk k x P (α P)).Finite := by
  obtain ⟨D, hD⟩ := hα
  refine (D - supportValuationSubring k x).support.finite_toSet.subset fun P hP => ?_
  simp only [Function.mem_support, Finset.mem_coe, Finsupp.mem_support_iff,
    Finsupp.coe_sub, Pi.sub_apply] at hP ⊢
  exact fun h => hP (valueEqZero_482 hx hD (by omega))

private def valuationLtOne_37 {x : F} (hx : CoeffSubfieldCondition k x) : (submoduleValuationSubring k F).restrictScalars k →ₗ[k] k where
  toFun α := ∑ᶠ P : valuationSubringInProof k F, existsPresheafStalk k x P (α.1 P)
  map_add' α β := by
    simp only [Submodule.coe_add, Pi.add_apply, huHcardIdentity hx]
    exact finsum_add_distrib (supportGt_3 hx α.2) (supportGt_3 hx β.2)
  map_smul' c α := by
    simp only [Submodule.coe_smul, Pi.smul_apply, Algebra.smul_def, algebraMapEqMul hx,
      RingHom.id_apply]
    exact (mul_finsum _ _).symm

theorem valuationSubringIdentity_5 {x : F} (hx : CoeffSubfieldCondition k x) :
    ∃ ω : (valuationSubringInProof k F → F) →ₗ[k] k, ValuationSubringConstKillKData ω (supportValuationSubring k x) ∧
      ∀ α ∈ submoduleValuationSubring k F, ω α = ∑ᶠ P : valuationSubringInProof k F, existsPresheafStalk k x P (α P) := by
  classical
  obtain ⟨ω, e⟩ := LinearMap.exists_extend (p := (submoduleValuationSubring k F).restrictScalars k) (valuationLtOne_37 hx)
  have e' : ∀ α ∈ submoduleValuationSubring k F, ω α = ∑ᶠ P : valuationSubringInProof k F, existsPresheafStalk k x P (α P) :=
    fun α h => LinearMap.congr_fun e ⟨α, h⟩
  refine ⟨ω, ⟨fun f => (e' _ (smulDefSmulMemMem f)).trans (sumEqResidue hx f), fun D => ⟨?_, ?_⟩⟩,
    e'⟩
  · intro h
    by_contra hle
    rw [Finsupp.le_def] at hle
    push Not at hle
    obtain ⟨P, hP⟩ := hle
    have hd : derivationRatFunc k P.u x ≠ 0 := (iffMulIdentityOneIdentity (transcendentalIsSeparable P)).1 hx
    have hordImpl : valuationIdentity_12 k x P = P.valuationIdentity (derivationRatFunc k P.u x) := rfl
    rw [supportValuationSubringEq hx P, hordImpl] at hP
    have hα : Pi.single P (P.u⁻¹ * (derivationRatFunc k P.u x)⁻¹) ∈ AdImpl D := fun Q => by
      rcases eq_or_ne Q P with rfl | hQ
      · rw [Pi.single_eq_same, map_mul, map_inv₀, map_inv₀, Q.withZeroIdentity.1, Q.subtypeIdentity hd,
          ← WithZero.exp_neg, ← WithZero.exp_neg, ← WithZero.exp_add, WithZero.exp_le_exp]
        omega
      · simp [Pi.single_eq_of_ne hQ]
    have h1 : existsPresheafStalk k x P (P.u⁻¹ * (derivationRatFunc k P.u x)⁻¹) = 1 := by
      have hu : existsPresheafStalk k P.u P (P.u ^ (-1 : ℤ)) = 1 := by
        simpa using powIdentity_33 (k := k) P (-1)
      simp only [existsPresheafStalk, zpow_neg_one, oneIdentity_3 (transcendentalIsSeparable P), mul_one] at hu ⊢
      rwa [inv_mul_cancel_right₀ hd]
    have h0 := h _ hα
    rw [e' _ ⟨D, hα⟩, finsum_eq_single _ P fun Q hQ => by
      simp [Pi.single_eq_of_ne hQ, valueEqZero_633 hx], Pi.single_eq_same, h1] at h0
    exact one_ne_zero h0
  · intro hle α hα
    rw [e' α ⟨D, hα⟩]
    exact finsum_eq_zero_of_forall_eq_zero fun P =>
      valueEqZero_482 hx hα (Finsupp.le_def.1 hle P)

end FunctionFieldDifferentials
