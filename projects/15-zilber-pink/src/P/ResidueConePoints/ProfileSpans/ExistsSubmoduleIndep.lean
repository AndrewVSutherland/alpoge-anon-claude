module
public import P.ResidueConePoints.ProfileSpans.AddEqMin
public import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize
public import P.GaloisReductionEstimates.LiftingModels.Surjective

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

theorem existsSubmoduleIndep {Z : MixedSampleSpace → Γ} {E : MixedSampleSpace → Δ} (hZImpl : IsUniformLocal Z) (hE : IsUniformLocal E) (h : IsDeterminedBy E Z) :
    ∃ (m : ℕ) (Y : MixedSampleSpace → Fin m), Indep E Y ∧ IsDeterminedBy (pairVariables E Y) Z ∧ IsDeterminedBy Z (pairVariables E Y) := by
  classical
  have hs : Function.Surjective Z := IsUniformLocal.surjective hZImpl
  set f : Γ → Δ := fun a => E (Function.surjInv hs a) with hf
  have algebraMapInProof_166 : ∀ ω, E ω = f (Z ω) := fun ω => h _ _ (Function.surjInv_eq hs (Z ω)).symm
  have hΓ : 0 < Fintype.card Γ := Fintype.card_pos_iff.2 ⟨Z (Classical.arbitrary MixedSampleSpace)⟩
  have hΔ : 0 < Fintype.card Δ := Fintype.card_pos_iff.2 ⟨E (Classical.arbitrary MixedSampleSpace)⟩
  have hSLeUniv : ∀ d, Fintype.card {a // f a = d} * Fintype.card Δ = Fintype.card Γ := by
    intro d
    have h1 : eventProbability (fun ω => E ω = d) = 1 / Fintype.card Δ := hE.2 d
    have hfunImpl : (fun ω => E ω = d) = fun ω => f (Z ω) = d := funext fun ω => by rw [algebraMapInProof_166 ω]
    rw [hfunImpl, filterIdentityUnivGt hZImpl (fun a => f a = d), ContinuousDifferentiableCondition.degreeOfEqMinpoly] at h1
    rw [Fintype.card_subtype]
    have hCardIdentity_44 : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast hΓ
    have hCardIdentity_36 : (0 : ℝ) < Fintype.card Δ := by exact_mod_cast hΔ
    rw [div_eq_div_iff hCardIdentity_44.ne' hCardIdentity_36.ne', one_mul] at h1
    exact_mod_cast h1
  set m := Fintype.card Γ / Fintype.card Δ
  have hm : ∀ d, Fintype.card {a // f a = d} = m := fun d => Nat.eq_div_of_mul_eq_left hΔ.ne' (hSLeUniv d)
  let e : ∀ d, {a // f a = d} ≃ Fin m := fun d => Fintype.equivFinOfCardEq (hm d)
  let Φ : Γ ≃ Δ × Fin m :=
    (Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaEquivProd Δ (Fin m)))
  have hΦ : ∀ a, (Φ a).1 = f a := fun a => rfl
  refine ⟨m, fun ω => (Φ (Z ω)).2, ?_, ?_, ?_⟩
  · have hp : pairVariables E (fun ω => (Φ (Z ω)).2) = fun ω => Φ (Z ω) := by
      funext ω
      exact Prod.ext (by rw [hΦ]; exact algebraMapInProof_166 ω) rfl
    have hu : IsUniformLocal (pairVariables E fun ω => (Φ (Z ω)).2) := by
      rw [hp]
      exact ExportDependsOnTheory.submoduleIndep hZImpl Φ
    exact (indepIff.1 hu).2.2
  · intro ω ω' hω
    have : E ω = E ω' := h _ _ hω
    simp only [pairVariables, Prod.mk.injEq]
    exact ⟨this, by rw [hω]⟩
  · intro ω ω' hω
    simp only [pairVariables, Prod.mk.injEq] at hω
    apply Φ.injective
    refine Prod.ext ?_ hω.2
    rw [hΦ, hΦ, ← algebraMapInProof_166, ← algebraMapInProof_166]
    exact hω.1

end ZeroFreeHalfPlane.Cone
