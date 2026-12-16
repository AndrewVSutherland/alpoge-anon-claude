module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EntryLoc
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.UniformVariables.ActGt

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ShiftedCoefficientFamilies.NeZeroMeasureTheoryTheory_3

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem actGt_7 {Γ₀ wittVectorSubfield_16 : Type} [Fintype Γ₀] [Fintype wittVectorSubfield_16] {f : Γ₀ → wittVectorSubfield_16 → Γ₀}
    (hf : ∀ d, Function.Bijective fun a => f a d) : SubmoduleCondition_3 (fun p : Γ₀ × wittVectorSubfield_16 => f p.1 p.2) := by
  intro c
  have e : {p : Γ₀ × wittVectorSubfield_16 // f p.1 p.2 = c} ≃ wittVectorSubfield_16 :=
    { toFun := fun p => p.1.2
      invFun := fun d => ⟨(((hf d).2 c).choose, d), ((hf d).2 c).choose_spec⟩
      left_inv := by
        rintro ⟨⟨a, d⟩, hp⟩
        apply Subtype.ext
        exact Prod.ext ((hf d).1 (((hf d).2 c).choose_spec.trans hp.symm)) rfl
      right_inv := fun d => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem actComapSubmodule_3 {Γ Δ Γ' Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
    {act : Γ → Δ → Γ} {act' : Γ' → Δ' → Γ'} {ξ : FamImpl w Γ} {y : FamImpl w Δ} {δ S Λ e τ : ℝ}
    (h : Le act ξ y δ) (hξ : distLeAdd ξ S Λ e) (inlInProof_57 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (g₁ : Γ' → Γ) (hg₁ : SubmoduleCondition_3 g₁) (g₂ : Δ' → Δ) (hg₂ : SubmoduleCondition_3 g₂)
    (hBijectiveGtAct : ∀ d, Function.Bijective fun a => act' a d)
    (hU : ∀ (P : MixedSampleSpace → Γ') (R : MixedSampleSpace → Δ'), IsUniformLocal (fun o => (P o, R o)) →
      IsUniformLocal (fun o => (g₁ (P o), g₂ (R o))))
    (hw : ∀ (P : MixedSampleSpace → Γ') (R : MixedSampleSpace → Δ'), IsUniformLocal (fun o => (P o, R o)) →
      eventProbability (fun o => g₁ (act' (P o) (R o)) ≠ act (g₁ (P o)) (g₂ (R o))) ≤ τ) :
    Le act' (comapSubmodule g₁ hg₁ ξ) (comapSubmodule g₂ hg₂ y) (δ + e + Λ * toFunToLex τ S) := by
  refine ⟨hBijectiveGtAct, fun P R hPR => ?_⟩
  have modInProof := hU P R hPR
  have h1 := h.2 (fun o => g₁ (P o)) (fun o => g₂ (R o)) modInProof
  have hX1 : IsUniformLocal fun o => act (g₁ (P o)) (g₂ (R o)) :=
    comapGt (actGt_7 h.1) (fun o => (g₁ (P o), g₂ (R o))) modInProof
  have hX2 : IsUniformLocal fun o => g₁ (act' (P o) (R o)) :=
    comapGt hg₁ _ (comapGt (actGt_7 hBijectiveGtAct) (fun o => (P o, R o)) hPR)
  have hm := hξ _ _ hX2 hX1 τ inlInProof_57 hτ1 (hw P R hPR)
  show dist (ξ.Y (fun o => g₁ (P o)) ⊞₂ y.Y (fun o => g₂ (R o)))
      (ξ.Y (fun o => g₁ (act' (P o) (R o))) ⊞₂ y.Y (fun o => g₂ (R o))) ≤ δ + e + Λ * toFunToLex τ S
  have h3 := RadialMetricAction.distBound (ξ.Y (fun o => act (g₁ (P o)) (g₂ (R o)))) (y.Y (fun o => g₂ (R o)))
      (ξ.Y (fun o => g₁ (act' (P o) (R o)))) (y.Y (fun o => g₂ (R o)))
  rw [dist_self, add_zero] at h3
  linarith [dist_triangle (ξ.Y (fun o => g₁ (P o)) ⊞₂ y.Y (fun o => g₂ (R o)))
      (ξ.Y (fun o => act (g₁ (P o)) (g₂ (R o))) ⊞₂ y.Y (fun o => g₂ (R o)))
      (ξ.Y (fun o => g₁ (act' (P o) (R o))) ⊞₂ y.Y (fun o => g₂ (R o))),
    dist_comm (ξ.Y (fun o => act (g₁ (P o)) (g₂ (R o)))) (ξ.Y (fun o => g₁ (act' (P o) (R o))))]

end ArtinLSeries.ShiftedCoefficientFamilies.NeZeroMeasureTheoryTheory_3
