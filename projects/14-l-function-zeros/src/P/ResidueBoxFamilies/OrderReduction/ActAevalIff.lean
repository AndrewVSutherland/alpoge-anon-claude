module

public import P.ResidueBoxFamilies.UniformVariables.ActGt

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.FamilyOperations.ActHcommTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ Γ' Δ : Type} [Fintype Γ] [Fintype Γ'] [Fintype Δ]

theorem toFunInvFunMap_3 {A B Y : Type} [Fintype A] [Fintype B] [Fintype Y] {f : A → B}
    (hf : SubmoduleCondition_3 f) : SubmoduleCondition_3 (Prod.map f (id : Y → Y)) := by
  rintro ⟨s, y⟩
  let e : {p : A × Y // Prod.map f id p = (s, y)} ≃ {a // f a = s} :=
    { toFun := fun p => ⟨p.1.1, congrArg Prod.fst p.2⟩
      invFun := fun a => ⟨(a.1, y), by simp [a.2]⟩
      left_inv := fun p => by
        obtain ⟨⟨a, y'⟩, hp⟩ := p
        have hy : y' = y := congrArg Prod.snd hp
        subst hy
        rfl
      right_inv := fun a => rfl }
  rw [Nat.card_congr e, Fintype.card_prod, Fintype.card_prod, ← mul_assoc, hf s]

theorem actComapSubmodule {act : Γ → Δ → Γ} {act' : Γ' → Δ → Γ'} {ξ : FamImpl w Γ} {y : FamImpl w Δ} {δ : ℝ}
    (h : Le act ξ y δ) {f : Γ' → Γ} (hf : SubmoduleCondition_3 f) (hbij : ∀ d, Function.Bijective fun a => act' a d)
    (hcomm : ∀ a d, f (act' a d) = act (f a) d) : Le act' (comapSubmodule f hf ξ) y δ := by
  refine ⟨hbij, fun A X modInProof => ?_⟩
  have hU : IsUniformLocal fun o => (f (A o), X o) := IsUniformLocal.comp modInProof (toFunInvFunMap_3 (Y := Δ) hf)
  have h3 := h.2 (fun o => f (A o)) X hU
  show dist (ξ.Y (fun o => f (A o)) ⊞₂ y.Y X) (ξ.Y (fun o => f (act' (A o) (X o))) ⊞₂ y.Y X) ≤ δ
  simp only [hcomm]
  exact h3

theorem actAevalIff_2 {Θ : Type} [Fintype Θ] {act : Γ → Δ → Γ}
    (hbij : ∀ d, Function.Bijective fun a => act a d) (ρ : ℝ≥0) (φ : Γ → Θ) (hφ : ∀ a d, φ (act a d) = φ a) :
    Le act (distDistBound ρ φ (aevalIff : FamImpl w Γ)) (aevalIff : FamImpl w Δ) 0 := by
  refine ⟨hbij, fun A X _ => ?_⟩
  have hY : (distDistBound ρ φ (aevalIff : FamImpl w Γ)).Y (fun o => act (A o) (X o)) = (distDistBound ρ φ (aevalIff : FamImpl w Γ)).Y A := by
    show (aevalIff : FamImpl w Γ).Y (fun o => act (A o) (X o)) ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry (fun o => φ (act (A o) (X o))) =
      (aevalIff : FamImpl w Γ).Y A ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry (fun o => φ (A o))
    simp only [hφ]
    rfl
  rw [hY, dist_self]

end ArtinLSeries.FamilyOperations.ActHcommTheory
