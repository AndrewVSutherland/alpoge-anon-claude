module

public import P.ResidueBoxFamilies.ProductApproximation.ZModNeZero
public import P.ResidueBoxFamilies.UniformVariables.ActGt

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.NeZeroZModTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.CutOutInWeightImpl.IsAlgebraicCondition

private theorem indepIffMonoGt_2 {Γ Δ Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Δ'] {A : MixedSampleSpace → Γ}
    {X : MixedSampleSpace → Δ'} (f : Δ' → Δ) (h : IsUniformLocal (pairVariables A X)) (hf : IsUniformLocal fun o => f (X o)) :
    IsUniformLocal (pairVariables A fun o => f (X o)) := by
  rw [indepIff] at h ⊢
  exact ⟨h.1, hf, h.2.2.mono (fun _ _ e => e) (fun _ _ e => by rw [e])⟩

private theorem indepIff_3 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {A : MixedSampleSpace → Γ} {B : MixedSampleSpace → Δ}
    (h : IsUniformLocal (pairVariables A B)) : IsUniformLocal (pairVariables B A) := by
  rw [indepIff] at h ⊢
  exact ⟨h.2.1, h.1, h.2.2.symm⟩

private theorem actGt_10 {w : PairMemDomUpperData} {Γ Δ Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Δ']
    {act : Γ → Δ → Γ} {ξ : FamImpl w Γ} {y : FamImpl w Δ} {δ : ℝ} (h : Le act ξ y δ) (f : Δ' → Δ)
    (hf : ∀ X : MixedSampleSpace → Δ', IsUniformLocal X → IsUniformLocal fun o => f (X o)) (y' : FamImpl w Δ')
    (hy : ∀ X : MixedSampleSpace → Δ', IsUniformLocal X → y'.Y X = y.Y fun o => f (X o)) :
    Le (fun a d => act a (f d)) ξ y' δ := by
  refine ⟨fun d => h.1 (f d), fun A X modInProof => ?_⟩
  have hX : IsUniformLocal X := (indepIff.mp modInProof).2.1
  rw [hy X hX]
  exact h.2 A (fun o => f (X o)) (indepIffMonoGt_2 f modInProof (hf X hX))

private theorem famEqPush {w : PairMemDomUpperData} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (y : FamImpl w (Γ × Δ))
    (X : MixedSampleSpace → Δ) :
    (FamImpl.proj y).Y X = (push (FamilyOperations.comapSubmodule (Equiv.prodComm Δ Γ) (ArithmeticProofFramework.ResidueGeometry.uniqueApplySymmApply _) y)).Y X := by
  by_cases hU : ∃ U : MixedSampleSpace → Γ, IsUniformLocal (pairVariables X U)
  · rw [FamImpl.projIdentity_3 y hU.choose X (indepIff_3 hU.choose_spec)]
    show _ = submoduleInProof_145 _ X
    unfold submoduleInProof_145
    rw [dite_eq_left hU]
    rfl
  · show FamImpl.submoduleInProof_179 y X = submoduleInProof_145 _ X
    unfold FamImpl.submoduleInProof_179 submoduleInProof_145
    have hC : ¬∃ C : MixedSampleSpace → Γ, IsUniformLocal (pairVariables C X) := fun ⟨C, hC⟩ => hU ⟨C, indepIff_3 hC⟩
    rw [dite_eq_right hU, dite_eq_right hC]

theorem submoduleInProof_478 {w : PairMemDomUpperData} {σ₁ σ₀ : Type} [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀]
    [DecidableEq σ₀] (N : ℕ) (q : σ₁ ⊕ σ₀ → ℕ) (q' : σ₀ → ℕ) (submoduleInProof_35 : σ₁ ⊕ σ₀ → ℕ) [∀ α, NeZero (q α)]
    [∀ i, NeZero (q' i)] [∀ α, NeZero (submoduleInProof_35 α)] (y : FamImpl w (∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (q k.1))) (ρ : ℝ≥0)
    {Q : σ₁ × Fin N → ℕ} [∀ k, NeZero (Q k)] (ξ : FamImpl w (∀ k, ZMod (Q k))) (δ : ℝ) (h : Le zMod_65 ξ y δ) :
    Le zMod_65 ξ (famZMod_13 N (univFilter_16 σ₁ σ₀) q (elimInl_5 q q') submoduleInProof_35 y ρ) δ := by
  have hk : ∀ k : σ₁ × Fin N, ((Sum.inl k.1, k.2) : (σ₁ ⊕ σ₀) × Fin N).1 ∉ univFilter_16 σ₁ σ₀ := by
    intro k; simp [univFilter_16]
  have key : ∀ (C : ZModSubmoduleCarrier N (univFilter_16 σ₁ σ₀) q submoduleInProof_35) (K : ZModCarrier_4 N (univFilter_16 σ₁ σ₀) q (elimInl_5 q q'))
      (k : σ₁ × Fin N), zMod_74 N (univFilter_16 σ₁ σ₀) q (elimInl_5 q q') submoduleInProof_35 (C, K) (Sum.inl k.1, k.2) =
        K.2 ⟨(Sum.inl k.1, k.2), hk k⟩ := by
    intro C K k
    unfold zMod_74
    rw [dite_eq_right (hk k)]
  have h1 := actGt_10 h (zMod_74 N (univFilter_16 σ₁ σ₀) q (elimInl_5 q q') submoduleInProof_35)
    (zModGt_28 N (univFilter_16 σ₁ σ₀) q (elimInl_5 q q') submoduleInProof_35)
    (y.comapSubmodule (zMod_74 N (univFilter_16 σ₁ σ₀) q (elimInl_5 q q') submoduleInProof_35) (zModGt_28 N _ q _ submoduleInProof_35)) (fun _ _ => rfl)
  have h2 := actInProof_6 h1 ((FamImpl.filterLocal (Γ := ZModSubmoduleCarrier N (univFilter_16 σ₁ σ₀) q submoduleInProof_35) ρ).comapSubmodule Prod.fst
    (helpersGt N (univFilter_16 σ₁ σ₀) q (elimInl_5 q q') submoduleInProof_35))
  have h3 := actGt h2 (ArithmeticProofFramework.ResidueGeometry.uniqueApplySymmApply
    (Equiv.prodComm (ZModCarrier_4 N (univFilter_16 σ₁ σ₀) q (elimInl_5 q q')) (ZModSubmoduleCarrier N (univFilter_16 σ₁ σ₀) q submoduleInProof_35)))
  have h4 := pushInProof_2
    (hMap_290 := fun (a : ∀ k, ZMod (Q k)) (K : ZModCarrier_4 N (univFilter_16 σ₁ σ₀) q (elimInl_5 q q')) (k : σ₁ × Fin N) =>
      a k + ((K.2 ⟨(Sum.inl k.1, k.2), hk k⟩).val : ZMod (Q k)))
    (fun a p => by
      funext k
      simp only [zMod_65, Equiv.prodComm_apply]
      rw [show p.swap = (p.2, p.1) from rfl, key]) h3
  have h5 := actGt_10 h4 (zModCarrier_2 N (univFilter_16 σ₁ σ₀) q (elimInl_5 q q'))
    (bijectiveGt_2 N (univFilter_16 σ₁ σ₀) q (elimInl_5 q q')) (famZMod_13 N (univFilter_16 σ₁ σ₀) q (elimInl_5 q q') submoduleInProof_35 y ρ)
    (fun X _ => famEqPush _ _)
  convert h5 using 1
  funext a d k
  simp only [zMod_65, zModCarrier_2]
  congr 2
  rw [ZMod.val_natCast_of_lt]
  have hl := ZMod.val_lt (d (Sum.inl k.1, k.2))
  simpa [isClosedLe, univFilter_16] using hl

end ArtinLSeries.CutOutInWeightImpl.NeZeroZModTheory
