module

public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.ResidueBoxFamilies.UniformVariables.ActGt

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.BijectiveByContradictionTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem famProj {Φ Γ Δ : Type} [Fintype Φ] [Fintype Γ] [Fintype Δ] [Nonempty Φ]
    {act : Φ × Γ → Δ → Φ × Γ} {hMap_290 : Γ → Δ → Γ}
    (h₀ : ∀ d, Function.Bijective fun a => hMap_290 a d) (hsnd : ∀ p d, (act p d).2 = hMap_290 p.2 d)
    {y : FamImpl w (Φ × Γ)} {z : FamImpl w Δ} {δ : ℝ} (h : Le act y z δ) : Le hMap_290 (FamImpl.proj y) z δ := by
  have h₁ := FamilyOperations.actGt_3 h (Equiv.prodComm Γ Φ)
  have h₂ := FamilyOperations.pushInProof h₀ (fun p d => hsnd (p.2, p.1) d) h₁
  have hn : FamilyOperations.CondSuccCondition (FamilyOperations.push (FamilyOperations.comapSubmodule (Equiv.prodComm Γ Φ) (FamilyOperations.uniqueApplySymmApply _) y))
      (FamImpl.proj y) 0 := by
    intro A _
    show dist (FamilyOperations.submoduleInProof_145 _ A) (FamImpl.submoduleInProof_179 y A) ≤ 0
    unfold FamilyOperations.submoduleInProof_145
    split_ifs with hU
    · have hs : IsUniformLocal (pairVariables hU.choose A) := by
        simpa [pairVariables] using
          FamilyOperations.comapGt (FamilyOperations.uniqueApplySymmApply (Equiv.prodComm Γ Φ)) _ hU.choose_spec
      rw [FamImpl.submoduleIdentity_88 y hU.choose A hs]
      have hfunImpl : (fun o => (Equiv.prodComm Γ Φ) (pairVariables A hU.choose o)) = pairVariables hU.choose A := by
        funext o
        simp [pairVariables]
      show dist (projFixedByStabilizer A (y.Y fun o => (Equiv.prodComm Γ Φ) (pairVariables A hU.choose o))) _ ≤ 0
      rw [hfunImpl, dist_self]
    · have hC : ¬ ∃ C : MixedSampleSpace → Φ, IsUniformLocal (pairVariables C A) := by
        rintro ⟨C, hC⟩
        exact hU ⟨C, by simpa [pairVariables] using
          FamilyOperations.comapGt (FamilyOperations.uniqueApplySymmApply (Equiv.prodComm Φ Γ)) _ hC⟩
      unfold FamImpl.submoduleInProof_179
      rw [dif_neg hC]
      simp
  have h₃ := FamilyOperations.actInProof_3 h₂ hn
  rwa [mul_zero, add_zero] at h₃

end ArtinLSeries.Filter.BijectiveByContradictionTheory
