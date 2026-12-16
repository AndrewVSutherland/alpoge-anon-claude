module
public import P.EffectiveVojtaInequality.SumProductEstimates.Count2
public import P.EffectiveVojtaInequality.SumProductEstimates.MatrixIdentity

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.InjEqLeAntisymmTheory
open Finset Real

variable {Ω α α' β γ : Type}

theorem leAntisymmEq_2 (hL : MatrixLogCondition) {μ : matrixInProof_18 Ω} (hμ : μ.SuppCondition) (X : Ω → α) (Y : Ω → β)
    (Z : Ω → γ) (algebraMapInProof_154 : μ.SuppCondition_2 Y Z) (hZY : μ.SuppCondition_2 Z Y) : μ.suppInProof X Y = μ.suppInProof X Z :=
  le_antisymm ((hL μ X Z Y hμ).2.2.2.1 algebraMapInProof_154) ((hL μ X Y Z hμ).2.2.2.1 hZY)

theorem unfoldMatrixGt (μ : matrixInProof_18 Ω) (X : Ω → α) (X' : Ω → α') (Y : Ω → β) :
    μ.suppInProof (fun ω => (X ω, X' ω)) Y = μ.suppInProof (fun ω => (X' ω, X ω)) Y := by
  unfold matrixInProof_18.suppInProof
  congr 1
  exact (DecideEqFalseIffNotNegMulLogMulTheory.unfoldMatrixGt_2 μ (fun ω => ((X' ω, X ω), Y ω))
    (f := fun p : (α' × α) × β => ((p.1.2, p.1.1), p.2)) fun p q h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Prod.ext h.1.2 h.1.1) h.2)

theorem linarEq (hL : MatrixLogCondition) {μ : matrixInProof_18 Ω} (hμ : μ.SuppCondition) (X : Ω → α) (X' : Ω → α')
    (Y : Ω → β) (h₁ : μ.SuppCondition_2 (fun ω => (Y ω, X ω)) X') (h₂ : μ.SuppCondition_2 (fun ω => (Y ω, X' ω)) X) :
    μ.suppInProof X Y = μ.suppInProof X' Y := by
  have e₁ := (hL μ X Y X' hμ).2.2.2.2.2
  have e₂ := (hL μ X' Y X hμ).2.2.2.2.2
  have z₂ : μ.suppInProof X (fun ω => (Y ω, X' ω)) = 0 := (hL μ X (fun ω => (Y ω, X' ω)) X hμ).2.2.2.2.1 h₂
  have z₁ : μ.suppInProof X' (fun ω => (Y ω, X ω)) = 0 := (hL μ X' (fun ω => (Y ω, X ω)) X' hμ).2.2.2.2.1 h₁
  have hs := unfoldMatrixGt μ X X' Y
  linarith

end Corollaries.SumProduct.InjEqLeAntisymmTheory
