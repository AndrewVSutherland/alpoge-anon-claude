module
public import P.EffectiveVojtaInequality.SumProductEstimates.Count2

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.SuppLamTheory
open Finset Real
open scoped Classical

variable {Ω₁ Ω₂ α β γ : Type}

def logInProof_22 (p : ℝ) : ℝ := p - p * Real.log p

def arithmeticOrder_4 (μ₁ : matrixInProof_18 Ω₁) (μ₂ : matrixInProof_18 Ω₂) (X : Ω₁ → ℤ) (Y : Ω₂ → ℤ) (R : ℝ) : ℝ :=
  μ₁.arithmeticOrder (fun ω => R < |(X ω : ℝ)|) + μ₂.arithmeticOrder (fun ω => R < |(Y ω : ℝ)|)

def suppImage_2 (μ : matrixInProof_18 Ω₁) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (R : ℝ) : ℝ :=
  ∑ s ∈ ({1, -1} : Finset ℤ), ∑ l ∈ μ.supp.image lam, μ.arithmeticOrder (fun ω => lam ω = l) *
    logInProof_22 (μ.arithmeticOrder (fun ω => lam ω = l ∧ R < ((s * X ω : ℤ) : ℝ)) / μ.arithmeticOrder (fun ω => lam ω = l))

def LamCondition_10 (ε : ℝ) (μ₁ : matrixInProof_18 Ω₁) (μ₂ : matrixInProof_18 Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β)
    (W : Ω₁ × Ω₂ → γ) : Prop :=
  μ₁.SuppCondition ∧ μ₂.SuppCondition ∧
  (∀ (l : α) (s : ℤ), s = 1 ∨ s = -1 → 2 * μ₁.arithmeticOrder (fun ω => lam ω = l ∧ 0 < s * X ω) ≤ μ₁.arithmeticOrder fun ω => lam ω = l) ∧
  (∀ (l : β) (s : ℤ), s = 1 ∨ s = -1 → 2 * μ₂.arithmeticOrder (fun ω => mu ω = l ∧ 0 < s * Y ω) ≤ μ₂.arithmeticOrder fun ω => mu ω = l) ∧
  (μ₁.inlMemInr μ₂).SuppCondition_2 W (fun ω => (lam ω.1, mu ω.2, X ω.1 + Y ω.2)) ∧
  (∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
    μ₁.suppInProof (fun ω => ρ < ((s * X ω : ℤ) : ℝ)) lam = 0 ∨
    ε * μ₁.suppInProof (fun ω => ρ < ((s * X ω : ℤ) : ℝ)) lam <
      (μ₁.inlMemInr μ₂).suppInProof (fun ω => ρ < ((s * X ω.1 : ℤ) : ℝ)) W) ∧
  (∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
    μ₂.suppInProof (fun ω => ρ < ((s * Y ω : ℤ) : ℝ)) mu = 0 ∨
    ε * μ₂.suppInProof (fun ω => ρ < ((s * Y ω : ℤ) : ℝ)) mu <
      (μ₁.inlMemInr μ₂).suppInProof (fun ω => ρ < ((s * Y ω.2 : ℤ) : ℝ)) W)

end Corollaries.SumProduct.SuppLamTheory
