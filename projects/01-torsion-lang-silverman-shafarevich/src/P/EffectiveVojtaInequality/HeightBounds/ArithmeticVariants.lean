module
public import P.EffectiveVojtaInequality.HeightBounds.Rhs

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.ExplicitInequalities.PderivCondition
open IsWeightedHomogeneousLogHeightTheory NumberField Height MvPolynomial Module Arithmetic.V.valuationInProof
open Fintype (card)

def NumberFieldFinrankCondition_241 (S : System) (lead : S.B → S.σ) (d : ℕ) (ε : ℝ) (e : ℕ) (C : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
    S.OrderReductionHypotheses x v → S.InlLeadCondition lead x → S.ExceptionalImpl e x ∨ logHeight (S.inlInProof_3 v) ≤ Arithmetic.V.PderivCondition.rhs S ε C x

def SystemLeadCondition_12 (G : ℕ → ℕ) : Prop :=
  ∀ (S : System) (lead : S.B → S.σ) (n d : ℕ), S.InlLeadCondition_2 lead → card (S.σ ⊕ S.ν) ≤ n → (∀ i, MatrixDerivationCondition S.β n (S.ρ i)) →
    NumberFieldFinrankCondition_241 S lead d (1 / (n + 1)) (G (n + d)) (G (n + d))

def arithmeticVariants_40 (G : ℕ → ℕ) : ℕ → ℕ := G^[99 ^ 3]

def arithmeticVariants_38 (G : ℕ → ℕ) (d n : ℕ) : ℕ := arithmeticVariants_40 G (n + d)

end Arithmetic.Variants.ExplicitInequalities.PderivCondition
