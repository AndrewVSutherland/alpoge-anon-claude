import P.AbcPolynomialMethod.AllDegreesAbc.DerivativeConstant

namespace Arithmetic.E.AtomRulesTheory
open ArithmeticProofFramework
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 UltrafilterTendstoAtTopRepData)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2)

def ArithmeticRulesCondition : Prop := ∀ (T : Arithmetic.FinDecDepRulesData), T.ArithmeticBoundConditionCondition → ∀ k' : ℕ, T.k ≤ k' → ∀ r ∈ T.rules,
  r.S.ForAllDataInProof (Arithmetic.IhCases.SubringLamCondition k') ∧ (r.K T.o).ForAllDataInProof (Arithmetic.IhCases.SubringLamCondition k') ∧ subalgebraMvPolynomial_2 (r.K T.o) ≤ T.k ∧
  0 ≤ r.γ ∧ r.γ ≤ T.k ∧ r.pl.length ≤ T.k ∧
  ∀ f ∈ r.pl, 0 ≤ f.g ∧ f.g ≤ T.k ∧ f.P.ForAllDataInProof (Arithmetic.IhCases.SubringLamCondition k') ∧ subalgebraMvPolynomial_2 f.P ≤ T.k ∧
    (submoduleInProof_6.atom (Arithmetic.IhCases.t r.z {f.ϖ} r.θ) : submoduleInProof_6 (Arithmetic.IhCases T.ι T.V)).ForAllDataInProof (Arithmetic.IhCases.SubringLamCondition k')

def ArithmeticCondition_601 : Prop := ∀ (T : Arithmetic.FinDecDepRulesData) (Q : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ),
  T.ArithmeticBoundConditionCondition → 1 ≤ Q → 0 < J → Arithmetic.E.AdmLogSmallRulesData T Q J q y e → ∀ v l, 0 ≤ Arithmetic.intLogHeight (y v l) / J ∧ Arithmetic.intLogHeight (y v l) / J ≤ 3

def ArithmeticCondition_621 : Prop := ∀ (T : Arithmetic.FinDecDepRulesData) (Q Q' : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ),
  Q ≤ Q' → 0 ≤ J → Arithmetic.E.AdmLogSmallRulesData T Q' J q y e → Arithmetic.E.AdmLogSmallRulesData T Q J q y e

def SumCondition_2 : Prop := ∀ {α : Type} (pl : List α) (c a b a' b' : α → ℝ) (γ R D l₀ η e : ℝ),
  0 < l₀ → 0 ≤ η → (∀ f ∈ pl, 0 ≤ c f) → |R - l₀ * D| ≤ η * l₀ →
  (∀ f ∈ pl, |a f - l₀ * a' f| ≤ η * l₀ ∧ |b f - l₀ * b' f| ≤ η * l₀) →
  ((pl.map c).sum - γ) * R ≤ (pl.map fun f => c f * (a f + b f)).sum + e →
  ((pl.map c).sum - γ) * D ≤ (pl.map fun f => c f * (a' f + b' f)).sum +
    ((|(pl.map c).sum - γ| + 2 * (pl.map c).sum) * η + e / l₀)

def SumCondition : Prop := ∀ {α : Type} (pl : List α) (c : α → ℝ) (k : ℕ) (b : ℝ),
  pl.length ≤ k → 0 ≤ b → (∀ f ∈ pl, 0 ≤ c f ∧ c f ≤ b) → 0 ≤ (pl.map c).sum ∧ (pl.map c).sum ≤ k * b

def ArithmeticCondition_181 : Prop := ∀ (k F m : ℕ) (C γ l₀ : ℝ), 1 ≤ k → m = 2 * k * F → 1 ≤ F * l₀ → 0 ≤ C → C ≤ k * (3 * k) →
  0 ≤ γ → γ ≤ k → (|C - γ| + 2 * C) * (1 / ((20 * k ^ 4 : ℕ) : ℝ)) + 1 / (m : ℝ) / l₀ ≤ 1 / (k : ℝ)

def ArithmeticCondition_141 : Prop := ∀ (k F m : ℕ) (A spanToList : ℝ), 1 ≤ k → m = 2 * k * F → A ≤ F → spanToList ≤ 1 → 1 ≤ F * spanToList →
  k + 1 ≤ 20 * k ^ 4 ∧ k ≤ m ∧ A ≤ m ∧ 1 ≤ (m : ℝ) * spanToList

def ArithmeticCondition_182 : Prop := ∀ (k F m p : ℕ) (spanToList σ : ℝ), 1 ≤ k → m = 2 * k * F → 1 ≤ F * spanToList → spanToList ≤ 1 → (m : ℝ) ≤ σ →
  σ ^ 3 ≤ p → (k : ℝ) ≤ spanToList * σ ∧ (spanToList * σ) ^ 3 ≤ p ∧ k < p ∧ (F : ℝ) ≤ σ

def ComputableMonotoneCondition_7 : Prop := ∀ RelAevalAllRelData FP : ℕ → ℕ, Computable RelAevalAllRelData → Computable FP → Monotone RelAevalAllRelData → Monotone FP →
  Computable (fun k => FP (2 * k * RelAevalAllRelData (20 * k ^ 4)) + 1) ∧ Monotone (fun k => FP (2 * k * RelAevalAllRelData (20 * k ^ 4)) + 1)

end Arithmetic.E.AtomRulesTheory
