module
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.ArithmeticCondition

@[expose] public section

noncomputable section
namespace Arithmetic.SuperellipticCurves.Frame
open Polynomial NumberField Height Module

def NumberFieldMonicCondition_3 : Prop := ∀ M : ℕ, 3 ≤ M → ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F] (f : F[X]),
  f.Monic → f.natDegree = M → f.Separable → f.eval 0 ≠ 0 → f.eval 1 ≠ 0 → ∀ η : ℝ, logHeightNatDegree f ≤ η →
    evalTaylor f 0 ≤ η → evalTaylor f 1 ≤ η →
      (∀ i, logHeight₁ (f.coeff i) ≤ A * (finrank ℚ F + η)) ∧
        ∀ t : F, f.eval t ≠ 0 → logHeight₁ t ≤ A * (finrank ℚ F + η + evalTaylor f t)

def NumberFieldMonicCondition_9 : Prop := ∀ N a : ℕ, 2 ≤ N → 3 ≤ a * (N - 1) → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F]
  (f : F[X]), f.Monic → f.natDegree = a * N → f.Separable → ∀ t y : F, y ^ N = f.eval t → y ≠ 0 →
    (∀ i : Fin (a * N + 4), natDegreeDerivative_2 f t y i ≠ 0) → (∀ i : Fin (a * N + 4), natDegreeDerivative N f t y i ≠ 0) →
      ∃ (p : InfinitePlace F → Fin (a * N + 4)) (q : FinitePlace F → Fin (a * N + 4)),
        (∀ w, IsSmoothIsSaturatedCondition N f w → w (natDegreeDerivative_2 f t y (q w)) = 1) ∧
        valuationIdentity_5 N (a * N) * evalTaylor f t ≤
          ∑ v : InfinitePlace F, v.mult * Real.log (v (natDegreeDerivative N f t y (p v))) +
            ∑ᶠ w : FinitePlace F, Real.log (w (natDegreeDerivative N f t y (q w))) + C * finrank ℚ F

def NumberFieldFinrankCondition_375 (𝒟 : Set ℕ) : Prop := ∀ N a : ℕ, 2 ≤ N → 3 ≤ a * (N - 1) → ∃ k : ℕ, ∀ d ∈ 𝒟, ∃ C : ℝ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ f : F[X], f.Monic → f.natDegree = a * N →
    f.Separable → f.eval 0 ≠ 0 → f.eval 1 ≠ 0 → ∀ η : ℝ, logHeightNatDegree f ≤ η → evalTaylor f 0 ≤ η →
      evalTaylor f 1 ≤ η → ∀ W : Finset F, (∀ t ∈ W, t ∈ evalInProof_16 N f ∧ η ≤ evalTaylor f t ∧
        C * (1 + Real.log |(discr F : ℝ)|) < evalTaylor f t) → W.card ≤ k

def ArithmeticConditionCondition_114 : Prop := NumberFieldMonicCondition_3 → NumberFieldMonicCondition_9 → ∀ 𝒟 : Set ℕ, ArithmeticCondition_14 𝒟 → NumberFieldFinrankCondition_375 𝒟

end Arithmetic.SuperellipticCurves.Frame
