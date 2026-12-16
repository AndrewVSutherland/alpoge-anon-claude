module
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.ArithmeticConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.SuperellipticCurves.Frame.HyperbolicUniformPointsCondition
open Polynomial NumberField Height Module Arithmetic.SuperellipticCurves.Frame

def evalReflect {F : Type} [Field F] [NumberField F] (M : ℕ) (f : F[X]) (t : F) : ℝ :=
  logHeightNatDegree (C (f.eval t)⁻¹ * reflect M (taylor t f))

def natDegreeCoeff_2 {F : Type} [Field F] (w : AbsoluteValue F ℝ) (g : F[X]) : ℝ :=
  ⨆ i : Fin (g.natDegree - 1), w ((taylorNextCoeff g).coeff (g.natDegree - (i + 2))) ^ ((1 : ℝ) / ((i : ℝ) + 2))

def NumberFieldSeparableCondition_5 : Prop := ∀ N a : ℕ, 1 ≤ N → 1 ≤ a → ∀ (F : Type) [Field F] [NumberField F] (f : F[X]),
  f.Separable → (f.natDegree = a * N ∨ f.natDegree + 1 = a * N) → ∀ s₁ s₂ s₃ : F,
    s₁ ∈ evalInProof_16 N f → s₂ ∈ evalInProof_16 N f → s₃ ∈ evalInProof_16 N f →
      s₁ ≠ s₂ → s₁ ≠ s₃ → s₂ ≠ s₃ →
        ∃ (g : F[X]) (γ : Matrix (Fin 2) (Fin 2) F) (c : F), γ.det ≠ 0 ∧ c ≠ 0 ∧
          rangeCoeff_12 (a * N) γ f = C (c ^ N) * g ∧ g.Monic ∧ g.natDegree = a * N ∧ g.Separable ∧
            logHeightNatDegree g = evalReflect (a * N) f s₁ ∧
            ∃ φ : F → F, Set.InjOn φ (evalInProof_16 N f \ {s₁}) ∧ φ s₂ = 0 ∧ φ s₃ = 1 ∧
              ∀ t ∈ evalInProof_16 N f, t ≠ s₁ →
                φ t ∈ evalInProof_16 N g ∧ evalTaylor g (φ t) = evalReflect (a * N) f t

end Arithmetic.SuperellipticCurves.Frame.HyperbolicUniformPointsCondition
