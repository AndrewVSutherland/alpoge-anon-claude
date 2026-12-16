module
public import P.EffectiveVojtaInequality.SizeArithmetic.SubmoduleExtInl

@[expose] public section

open Polynomial

namespace Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl

def ArithmeticSubmoduleMatrixCondition_36 : Prop := ∀ (b ρ s n : ℕ), n ≤ b → ρ ≤ b → s ≤ b →
  100 * n * ((ρ + 1) * arithmeticAbelianHeights_2 b ^ s) * (2000 * arithmeticAbelianHeights_2 b * s ^ 3) ^ s < 2 ^ (8 * (b + 2) ^ 2)

def MvPolynomialSupportCondition_5 : Prop := ∀ (σ : Type) (P Q : MvPolynomial σ ℤ),
  ∑ a ∈ (P * Q).support, ((P * Q).coeff a).natAbs ≤
    (∑ a ∈ P.support, (P.coeff a).natAbs) * ∑ a ∈ Q.support, (Q.coeff a).natAbs

def MonicEvalCondition : Prop := ∀ (f : ℂ[X]), f.Monic → ∀ z : ℂ, f.eval z = 0 →
  ‖z‖ ≤ 1 + ∑ i ∈ Finset.range f.natDegree, ‖f.coeff i‖

end Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl
