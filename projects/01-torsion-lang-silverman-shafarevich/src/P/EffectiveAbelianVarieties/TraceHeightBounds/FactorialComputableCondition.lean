import P.EffectiveAbelianVarieties.TraceHeightBounds.NegOneSmul
import P.EffectiveAbelianVarieties.ComputableUniformBounds.Dense2
import P.EffectiveAbelianVarieties.TraceHeightBounds.FactorialCondition
import P.EffectiveAbelianVarieties.RationalPeriodLattices.TorsionBound
import P.EffectiveAbelianVarieties.ComputableUniformBounds.FlatMapComputableGt

namespace ExplicitAbelianVarieties

open IsLeftHeightTheory IsWeightedHomogeneousLogHeightTheory

def computableInProof_4 (d : ℕ) : ℕ := (d + 1 + ((d ^ 2 + 1 + 2 + 2) * d + (d + 1) + (d ^ 2 + 1 + 2) * d)) * d * d

def sumInProof_2 (B : ℕ) : ℕ := ((flatMapComputableGt ((B * B) ^ B * 2 ^ B * B ^ B) (B + 1)).map List.length).sum

def denseComputable (g N d : ℕ) : ℕ := d * (denseInProof_10 g N + computableInProof_4 d) + 1

def factorialInProof_141 (g N d : ℕ) : ℕ := ((4 * N ^ 2) ^ (2 * g)).factorial * d * 16

def sumInProof_10 (g N d c : ℕ) : ℕ :=
  c + (1 + c) * negOneSmul g N (1 + sumInProof_2 (3 ^ (1 + c * 2 + 4 ^ g * d + d))) ^ 2

variable (e C : ℕ → ℕ → ℕ) (g N d : ℕ)

def rangeBound_4 : ℕ := denseComputable g N d * (negOneSmul g N ((List.range (d + 1)).map fun k =>
    boundInProof_2 (e k) g N (denseComputable g N d)).sum ^ 2 + (d * systemInProof_4 g N + 4 ^ g + 1) * d + 1) +
  d * ((List.range (d + 1)).map fun k =>
    ((List.range (bound (e k) (denseInProof_8 g N (denseComputable g N d)) + 1)).map (C k)).sum).sum

def sumRangeBound : ℕ := sumInProof_10 g N d (rangeBound_4 e C g N d)

def factorialInProof_147 : ℕ := sumRangeBound e C g N (factorialInProof_141 g N d) + factorialInProof_141 g N d

def FactorialComputableCondition : Prop := ∀ e C : ℕ → ℕ → ℕ,
  (∀ g N d : ℕ, g ≠ 0 → 2 * factorialInProof g ≤ N →
    (4 ∣ N → (∀ k ≤ d, MvPolynomialCardCondition_16 k (e k) (C k)) → SpaceAnalyticOnNhdCondition g N d (sumRangeBound e C g N d) fun _ => True) ∧
      (8 ∣ N → (∀ k ≤ factorialInProof_141 g N d, MvPolynomialCardCondition_16 k (e k) (C k)) →
        NumberFieldMatrixCondition_32 g N d (factorialInProof_147 e C g N d))) ∧
  (Computable₂ e → Computable₂ C → (Computable fun x : ℕ × ℕ × ℕ => sumRangeBound e C x.1 x.2.1 x.2.2) ∧
    Computable fun x : ℕ × ℕ × ℕ => factorialInProof_147 e C x.1 x.2.1 x.2.2)

end ExplicitAbelianVarieties
