module
public import P.ThetaIntegralModels.UniformCechExactness.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

universe u

namespace Arithmetic.AbelianHeights.UniformCechExactness

open RankTwistDiffVertexData

def LinearOrderCondition_2 : Prop :=
  ∀ (ι B : Type u) (κ : Type) [Fintype ι] [LinearOrder ι] [CommRing B] (n : ℕ) (μ : κ → ℤ)
    (c : Finset ι → κ → addMonoidAlgebra_2 ι B),
    (CardEqCardRenamingZIdentityVertex n c → CardEqCardRenamingZIdentityVertex (n + 1) (filterCard_2 c)) ∧
    (VertexCondition μ c → VertexCondition μ (filterCard_2 c))

def LinearOrderVertexCondition : Prop :=
  ∀ (ι B : Type u) (κ : Type) [Fintype ι] [LinearOrder ι] [CommRing B]
    (vertex : (ι → ℤ) → ι) (c : Finset ι → κ → addMonoidAlgebra_2 ι B),
    filterCard_2 (addMonoidAlgebraOfCoeff vertex c) + addMonoidAlgebraOfCoeff vertex (filterCard_2 c) = c

def LinearOrderCoeffCondition : Prop :=
  ∀ (ι B : Type u) (κ : Type) [Fintype ι] [LinearOrder ι] [CommRing B] (i₀ : ι) (n : ℕ)
    (μ : κ → ℤ) (c : Finset ι → κ → addMonoidAlgebra_2 ι B),
    CardEqCardRenamingZIdentityVertex n c → VertexCondition μ c →
    (∀ J l, ∀ a ∈ (c J l).coeff.support, ∃ i, 0 ≤ a i) →
    CardEqCardRenamingZIdentityVertex (n - 1) (addMonoidAlgebraOfCoeff (vertexInProof i₀) c) ∧
      VertexCondition μ (addMonoidAlgebraOfCoeff (vertexInProof i₀) c)

def LinearOrderCardCondition_4 : Prop :=
  ∀ (ι B : Type u) (κ : Type) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B] (n : ℕ)
    (μ : κ → ℤ) (c : Finset ι → κ → addMonoidAlgebra_2 ι B),
    CardEqCardRenamingZIdentityVertex n c → VertexCondition μ c → filterCard_2 c = 0 →
    (n = Fintype.card ι → ∀ l, -(Fintype.card ι : ℤ) < μ l) →
    ∃ b, CardEqCardRenamingZIdentityVertex (n - 1) b ∧ VertexCondition μ b ∧ filterCard_2 b = c

def ArithmeticAbelianHeightsCondition_385 : Prop :=
  LinearOrderVertexCondition.{u} → LinearOrderCoeffCondition.{u} → LinearOrderCardCondition_4.{u}

def ArithmeticAbelianHeightsCondition_414 : Prop :=
  LinearOrderCondition.{u} → LinearOrderCondition_2.{u} → LinearOrderRankCondition_2.{u} → LinearOrderRankCondition.{u} →
    LinearOrderRankCondition_3.{u} → LinearOrderRankCondition_4.{u} → LinearOrderCardCondition_4.{u} → LinearOrderCardCondition.{u}

end Arithmetic.AbelianHeights.UniformCechExactness
