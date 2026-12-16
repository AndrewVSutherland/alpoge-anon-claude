import P.PureShimuraVarieties.ShimuraDatumOperations.UX

set_option autoImplicit false
noncomputable section
namespace PureShimura.H
open Matrix Complex PureShimura.Dt

def IsLocalRingIdealCondition {D : Dt} (c : D.IsCompactIndLinearIndependentYData) : Prop := ∃ π : Fin 5 → FlipCondition D.n ℚ, (∀ j, π 4 *ᵥ zeroLocusGt (c.N j) = zeroLocusGt (c.N j)) ∧ ∑ a, π a = 1 ∧
  (∀ a b, π a * π b = if a = b then π a else 0) ∧ ∀ s : ℚ, 0 < s → D.subsemiringDep D (∑ a : Fin 5, s ^ (2 - (a.val : ℤ)) • π a)
def SubMembershipArithmeticAction_2 : Prop := ∀ D : Dt, ∃ 𝒞 : Set D.IsCompactIndLinearIndependentYData, 𝒞.Finite ∧ (∀ c ∈ 𝒞, IsLocalRingIdealCondition c) ∧
  ∀ y ∈ D.X, ∃ γ ∈ D.subMembership 3, ∃ c ∈ 𝒞, arithmeticAction γ y ∈ c.set
def BaseExpCondition : Prop := ∀ (D : Dt) (κ : Type) [Fintype κ] (θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) 𝒯, D.Base 3 θ 𝒯 → ∀ c : D.IsCompactIndLinearIndependentYData, ∃ C : ℝ, 0 < C ∧
  ∀ y ∈ c.set, Real.exp (-(C * (1 + ‖y‖))) ≤ castSubsemiringDep D θ 𝒯 y ∧ castSubsemiringDep D θ 𝒯 y ≤ C * Real.exp (-(‖y‖ / C))
def SubringIsAlgebraicCondition_3 : Prop := SubMembershipArithmeticAction_2 → BaseExpCondition → TotalDegreeIdealCondition
def PtsTailGtCondition : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) (k : ℕ), (∀ i, D.subringInProof_4 3 k fun y => C.θ 3 y i) → ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧
  ∀ σ x x' x'' u u'' α β, σ ζ = ζ → D.subsemiringDep D α → D.subsemiringDep D β → C.SrcTgtCoreConditionToRData σ x x' u → C.SrcTgtCoreConditionToRData σ (valuationStrictBound D α x) x'' u'' → SrcSubMembershipConstSrcData u u'' α β →
    ∀ i j, σ (C.θ 3 (valuationStrictBound D α x) i / (D.castGt (α.map Rat.cast) x ^ k * C.θ 3 x j)) =
      C.θ 3 (valuationStrictBound D β x') i / (D.castGt (β.map Rat.cast) x' ^ k * C.θ 3 x' j)
end PureShimura.H
