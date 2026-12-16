import P.SiegelThetaBounds.MonodromyBounds.CanonicalHeights
import P.SiegelThetaBounds.MonodromyBounds.AckAbsOne

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.R
open PureShimura PureShimura.H PureShimuraBounds PureShimuraBounds.ValInvImpTheory
open PureShimuraBounds.H (SizedSubringUnivDescPochhammerClass ElimZeroCondition submoduleMvPolynomial_6)
variable (S : EvenAevalIdentityValuationData) (D : Dt)
def canonicalHeightsCanonicalHeights_19 := valuationLePow fun h : MixedShimura.SubgroupSubalgebraStabCondition => h D
def submonoidSubgroupSubalgebra_2 (c₀ : ℕ) (d : Type) [Fintype d] := valuationLePow fun h : MixedShimura.R.IdealMvPolynomialCondition_8 => h D c₀ d
def ValuationConditionCondition_3 := valuationLePow fun h : MixedShimura.NumberFieldSubalgebraCondition_4 S => h D
variable {D} (C : D.BaseBaseIsAlgebraicYData) (ζ : ℂ)
def canonicalHeights_34 (m n : ℕ) := valuationLePow fun h : MixedShimura.R.CanonicalHeightsImpl ∧ IsIntegralSubgroupCondition C ζ ∧ H.SubalgebraSubIffCondition C => h.1 D C ζ h.2.1 m n h.2.2
def eqnInProof_3 (m₀ m c₁ : ℕ) := valuationLePow fun h : MixedShimura.R.SubringNumberFieldCondition ∧ IsIntegralSubgroupCondition C ζ ∧ H.SubalgebraSubIffCondition C ∧ H.CanonicalHeightsCondition_2 C ζ m₀ ∧ ExpSymCharZeroCondition C =>
  h.1 D C ζ h.2.1 m₀ m c₁ h.2.2.1 h.2.2.2.1 h.2.2.2.2
def evalGtCanonicalHeights (t : Bool) (m₀ : ℕ) := evalGt_3 fun h : MixedShimura.R.arithmeticActionSubring t ∧ IsIntegralSubgroupCondition C ζ => h.1 D C ζ h.2 m₀
def IdealMvPolynomialCondition_13 : Prop := ∀ D R c₀ (d : Type) [Fintype d], SizedSubringUnivDescPochhammerClass D R → c₀ ≤ R → ∃ c ≤ A 200 R, submonoidSubgroupSubalgebra_2 D c₀ d c
def SubringContainsSpecialLinear_5 : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) ζ R m n, ElimZeroCondition R C ζ → m ≤ R → n ≤ R → ∃ c ≤ A 260 R, canonicalHeights_34 C ζ m n c
def SubringContainsSpecialLinear_9 : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) ζ R m₀ m c₁, ElimZeroCondition R C ζ → ExpSymCharZeroCondition C → m₀ ≤ R → m ≤ R → c₁ ≤ R → (∃ c ≤ R, submoduleMvPolynomial_6 C ζ m₀ c) →
  ∃ c ≤ A 320 R, eqnInProof_3 C ζ m₀ m c₁ c
def ProofCondition (t : Bool) : Prop := SubmonoidEndCondition fun _ C ζ => ∀ m₀ R, IdealMvPolynomialCondition_6.ElimZeroCondition C ζ R → m₀ ≤ R → ∃ m c, m ≤ A 9 R ∧ c ≤ A 9 R ∧ evalGtCanonicalHeights C ζ t m₀ m c
def ProofCondition_4 : Prop := ∀ (S : EvenAevalIdentityValuationData) D ζ R m₀, ElimZeroCondition R (S.C D) ζ → ExpSymCharZeroCondition (S.C D) → m₀ ≤ R → (∃ c ≤ R, submoduleMvPolynomial_6 (S.C D) ζ m₀ c) →
  ∃ c ≤ A 360 R, ValuationConditionCondition_3 S D c
end MixedShimuraBounds.R
