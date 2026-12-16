import P.MixedShimuraVarieties.MixedShimuraData.SubgroupZModSpanIdentityDerivation
import P.SiegelThetaBounds.MonodromyBounds.CanonicalHeights

set_option autoImplicit false
noncomputable section
namespace MixedShimura
open Matrix PureShimura SubmoduleFinAttributeCandData
open SiegelModularVarieties.F (isHomogeneousIdentity)
def MemPtsSubgroupZModCondition : Prop := IsAlgClosedCharZeroCondition_5 fun _ r B => ∀ P (c : ℝ), 0 < c → ∃ (c' : ℝ) (F : Set (memPts B.E.n × B.D.IsCompactIndLinearIndependentYData)), 0 < c' ∧ F.Finite ∧
  ∀ x : B.P r, OptimalSubvarieties.MorGtSubmoduleCondition c x.1 → B.D.KillingFormToSubmoduleCondition P c x.2 → ∃ p ∈ F, KillingFormToSubmoduleCondition p.1 p.2 c' x
def SubgroupZModMemPtsCondition_2 : Prop := AdelicGaloisAction.UniformBoundsCondition fun D D' E e => ∀ P P' (c : ℝ), 0 < c → ∃ (Q : memPts E.n) (c' : ℝ), 0 < c' ∧
  ∀ y y', D.KillingFormToSubmoduleCondition P c y → D'.KillingFormToSubmoduleCondition P' c y' → E.KillingFormToSubmoduleCondition Q c' (AdelicGaloisAction.degreeOfEqMinpoly e y y')
def CardConditionCondition_5 : Prop := ∀ g, SiegelModularVarieties.PrimesPminLogPminData fun M => 3 ∣ M → ∀ L M', 0 < L → M ∣ L → 0 < M' → M ∣ M' → ∀ r (B : SubmoduleFinAttributeCandData g) (κ κ' : Type) [Fintype κ] [Fintype κ']
  (θ : MatrixMvPolynomialCondition B.D.n ℝ → κ → ℂ) (θ' : MatrixMvPolynomialCondition B.D.n ℝ → κ' → ℂ) 𝒯 finiteSet, B.D.Base M θ 𝒯 → B.D.Base M' θ' finiteSet → ∀ W,
    SiegelModularVarieties.F.ClosedImpl (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity (OptimalSubvarieties.co M) θ)) W ↔ SiegelModularVarieties.F.ClosedImpl (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity (OptimalSubvarieties.co L) θ')) W ∧ fixedFieldMemIcc M W = W
def ClosedFormsCondition_3 : Prop := ValuationSubringIsTranscendenc fun _ D μ₀ => ∀ Γ W, DimCondition D μ₀ Γ → (SiegelModularVarieties.F.ClosedImpl (hermitianDomain D μ₀) (forms D μ₀ Γ) W ↔
  SiegelModularVarieties.F.ClosedImpl (hermitianDomain D μ₀) (forms D.numberFieldEqOne μ₀ Γ) W ∧ OptimalSubvarieties.isGaloisLeFinrank (Eqv D Γ) W = W)
def SubMembershipValuationPrimes : Prop := ∀ (D : Dt) y, ∀ γ ∈ D.subMembership 3, (∀ (n : ℕ) (x : Fin n → FlipCondition D.n ℤ) V, D.valuationPrimes V y → MonodromyBounds.Stab (MonodromyBounds.Dd y y) (Set.range x) →
    (∀ a ∈ D.pp y, a ∈ submoduleInProof_2 V ↔ ∀ z : FlipCondition D.n ℝ, (∀ i, Commute (MonodromyBounds.spanInsert (x i)) z) → MonodromyBounds.Dd a a z = 0) →
    (∀ i, MonodromyBounds.spanInsert (γ.1 * x i * (γ⁻¹).1) ∈ MonodromyBounds.submoduleInProof_67 (Set.range x)) → V.map (algebraMapIffMul γ).mulVecLin = V) ∧
  ∀ v w, ValuationPrimesCastCondition D y v w → ValuationPrimesCastCondition D (arithmeticAction γ y) (γ.1 * v * (γ⁻¹).1) (γ.1 * w * (γ⁻¹).1)
end MixedShimura
