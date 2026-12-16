import P.IntegralShimuraModels.AutomorphicGradedModel.MatrixCondition
import P.IntegralShimuraModels.AutomorphicGradedModel.DomMvPowerSeries

set_option autoImplicit false
noncomputable section
namespace PureShimura.LieSubmoduleSubmoduleCondition_2
open Matrix PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.IntegralExpansions PureShimura.HeckeFrobenius
open matrixInProof_3 (valuationSubringInProof DenEqvCondition Eqv ContainsSpecialLinearImpl isAlgebraicIff algebraicIndependentEqZero HasDerivAtCondition subfieldInProof_2 MvPolynomialIsHomogeneousCondition_4)

section
variable {T : subgroupInProof} (m : T.AlgebraicNumbersMatrixIntermediate) (V : ValuationSubring ℂ) (q : ℕ)
def TorCondition (β : T.G) (w : ValuationSubring T.Ω) : Prop :=
  m.valuationInProof V w ∧ ∃ u, ∀ i, w.valuation (u * T.ι (T.ρ β⁻¹ (m.z i)) - T.ι (m.z i) ^ q) < 1
def modularFormInProof (y y' : T.X) : Prop := m.Pt V y ∧ ∃ u, ∀ i, V.valuation (u * T.ev y' (m.z i) - T.ev y (m.z i) ^ q) < 1
def subgroupRingAut (Φ : valuationSubringArithmeticAction T) (τ : matrixInProof_7 T) : Prop := ∀ i, subringInProof_21 V (τ (Φ (m.z i))) ∧ ∀ j, subringInProof_5 V (τ (Φ (m.z i) * m.z j ^ q - Φ (m.z j) * m.z i ^ q))
def valuationSubringTotalDegree {G : Type} [Group G] (Γ : Subgroup G) (𝓗 : Set G) (N : ℕ) : Prop := (∀ β ∈ 𝓗, ∀ γ ∈ Γ, γ * β ∈ 𝓗 ∧ β * γ ∈ 𝓗) ∧
  ∃ S : Finset G, S.card < N ∧ ∀ β ∈ 𝓗, ∃ t ∈ S, t⁻¹ * β ∈ Γ
def SecNilIsNilpotentSecData (Y : Set T.X) : Prop := ∀ j, ∀ a : m.A V ⊤, T.matrixInProof_16 j a.1 → (∀ y ∈ Y, V.valuation (T.ev y a.1) < 1) → a ∈ m.aevalIdentity_2 V ⊤
def UnivImageCondition (A : Subgroup T.G) (γ : T.G) (w w' : ValuationSubring T.Ω) : Prop :=
  ∀ f ∈ T.aevalEqU A, (T.ι f ∈ w ↔ T.ι (T.ρ γ f) ∈ w') ∧ (w.valuation (T.ι f) < 1 ↔ w'.valuation (T.ι (T.ρ γ f)) < 1)
def AnalyticAtFderivCondition_2 (p : ℕ) (A : Subgroup T.G) (w : ValuationSubring T.Ω) : Prop :=
  ∀ f ∈ T.aevalEqU A, ∀ N : ℕ, ∃ a ∈ KInProof T ⊤ (.range m.z), w.valuation (T.ι f - a) ≤ w.valuation p ^ N
end
def ModularFormValuationCondition : Prop := SubmoduleCharZeroCondition fun T m V p => ∀ (E : Finset T.G) Y, SecNilIsNilpotentSecData m V Y → (∀ y ∈ Y, m.Pt V y ∧ ∀ β ∈ E, modularFormInProof m V p y (β • y)) →
  ∃ w, m.valuationInProof V w ∧ (∀ β ∈ E, TorCondition m V p β w) ∧ ∀ f ∈ m.B V ⊥, (∀ y ∈ Y, V.valuation (T.ev y f) = 1) → w.valuation (T.ι f) = 1
def SubfieldValuationCondition : Prop := ∀ (Ω : Type) [Field Ω] (K L : Subfield Ω) w π N (f : ℕ) (x : Fin f → Ω), TotalDegreeTopCondition K L N → LieSubtypeCondition K w π → AlgebraicIndependentIntermediate K L w x →
  N < 2 * f → ∀ y ∈ L, (w.valuation y < 1 → w.valuation y ≤ w.valuation π)
def PtsCondition : Prop := SubmoduleCharZeroCondition fun T m V p => ∀ w, m.valuationInProof V w → ∃ (j : ℕ) (x : Fin (p ^ T.n) → m.A V ⊤), (∀ i, T.matrixInProof_16 j (x i).1) ∧
  ∀ c : _ → MvPolynomial m.κ (T.coeffEqSupport V ⊤), ∀ d, (∀ i, (c i).IsHomogeneous d) →
    w.valuation (T.ι (∑ i, MvPolynomial.aeval (fun l => m.z l ^ p) (c i) * (x i).1)) < 1 →
      ∀ i, w.valuation (T.ι (MvPolynomial.aeval (fun l => m.z l ^ p) (c i))) < 1
def IdealMvPolynomialCondition_61 : Prop := SubmoduleCharZeroCondition fun T m V p => ∀ 𝓗, valuationSubringTotalDegree m.Γ 𝓗 (2 * p ^ T.n) → ∀ β ∈ 𝓗, ∀ w, TorCondition m V p β w → AnalyticAtFderivCondition_2 m p (m.Γ ⊓ cjImpl β m.Γ) w ∧
  ∀ β' ∈ 𝓗, (TorCondition m V p β' w → β' * β⁻¹ ∈ m.Γ) ∧ ∀ w', TorCondition m V p β' w' →
    ∃ γ ∈ m.Γ, β' * γ * β⁻¹ ∈ m.Γ ∧ UnivImageCondition (m.Γ ⊓ cjImpl β m.Γ) γ w w'
def ElimConditionHcoordEachCondition : Prop := FinrankValuationConditionCondition → cardOnePoint → SubfieldSubringCondition → SubringSubCondition → DiffContDiffOnDifferentiableOnData → SubfieldValuationCondition → PtsCondition → SubalgebraSubmoduleSubmodule → SubalgebraExpSymCondition → IdealMvPolynomialCondition_61
def AlgebraicNumbersMatrixCondition_2 : Prop := SubmoduleCharZeroCondition fun T m V p => ∀ β w, TorCondition m V p β w → AnalyticAtFderivCondition_2 m p (m.Γ ⊓ cjImpl β m.Γ) w → ∃ s Φ j, ∃ e ∈ m.B V (m.Γ ⊓ cjImpl β m.Γ),
  s.1 ∈ AlgebraicNumbersImpl ∧ PbImpl s β Φ ∧ T.matrixInProof_16 j e ∧ w.valuation (T.ι e) = 1 ∧ (∀ i, e * Φ (m.z i) ∈ m.B V ⊥) ∧
    ∀ y I τ, OverValuationCondition m V y I τ → V.valuation (T.ev y e) = 1 → subringInProof_3 m V w (m.Γ ⊓ cjImpl β m.Γ) y ∧ m.Pt V (s • β • y) ∧ subgroupRingAut m V p Φ τ
def MatrixValuationCondition_2 : Prop := FinrankValuationConditionCondition → cardOnePoint → IsCompactSpanBoundCondition → ValuationSubringAevalCondition → SubalgebraSubmoduleSubmodule → IsIntegralMatrixCondition → AlgebraicNumbersMatrixCondition_2
def MatrixValuationCondition_3 : Prop := SubmoduleCharZeroCondition fun T m V p => ∀ 𝓗, valuationSubringTotalDegree m.Γ 𝓗 (2 * p ^ T.n) → ∀ β ∈ 𝓗, ∀ w j, ∀ e ∈ m.B V (m.Γ ⊓ cjImpl β m.Γ), TorCondition m V p β w →
  T.matrixInProof_16 j e → w.valuation (T.ι e) = 1 → ∃ j', ∃ h : m.A V ⊤, T.matrixInProof_16 j' h.1 ∧ h ∉ m.aevalIdentity_2 V ⊤ ∧ ∀ y, m.Pt V y →
    V.valuation (T.ev y h.1) = 1 → ∃ γ ∈ m.Γ, V.valuation (T.ev (γ • y) e) = 1 ∧ modularFormInProof m V p y ((β * γ) • y) ∧
      ∀ β' ∈ 𝓗, modularFormInProof m V p y (β' • y) → β' * (β * γ)⁻¹ ∈ m.Γ
def ZpowersRationalPointCondition_2 : Prop := IsIntegralMatrixCondition → CharZeroIsAlgClosedCondition_5 → ModularFormValuationCondition → IdealMvPolynomialCondition_61 → AlgebraicNumbersMatrixCondition_2 → MatrixValuationCondition_3
def ZpowersRationalPointCondition : Prop := SubmoduleCharZeroCondition fun T m V p => ∀ η η' β δ s Φ s' Φ' x I τ I' τ' σ Ψ A, β * η = η' * δ → intermediateFieldAlgebraicClosure m V (.zpowers η) →
  intermediateFieldAlgebraicClosure m V (.zpowers η') → PbImpl s δ Φ → s • δ • x = x → OverValuationCondition m V x I τ → m.RationalPointInProof AlgebraicNumbersImpl x → IsAlgebraicCoeffCondition V p σ → toRingHomInProof m σ Ψ A x → A ∈ T.Op →
  A ≤ m.Γ ⊓ cjImpl η m.Γ → (∀ i, Ψ (T.ρ η⁻¹ (m.z i)) = T.ρ η'⁻¹ (m.z i)) → modularFormInProof m V p (η • x) (η' • x) ∧ (PbImpl s' β Φ' →
    OverValuationCondition m V (η • x) I' τ' → m.Pt V (s' • β • η • x) → subgroupRingAut m V p Φ' τ' → subringPadicAlgCl m V Φ' ⊥ (η • x) → subgroupRingAut m V p Φ τ ∧ subringPadicAlgCl m V Φ ⊥ x)
def SubmoduleCondition_79 : Prop := FinrankValuationConditionCondition → GeneralTypeIsAlgebraicCondition → ValuationSubringAevalCondition → RationalPointAlgebraicNumbers → IsIntegralMatrixCondition → ZpowersRationalPointCondition
def SubmoduleMatrixCondition_24 : Prop := SubmoduleCharZeroCondition fun T m V p => ∀ s g Φ x I τ w, PbImpl s g Φ → OverValuationCondition m V x I τ → m.Pt V (s • g • x) → subgroupRingAut m V p Φ τ → submoduleInProof_3 m V τ w →
  TorCondition m V p g w ∧ (endInProof m V p s g Φ x I τ → subringPadicAlgCl m V Φ ⊥ x → AnalyticAtFderivCondition_2 m p (m.Γ ⊓ cjImpl g m.Γ) w → ∃ j, ∃ h ∈ m.A V ⊤, T.matrixInProof_16 j h ∧
    V.valuation (T.ev x h) = 1 ∧ ∀ y, V.valuation (T.ev y h) = 1 → subringInProof_3 m V w (m.Γ ⊓ cjImpl g m.Γ) y →
      m.Pt V (s • g • y) ∧ subringPadicAlgCl m V Φ (m.Γ ⊓ cjImpl g m.Γ) y)
def MatCondition_4 : Prop := FinrankValuationConditionCondition → cardOnePoint → ValuationSubringAevalCondition → SubalgebraExpSymCondition → RationalPointAlgebraicNumbers → ValuationSubringMvPowerSeries → IsIntegralMatrixCondition → SubmoduleMatrixCondition_24

def submoduleInProof_44 (D : Dt) (p M : ℕ) (δ : FlipCondition D.n ℚ) : Set (FlipCondition D.n ℚ) :=
  {β | DenEqvCondition D D p β ∧ Eqv p M β 1 ∧ ∃ d η η', d.Coprime p ∧ DenEqvCondition D D d η ∧ DenEqvCondition D D d η' ∧ β * η = η' * δ}
def SubringSubmoduleCondition_3 : Prop := ∀ D c 𝔱 M, ContainsSpecialLinearImpl D c 𝔱 → 0 < M → 3 ∣ M → FiniteDimensionalValuationSubring fun p v => ∀ δ, PrimrecPrimrecRelCondition v c 𝔱 δ → δ ∈ submoduleInProof_44 D p M δ ∧
  ∃ S : Finset (FlipCondition D.n ℚ), S.card < 2 * p ^ complexDimension D.L D.y₀ ∧ ∀ β ∈ submoduleInProof_44 D p M δ, ∃ t ∈ S, t ∈ submoduleInProof_44 D p M δ ∧ ∃ γ ∈ D.subMembership M, β = t * isAlgebraicIff γ.1
def ValuationSubringPrimeCondition_2 : Prop := ∀ (p : ℕ) (V : ValuationSubring ℂ), p.Prime → V.valuation p < 1 → ∃ σ, IsAlgebraicCoeffCondition V p σ
def SubgroupZModLamCondition : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData), expAevalIdentity fun _ v => ∀ d α y, DenEqvCondition D D d α → MvPolynomialIsHomogeneousCondition_4 v C y → MvPolynomialIsHomogeneousCondition_4 v C (algebraicIndependentEqZero α y)
variable {p : ℕ} (v : valuationSubringInProof p) {D : Dt} (C : D.BaseBaseIsAlgebraicYData) {T : subgroupInProof} (o : SubgroupMatRangeMatData T D) (m : T.AlgebraicNumbersMatrixIntermediate)
def ValuationValuationSubringCondition (y y' : MatrixMvPolynomialCondition D.n ℝ) : Prop := ∃ i, HasDerivAtCondition v C i y ∧ HasDerivAtCondition v C i y' ∧
  ∀ j, v.V.valuation (C.θ 3 y' j / C.θ 3 y' i - (C.θ 3 y j / C.θ 3 y i) ^ p) < 1
structure DenArithmeticActionCondition (δ : T.G) : Prop where
  one : ∃ (k : ℕ) (h : MvPolynomial (Fin (C.r 3)) v.V), h.IsHomogeneous k ∧ (∃ y, subfieldInProof_2 v C h y) ∧ ∀ y, subfieldInProof_2 v C h y → ∃ γ ∈ D.subMembership 3,
    ValuationValuationSubringCondition v C y (algebraicIndependentEqZero (o.mat δ * isAlgebraicIff γ.1) y) ∧ ∀ β ∈ submoduleInProof_44 D p 3 (o.mat δ), ValuationValuationSubringCondition v C y (algebraicIndependentEqZero β y) → ∃ γ' ∈ D.subMembership 3, β = isAlgebraicIff γ'.1 * (o.mat δ * isAlgebraicIff γ.1)
  adjoinLeSubmodule : matrixInProof_3.Stab v C 1 {β | ∃ γ ∈ D.subMembership 3, ∃ γ' ∈ D.subMembership 3, β = isAlgebraicIff γ'.1 * (o.mat δ * isAlgebraicIff γ.1)}
  colIdentitySubringValuation : ∀ s Φ y I τ, PbImpl s δ Φ → OverValuationCondition m v.V y I τ → (∃ u : matrixInProof_9 T ℂ, ∃ t : ℂˣ, IsUnit u ∧ m.Pt v.V (t • δ • y) ∧
    ∀ i, subringInProof_5 v.V (u * τ (Φ (m.z i)) - τ (m.z i) ^ p)) → matrixInProof_3.frameInProof v C (o.mat δ) (o.pr y)
def QuotientSetoidCarrier : Prop := DerivationSubringCondition fun _ C c 𝔱 M _ o m => M = 3 → FiniteDimensionalValuationSubring fun _ v => ∀ δ, PrimrecPrimrecRelCondition v c 𝔱 (o.mat δ) → DenArithmeticActionCondition v C o m δ
def SubgroupZModModelCondition : Prop := AdelicGaloisAction.modelInProof_2 → YUCondition → FinrankValuationConditionCondition → ValuationSubringAevalCondition → SubmoduleValuationCondition → IsIntegralMatrixCondition → ModularFormValuationCondition → IdealMvPolynomialCondition_61 → AlgebraicNumbersMatrixCondition_2 → MatrixValuationCondition_3 → ZpowersRationalPointCondition → SubmoduleMatrixCondition_24 → SubringSubmoduleCondition_3 → ValuationSubringPrimeCondition_2 → SubgroupZModLamCondition → ExpSymMatCondition → ElimMvPolynomialCondition → ContainsSpecialLinearExistsSingle →
  SubringExistsSingleCondition → matrixInProof_72 → SubmoduleCompletionCoprimeCondition → ExpSymCoprimeCondition → CoprimeSubalgebraConditionCondition_2 → ValuationSubringPrimeCondition
def SubgroupZModModelCondition_2 : Prop := AdelicGaloisAction.modelInProof_2 → AdelicGaloisAction.ExpSymSubgroupCondition → YUCondition → CoreConditionSpanInsertCondition → FinrankValuationConditionCondition → cardOnePoint → GeneralTypeIsAlgebraicCondition → ValuationSubringAevalCondition → CharZeroMvPolynomialCondition_3 → SubmoduleValuationCondition → SubringIsDomainCondition → IsIntegralMatrixCondition → SubalgebraSubmoduleSubmodule → MatrixSubringCondition_6 → IdealMvPolynomialCondition_61 → MatrixValuationCondition_3 → SubmoduleMatrixCondition_24 → SubringSubmoduleCondition_3 →
  ValuationSubringPrimeCondition → ElimMvPolynomialCondition → ContainsSpecialLinearExistsSingle → SubringExistsSingleCondition → matrixInProof_72 → SubmoduleCompletionCoprimeCondition → ExpSymCoprimeCondition → MeasurableSpaceMeasureCondition_2 → CoprimeSubalgebraConditionCondition_3 → CoprimeSubalgebraConditionCondition → QuotientSetoidCarrier

end PureShimura.LieSubmoduleSubmoduleCondition_2
