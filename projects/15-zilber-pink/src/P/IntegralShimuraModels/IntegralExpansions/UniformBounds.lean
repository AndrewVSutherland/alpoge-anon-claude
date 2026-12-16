import P.IntegralShimuraModels.AutomorphicGradedModel.SubgroupZModModelCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.FrobeniusCongruences
open Matrix PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.IntegralExpansions PureShimura.HeckeFrobenius
open LieSubmoduleSubmoduleCondition_2 (modularFormInProof valuationSubringTotalDegree UnivImageCondition submoduleInProof_44 SubringSubmoduleCondition_3 ValuationSubringPrimeCondition_2 SubgroupZModLamCondition QuotientSetoidCarrier)
open matrixInProof_3 (valuationSubringInProof DenEqvCondition Eqv ContainsSpecialLinearImpl isAlgebraicIff algebraicIndependentEqZero)

def submoduleMatrix : Prop := SubmoduleCharZeroCondition fun T m V p => ∀ 𝓗 δ s Φ x I τ (Δ : Subgroup T.G), valuationSubringTotalDegree m.Γ 𝓗 (2 * p ^ T.n) → δ ∈ 𝓗 → PbImpl s δ Φ → s • δ • x = x →
  OverValuationCondition m V x I τ → m.RationalPointInProof AlgebraicNumbersImpl x → MvPolynomialIsHomogeneousCondition_2 m V Δ x → (∀ η ∈ Δ, ∃ η', intermediateFieldAlgebraicClosure m V (.zpowers η) ∧ intermediateFieldAlgebraicClosure m V (.zpowers η') ∧ η' * δ * η⁻¹ ∈ 𝓗 ∧
    modularFormInProof m V p (η • x) (η' • x)) → endInProof m V p s δ Φ x I τ ∧ ∀ w, submoduleInProof_3 m V τ w → ∃ j, ∃ h ∈ m.A V ⊤, T.matrixInProof_16 j h ∧ V.valuation (T.ev x h) = 1 ∧
      ∀ y, V.valuation (T.ev y h) = 1 → subringInProof_3 m V w (m.Γ ⊓ cjImpl δ m.Γ) y → m.Pt V (s • δ • y) ∧ subringPadicAlgCl m V Φ (m.Γ ⊓ cjImpl δ m.Γ) y
def UniformBoundsImpl : Prop := SubmoduleCharZeroCondition fun T m V p => ∀ 𝓗 δ s Φ x I τ, valuationSubringTotalDegree m.Γ 𝓗 (2 * p ^ T.n) → δ ∈ 𝓗 → endInProof m V p s δ Φ x I τ →
  ∃ (j : ℕ) (h : m.A V ⊤), T.matrixInProof_16 j h.1 ∧ h ∉ m.aevalIdentity_2 V ⊤ ∧ ∀ y, m.Pt V y → V.valuation (T.ev y h.1) = 1 →
    ∃ γ ∈ m.Γ, modularFormInProof m V p y ((δ * γ) • y) ∧ ∀ β ∈ 𝓗, modularFormInProof m V p y (β • y) → β * (δ * γ)⁻¹ ∈ m.Γ
section
variable {T : subgroupInProof} (m : T.AlgebraicNumbersMatrixIntermediate) (V : ValuationSubring ℂ) (p : ℕ)
def SumCardNegCardIicData (δ : T.G) (x y : T.X) : Prop := ∀ σ Ψ A, IsAlgebraicCoeffCondition V p σ → toRingHomInProof m σ Ψ A x → subringInProof m A → m.Et V A → ∃ γ ∈ m.Γ ⊓ cjImpl δ m.Γ, ∀ y',
  T.SubgroupEquivSubmoduleCondition σ Ψ A (γ • y) y' → (∀ f ∈ m.B V A, V.valuation (σ (T.ev (γ • y) f) - T.ev (γ • y) f ^ p) < 1) →
    ∃ t : ℂˣ, m.expSym V A (t • δ • γ • y) y'
end
def MatrixIsUnitCondition_2 : Prop := SubmoduleCharZeroCondition fun T m V p => ∀ 𝓗 δ s Φ x I τ s' Φ' y I' τ', valuationSubringTotalDegree m.Γ 𝓗 (2 * p ^ T.n) → δ ∈ 𝓗 → endInProof m V p s δ Φ x I τ →
  PbImpl s' δ Φ' → OverValuationCondition m V y I' τ' → (∃ u : matrixInProof_9 T ℂ, ∃ t : ℂˣ, IsUnit u ∧ m.Pt V (t • δ • y) ∧
    ∀ i, subringInProof_5 V (u * τ' (Φ' (m.z i)) - τ' (m.z i) ^ p)) → SumCardNegCardIicData m V p δ x y

def MatrixContainsSpecialLinearCondition_3 : Prop := N.EqvSymCondition → TorsionPointsIsOfFinAddOrder → matrixInProof_72 → ContainsSpecialLinearComapIdentity → SubringSubmoduleCondition_3
def MatSubmoduleCondition : Prop := IsTranscendenceBasisSubringCondition fun D _ M T o m => ∀ c 𝔱, ContainsSpecialLinearImpl D c 𝔱 → FiniteDimensionalValuationSubring fun p v => ∀ δ, PrimrecPrimrecRelCondition v c 𝔱 (o.mat δ) →
  o.mat δ ∈ submoduleInProof_44 D p M (o.mat δ) ∧ valuationSubringTotalDegree m.Γ (o.mat ⁻¹' submoduleInProof_44 D p M (o.mat δ)) (2 * p ^ T.n)
def CanonicalHeightsContainsSpecial : Prop := F.CanonicalHeightsImpl → SubringSubmoduleCondition_3 → MatSubmoduleCondition
def NumberFieldSubmoduleCondition : Prop := IsTranscendenceBasisSubringCondition fun D C M _ o m => ∀ c 𝔱, ContainsSpecialLinearImpl D c 𝔱 → valuationSubringInProof_8 C c 𝔱 → FiniteDimensionalValuationSubring fun p v => ∀ δ η x (d : ℕ), PrimrecPrimrecRelCondition v c 𝔱 (o.mat δ) →
  o.pr x = c → m.RationalPointInProof AlgebraicNumbersImpl x → d.Coprime p → DenEqvCondition D D d (o.mat η) → m.Pt v.V (η • x) → ∃ η', DenEqvCondition D D d (o.mat η') ∧
    o.mat (η' * δ * η⁻¹) ∈ submoduleInProof_44 D p M (o.mat δ) ∧ modularFormInProof m v.V p (η • x) (η' • x)
def IsProbabilityMeasureCondition : Prop := AdelicGaloisAction.modelInProof_2 → YUCondition → SubringSubmoduleCondition_3 → ValuationSubringPrimeCondition_2 → ContainsSpecialLinearExistsSingle → SubringExistsSingleCondition → matrixInProof_72 → NumberFieldSubmoduleCondition
def AddSubgroupRowCondition : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) c 𝔱, ContainsSpecialLinearImpl D c 𝔱 → FiniteDimensionalValuationSubring fun _ v => ∀ δ, PrimrecPrimrecRelCondition v c 𝔱 δ →
  matrixInProof_3.Stab v C 1 {β | ∃ γ ∈ D.subMembership 3, ∃ γ' ∈ D.subMembership 3, β = isAlgebraicIff γ'.1 * (δ * isAlgebraicIff γ.1)}
def ExtMatrixConditionCondition : Prop := F.CanonicalHeightsImpl → AdelicGaloisAction.modelInProof_2 → YUCondition → CoreConditionSpanInsertCondition → SubringSubmoduleCondition_3 → ContainsSpecialLinearExistsSingle → SubringExistsSingleCondition → matrixInProof_72 → ContainsSpecialLinearComapIdentity → AddSubgroupRowCondition
def ValuationSubringPrimeCondition_4 : Prop := IsTranscendenceBasisSubringCondition fun _ C M _ o m => M = 3 → ∀ p (v : valuationSubringInProof p) x x', p.Prime → m.Pt v.V x →
  (modularFormInProof m v.V p x x' ↔ LieSubmoduleSubmoduleCondition_2.ValuationValuationSubringCondition v C (o.pr x) (o.pr x'))
def MatMatrixCondition : Prop := DerivationSubringCondition fun _ C c 𝔱 M T o m => M = 3 → FiniteDimensionalValuationSubring fun p v => ∀ δ x y i, PrimrecPrimrecRelCondition v c 𝔱 (o.mat δ) → o.pr x = c →
  T.ev x (m.z i) = 1 → m.Pt v.V y → SumCardNegCardIicData m v.V p δ x y → matrixInProof_3.frameInProof v C (o.mat δ) (o.pr y)
def CanonicalHeightsSubgroupZMod_3 : Prop := F.CanonicalHeightsImpl → AdelicGaloisAction.modelInProof_2 → AdelicGaloisAction.ExpSymSubgroupCondition → ElimMvPolynomialCondition → ContainsSpecialLinearExistsSingle → SubringExistsSingleCondition → matrixInProof_72 → SubmoduleCompletionCoprimeCondition → ExpSymCoprimeCondition → MeasurableSpaceMeasureCondition_2 → CoprimeSubalgebraConditionCondition → MatMatrixCondition
def SubgroupZModModelCondition : Prop := submoduleMatrix → MatSubmoduleCondition → NumberFieldSubmoduleCondition → SubgroupZModLamCondition → ElimMvPolynomialCondition → SubmoduleCompletionCoprimeCondition → CoprimeSubalgebraConditionCondition_2 → ValuationSubringPrimeCondition
def SubgroupZModModelCondition_2 : Prop := MBImpl.FullCondition_2 → ValuationSubringAevalCondition → UniformBoundsImpl → MatrixIsUnitCondition_2 → MatSubmoduleCondition → AddSubgroupRowCondition → ValuationSubringPrimeCondition_4 → MatMatrixCondition → ValuationSubringPrimeCondition → ElimMvPolynomialCondition → ContainsSpecialLinearExistsSingle → matrixInProof_72 → SubmoduleCompletionCoprimeCondition → CoprimeSubalgebraConditionCondition_2 → MeasurableSpaceMeasureCondition_2 → CoprimeSubalgebraConditionCondition_3 → CoprimeSubalgebraConditionCondition → QuotientSetoidCarrier

end PureShimura.FrobeniusCongruences
