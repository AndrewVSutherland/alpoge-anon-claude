import P.BombieriLangHeights.GeneralTypeModels.GeneralType
import P.BombieriLangHeights.GeneralTypeModels.Regular

noncomputable section

open Polynomial Function
open scoped Classical

namespace Arithmetic.MinimalPeriodExistsTheory

open Arithmetic.V.SchemeSetting

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {e n : ℕ}

def sumMonomial_4 (D : Derivation k K K) (f : K[X]) : K[X] := f.sum fun i a => monomial i (D a)
def subringMembership [NeZero n] (Z : FinSubfieldOverData K e n) (D : Fin e → Derivation k K K) : K :=
  matrixCons_5 Z.f (fun i => sumMonomial_4 (D i) Z.f) / (Z.finInf - 1)
def DetIdentityCondition (z : Fin e → K) (D : Fin e → Derivation k K K) : Prop := ∀ i j, D i (z j) = if i = j then 1 else 0
structure SubMatrixLowRelEqCases (k : Type) [Field k] [Algebra k K] (Z : FinSubfieldOverData K e n) : Prop where
  zero : Z.x 0 = 0
  one : Z.x 1 = 1
  gen : IntermediateField.adjoin k (Set.range Z.x) = ⊤
  dim : HasTrdeg k K e
def Over (Z : FinSubfieldOverData K e n) (Z' : LocGeneralPositionCondition (AlgebraicClosure K) e n) : Prop :=
  Z'.f = Z.f.map (algebraMap K _) ∧ ∀ a, Z'.x a = algebraMap K _ (Z.x a)
def ArithmeticRelativeFormCarrier (k : Type) [Field k] [Algebra k K] (O : ValuationSubring K) (z : Fin e → K) (i₀ : Fin e) : Prop :=
  (∀ i, z i ∈ O) ∧ z i₀ ≠ 0 ∧ O.valuation (z i₀) < 1 ∧ (∀ y : K, y ≠ 0 → ∃ m : ℤ, O.valuation y = O.valuation (z i₀) ^ m) ∧
    ∀ P : MvPolynomial {i // i ≠ i₀} k, P ≠ 0 → O.valuation (MvPolynomial.aeval (fun i => z i.1) P) = 1
end

def SubringCondition (P : ∀ (k K : Type) [Field k] [Field K] [Algebra k K], ℕ → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (e : ℕ), 1 ≤ e → HasTrdeg k K e →
    (⊤ : IntermediateField k K).FG → P k K e

def UnitIsUnitPosEuclideanDomainData : Prop := SubringCondition fun k K _ _ _ e => ∀ O : ValuationSubring K, IsDivisorial k e O →
  ∃ (z : Fin e → K) (i₀ : Fin e), ArithmeticRelativeFormCarrier k O z i₀
def DifferentiableOnIccCondition : Prop := SubringCondition fun k K _ _ _ e => ∀ (O : ValuationSubring K) (z : Fin e → K) (i₀ : Fin e),
  ArithmeticRelativeFormCarrier k O z i₀ → ∃ D : Fin e → Derivation k K K, DetIdentityCondition z D ∧ (∀ i, ∀ y ∈ O, D i y ∈ O) ∧
    ∀ δ : Derivation k K K, δ = ∑ i, δ (z i) • D i
def Frame : Prop := SubringCondition fun k K _ _ _ e => ∀ O : ValuationSubring K, IsDivisorial k e O →
  ∃ (v : AbsoluteValue (AlgebraicClosure K) ℝ) (q : ℝ) (z : Fin e → K) (i₀ : Fin e) (D : Fin e → Derivation k K K)
    (D' : Fin e → Derivation k (AlgebraicClosure K) (AlgebraicClosure K)), lamInProof v ∧ 0 < q ∧ q < 1 ∧
    (∀ y : K, y ∈ O ↔ v (algebraMap K _ y) ≤ 1) ∧ v (algebraMap K _ (z i₀)) = q ∧
    (∀ y : K, y ≠ 0 → ∃ m : ℤ, v (algebraMap K _ y) = q ^ m) ∧ (∀ i, z i ∈ O) ∧ DetIdentityCondition z D ∧
    (∀ i, ∀ y ∈ O, D i y ∈ O) ∧
    (∀ i y, D' i (algebraMap K _ y) = algebraMap K _ ((if i = i₀ then z i₀ else 1) * D i y)) ∧
    ∀ i h, v (D' i h) ≤ v h
def SubringConditionDerivationCondition : Prop := SubringCondition fun k K _ _ _ e => ∀ (ι : Type) (y : ι → K) (m : ℕ) (H : K)
  (Ω : (Fin e → Derivation k K K) → K), IntermediateField.adjoin k (Set.range y) = ⊤ → H ≠ 0 →
  (∀ (A : Matrix (Fin e) (Fin e) K) D, Ω (fun i => ∑ j, A i j • D j) = A.det * Ω D) →
  (∀ z D, DetIdentityCondition z D → Ω D ≠ 0) →
  (∀ O : ValuationSubring K, IsDivisorial k e O → ∃ z D, (∀ i, z i ∈ O) ∧ DetIdentityCondition z D ∧ Ω D ^ m * H ∈ O ∧
    ∀ a, Ω D ^ m * H * y a ∈ O) → IsGeneralType k K e

def CharZeroNeZeroCondition (P : ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (e n : ℕ) [NeZero n], FinSubfieldOverData K e n → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (e n : ℕ) [NeZero n] (Z : FinSubfieldOverData K e n),
    SubMatrixLowRelEqCases k Z → P k K e n Z

def IndepCondition : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (e n : ℕ) [NeZero n] (f : K[X]), 1 ≤ e →
  e + 2 ≤ n → SubmoduleMatrixMemIncData k (e + 1) n f → ∃ Z : FinSubfieldOverData K e n, SubMatrixLowRelEqCases k Z
def DerivationMatrixConsCondition : Prop := CharZeroNeZeroCondition fun k K _ _ _ e _ _ Z => ∀ (z : Fin e → K) (D : Fin e → Derivation k K K), DetIdentityCondition z D →
  matrixCons_5 Z.f (fun i => sumMonomial_4 (D i) Z.f) ≠ 0
def FinInfFilterConditionCondition : Prop := CharZeroNeZeroCondition fun _ _ _ _ _ _ _ _ Z => Z.finInf ≠ 1
def FilterCondition : Prop := CharZeroNeZeroCondition fun _ _ _ _ _ _ _ _ Z => ∃ Z', Over Z Z'
def GenusSubmoduleCondition : Prop := CharZeroNeZeroCondition fun k K _ _ _ e n _ Z => ∀ S, 2 ≤ e → e + 3 ≤ n → GenusBoxCondition e n S →
  ∀ O : ValuationSubring K, IsDivisorial k e O → ∃ (z : Fin e → K) (D : Fin e → Derivation k K K),
    (∀ i, z i ∈ O) ∧ DetIdentityCondition z D ∧ subringMembership Z D ^ (expBound e n * (expBound e n + 1)) * Z.existsMatrixTrace S ^ (expBound e n + 1) ∈ O ∧
    ∀ a, subringMembership Z D ^ (expBound e n * (expBound e n + 1)) * Z.existsMatrixTrace S ^ (expBound e n + 1) * Z.x a ∈ O

def ModelSubmoduleCondition_2 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (d n : ℕ) (f : K[X]),
  2 ≤ d → 0 < n → f.natDegree = d → IsPeriodicPt (fun z => f.eval z) n 0 → f.eval 0 = 1 →
  IntermediateField.adjoin k (Set.range f.coeff) = ⊤ → ∀ s : Fin d → K, ¬ AlgebraicIndependent k s
def NumberFieldMvPolynomialCondition_159 : Prop := ∀ (d n : ℕ) (F : Type) [Field F] [NumberField F], 3 ≤ d → d + 2 ≤ n →
  ∀ u : Fin (d - 1) → Fin (d + 1), ∃ Ψ : MvPolynomial (Fin (d - 1)) F, Ψ ≠ 0 ∧ ∀ f : F[X], f.natDegree = d →
    minimalPeriod (fun z => f.eval z) 0 = n → f.eval 0 = 1 → MvPolynomial.eval (fun i => f.coeff (u i)) Ψ = 0
def NumberFieldMvPolynomialCondition_145 : Prop := ∀ (d n : ℕ) (F : Type) [Field F] [NumberField F], 3 ≤ d → d + 2 ≤ n →
  ∃ Ψ : MvPolynomial (Fin (d + 1)) F, Ψ ≠ 0 ∧ ∀ (f : F[X]) (x : F), f.natDegree = d →
    minimalPeriod (fun z => f.eval z) x = n → MvPolynomial.eval (fun i : Fin (d + 1) => f.coeff i) Ψ = 0

structure BirationalData : Prop where
  pairwiseEqInjOn : MeasurableSetAnalyticAtCondition
  hMap_284 : MeasurableSetAnalyticAtCondition → IsAlgClosedCharZeroCondition_25
  normLePadicAlgCl : IsAlgClosedCharZeroCondition_25 → CoeffFrameCondition
  algebraicIndependentIdentity : valuationInProof
  steps : valuationInProof → BoundCondition
  valuationInProof_85 : valuationInProof → WittVectorData → FrameValuationCondition_2
  classes : valuationInProof → WittVectorData
  dual : Dual
  rangeBoundEqValuation : Dual → ForAllDataZModCondition_4
  edge : MvPolynomialWittVectorDegJacData
  trace : HeightOneSpectrumValuationIdentity
  lift : valuationInProof → Lift
  back : valuationInProof → MvPolynomialWittVectorDegJacData → HeightOneSpectrumValuationIdentity → Lift → NumberFieldSubalgebraCondition_9
  valuationDual : CoeffFrameCondition → valuationInProof → WittVectorData → Dual → MvPolynomialWittVectorDegJacData → HeightOneSpectrumValuationIdentity → Lift → ForAllDataIdealMembershipCondition
  below : valuationInProof → WittVectorData → Dual → MvPolynomialWittVectorDegJacData → HeightOneSpectrumValuationIdentity → Lift → BelowInProof
  isometric : FrameValuationCondition_2 → ForAllDataZModCondition_4 → MvPolynomialWittVectorDegJacData → NumberFieldSubalgebraCondition_9 → ForAllDataIdealMembershipCondition → BelowInProof → ForAllDataCondition_6
  minor : AbsoluteValueMatrixCondition_10
  covolume : Dual → HeightOneSpectrumValuationIdentity → ForAllDataCondition_6 → AbsoluteValueMatrixCondition_10 → ForAllDataZModCondition
  hMap_272 : ForAllDataZModCondition → ForAllDataZModCondition_3
  smooth : CoeffFrameCondition → AbsoluteValueMatrixCondition_10 → SmoothImpl
  count : CountImpl
  logIdentity_32 : valuationInProof → CountImpl → ForAllDataZModCondition_2
  cases : valuationInProof → BoundCondition → WittVectorData → ForAllDataZModCondition_2 → ForAllDataPlaceCondition
  theta : valuationInProof → BoundCondition → ForAllDataZModCondition_2 → ForAllDataPlaceCondition → AddSubmonoidIsFormCondition
  extra : valuationInProof → BoundCondition → ForAllDataZModCondition_2 → VariantsImpl
  regular : valuationInProof → BoundCondition → ForAllDataZModCondition_2 → ForAllDataPlaceCondition → AddSubmonoidIsFormCondition → VariantsImpl → RegularImpl
  edgeInProof_4 : NeZeroCondition
  discrete : UnitIsUnitPosEuclideanDomainData
  comapBound : DifferentiableOnIccCondition
  frame : UnitIsUnitPosEuclideanDomainData → DifferentiableOnIccCondition → Frame
  linar : SubringConditionDerivationCondition
  isDedekindDomainNeIsIntegral : IndepCondition
  edgeInProof_5 : DerivationMatrixConsCondition
  smoothInProof_21 : SmoothImpl → DerivationMatrixConsCondition → FinInfFilterConditionCondition
  specIdentity : FilterCondition
  valuationSmooth : valuationInProof → ForAllDataZModCondition_3 → SmoothImpl → RegularImpl → Frame → DerivationMatrixConsCondition → FinInfFilterConditionCondition → FilterCondition → GenusSubmoduleCondition
  addGt_47 : NeZeroCondition → SubringConditionDerivationCondition → IndepCondition → DerivationMatrixConsCondition → FinInfFilterConditionCondition → FilterCondition → GenusSubmoduleCondition → GeneralTypeImpl
  dimension : ModelSubmoduleCondition_2
  generalType_6 : BombieriLang → GeneralTypeImpl → ModelSubmoduleCondition_2 → NumberFieldMvPolynomialCondition_159
  hMap_264 : NumberFieldMvPolynomialCondition_159 → NumberFieldMvPolynomialCondition_145
  baseFieldInProof : AbcStatement.NumberFieldMvPolynomialCondition_113 → NumberFieldMvPolynomialCondition_145 → ModelIntermediateFieldCondition
  mvPolynomialDistinct : AlgOfSizeQuotOfSizeCondition
  cardInProof_4 : Exists
  dense : OverValuationCondition_2

theorem BirationalData.generalType_2 (h : BirationalData) : GeneralTypeImpl ∧ AlgOfSizeQuotOfSizeCondition ∧ Exists := by
  have hr := h.normLePadicAlgCl (h.hMap_284 h.pairwiseEqInjOn)
  have hg := h.algebraicIndependentIdentity
  have hs := h.steps hg
  have hc := h.classes hg
  have hl := h.lift hg
  have hi := h.isometric (h.valuationInProof_85 hg hc) (h.rangeBoundEqValuation h.dual) h.edge (h.back hg h.edge h.trace hl)
    (h.valuationDual hr hg hc h.dual h.edge h.trace hl) (h.below hg hc h.dual h.edge h.trace hl)
  have ht := h.hMap_272 (h.covolume h.dual h.trace hi h.minor)
  have hm := h.smooth hr h.minor
  have hra := h.logIdentity_32 hg h.count
  have hca := h.cases hg hs hc hra
  have hreImpl := h.regular hg hs hra hca (h.theta hg hs hra hca) (h.extra hg hs hra)
  have hNeInProof := h.smoothInProof_21 hm h.edgeInProof_5
  exact ⟨h.addGt_47 h.edgeInProof_4 h.linar h.isDedekindDomainNeIsIntegral h.edgeInProof_5 hNeInProof h.specIdentity
    (h.valuationSmooth hg ht hm hreImpl (h.frame h.discrete h.comapBound) h.edgeInProof_5 hNeInProof h.specIdentity), h.mvPolynomialDistinct, h.cardInProof_4⟩

theorem BirationalData.zilberPinkConjectureEqToL_2 (h : BirationalData) (hB : BombieriLang) (hM : AbcStatement.NumberFieldMvPolynomialCondition_113) :
    ModelIntermediateFieldCondition ∧ OverValuationCondition_2 :=
  ⟨h.baseFieldInProof hM (h.hMap_264 (h.generalType_6 hB h.generalType_2.1 h.dimension)), h.dense⟩

end Arithmetic.MinimalPeriodExistsTheory
