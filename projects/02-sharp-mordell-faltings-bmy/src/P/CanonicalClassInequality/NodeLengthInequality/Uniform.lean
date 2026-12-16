import P.CanonicalClassInequality.NodeLengthInequality.ArithmeticFixedDegreeCondition
import P.CanonicalClassInequality.NodeLengthInequality.Points

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality

open Module FunctionFieldCurves IntermediateField Parshin.NodalReduction
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

section CMFieldPropertiesImpl

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ} {t : Ω}

structure SubmoduleCondition_5 (E : Ext Ω F ρ r) (N : GenElimCondition L t) (j : (Ω ≃ₐ[N.1] Ω) → CommAlgebraMapNeTopData Ω F F) : Prop where
  base : ∀ γ c, (j γ).τ c = γ c
  fixed : ∀ γ, E.DistCondition L t (j γ)
  one : ∀ f, (j 1).σ f = f
  cont : ∀ f, ∃ N' : GenElimCondition L t, ∀ γ γ', (∀ a ∈ N'.1, γ a = γ' a) → (j γ).σ f = (j γ').σ f

variable (L Ω) in
def EvalGtNcardCondition {ι : Type} [Fintype ι] (s : ι → F) (p : F → Prop) : Prop :=
  ∃ Z : Finset (ι → L), 0 ∉ Z ∧ ∀ l : ι → L, (∀ z ∈ Z, l ⬝ᵥ z ≠ 0) → p (∑ i, coeffEqSupport Ω (l i) * s i)

variable (K : Type) [Field K] [Algebra Ω K] [Algebra F K] (t) (E : Ext Ω F ρ r) (d : Finset (ExplicitConstantsFormCarrier Ω F ρ))

def continuousGtFderiv : IsPrimeTrdegCondition K := idealInclusion (algebraMap F K ∘ fun i : d => i.1.s)

def algebraMapInProof : IsPrimeTrdegCondition K := (1 / 3 : ℚ) • (idealInclusion (algebraMap F K ∘ fun q : E.l => q.1) - (E.k : ℚ) • ringHomBound K t)

def polynomialInProof_5 : IsPrimeTrdegCondition K := continuousGtFderiv K d + algebraMapInProof t K E - idealInclusion (algebraMap F K ∘ fun i : d => i.1.g.2)

variable (L) in
def FormsNcardCondition (n : ℤ) (z : FieldPointAbsoluteValueStrictData L t → ℝ) (q : F) : Prop := ∀ b, ∃ μ, PlaceValuationSubringCondition_2 t E b.1 d μ ∧ sumInProof_4 E.X μ n q ≤ z b

end CMFieldPropertiesImpl

def AlgebraMapCondition_21 (p : ∀ (L Ω F K : Type) [Field L] [Field Ω] [Field F] [Field K] [Algebra L Ω] [Algebra Ω F] [Algebra Ω K]
    [Algebra F K] [IrreducibleSubmoduleCondition Ω F] (_ : Ω) (ρ r : ℕ), Ext Ω F ρ r → (IsPrimeTrdegCondition K →ₗ[ℚ] IsPrimeTrdegCondition K →ₗ[ℚ] ℝ) → Prop) : Prop :=
  GenusExtCondition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (K : Type) [Field K] [Algebra Ω K] [Algebra F K] [IsScalarTower Ω F K],
    ElimInrCondition Ω (algebraMap F K E.X.x) → ∀ B, FinEffectiveFormFinsuppBundleData L t (algebraMap F K E.X.x) B → p L Ω F K t ρ r E B

def IndepCondition : Prop := GenusCondition fun L Ω F _ _ _ _ _ _ t C => ∀ (r : ℕ) (ξ : Fin r → F →ₗ[Ω] Ω) (d : Derivation ℤ Ω Ω)
  (a : Derivation ℤ F F), d t = 1 → (∀ c, d (algebraMap L Ω c) = 0) → RedAlgebraMapMapAlgebraMapOnFunData d a →
  (∀ η ∈ C.X.R 2 0, (∀ i, ξ i η = 0) → flipCondition C.X a η = 0) →
    ∃ (ρ : ℕ) (E : Ext Ω F ρ r) (η : _), E.X = C.X ∧ E.Is L t η ξ ∧ ∀ v, E.Ξ *ᵥ v = 0 → E.κ ⬝ᵥ v = 0

def ValuationSubringIdealCondition_2 : Prop := GenusExtCondition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ =>
  ElimInrCondition Ω (algebraMap F (AlgebraicClosure F) E.X.x) ∧ 0 < finrank Ω⟮E.X.x⟯ F ∧
  ∃ A A', DerivationConstFilterParData L t (algebraMap F (AlgebraicClosure F) E.X.x) A A' ∧
    ∀ f, A (algebraMap F _ f) = algebraMap F _ (E.a f) ∧ A' (algebraMap F _ f) = algebraMap F _ (E.X.D f)

def SubmoduleConditionCondition_25 : Prop := GenusExtCondition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ N₀ : GenElimCondition L t,
  ∃ (N : GenElimCondition L t) (j : _), N₀.1 ≤ N.1 ∧ SubmoduleCondition_5 E N j

def DistConditionImageCondition : Prop := GenusExtCondition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ j, E.DistCondition L t j → ∀ (b b' : FieldPointAbsoluteValueStrictData L t) n d,
  b.MatrixAlgCondition j.τ b' → (SubfieldWittVectorCondition L t E n b'.1 d → SubfieldWittVectorCondition L t E n b.1 (d.image (ExplicitConstantsFormCarrier.valuationStrictBound j))) ∧
    ∀ z y, MatrixTailGtCondition E b'.1 d z y → MatrixTailGtCondition E b.1 (d.image (ExplicitConstantsFormCarrier.valuationStrictBound j)) z y

def DistConditionCountCondition : Prop := GenusExtCondition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ j, E.DistCondition L t j → ∀ (b b' : FieldPointAbsoluteValueStrictData L t) n d μ 𝒱 z,
  b.MatrixAlgCondition j.τ b' → CountImpl t E n b'.1 d μ 𝒱 z → ∃ μ' subInProof_60, CountImpl t E n b.1 (d.image (ExplicitConstantsFormCarrier.valuationStrictBound j)) μ' subInProof_60 z ∧
    ∀ (k : ℤ) q, q ≠ 0 → sumInProof_4 E.X μ' k (j.σ q) = sumInProof_4 E.X μ k q

def MonoFamIsClosedIInterData : Prop := GenusExtCondition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b : FieldPointAbsoluteValueStrictData L t) n d d' y, ValuationCondition L t E n b.1 d y →
  d ⊆ d' → (∀ i ∈ d', i ∈ d ∨ SubmoduleMvPolynomialCondition b.1 d i) → ValuationCondition L t E n b.1 d' y

def UltrafilterTendstoAtTopRepData : Prop := GenusExtCondition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b : FieldPointAbsoluteValueStrictData L t) n d y (c : Ω), c ≠ 0 →
  ValuationCondition L t E n b.1 d y → ValuationCondition L t E n b.1 (d.image (ExplicitConstantsFormCarrier.smImpl c)) y

def BoundedDegreeImpl : Prop := GenusExtCondition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b₀ : FieldPointAbsoluteValueStrictData L t) n d d', SubfieldWittVectorCondition L t E n b₀.1 d →
  IntegralIdentityLogCondition E n d' → ∃ A : Finset Ω, ∀ (b : FieldPointAbsoluteValueStrictData L t) (c c' : Ω), c ≠ 0 → b.1 c' ≤ b.1 c → (∀ a ∈ A, b.1 (c' * a) ≤ b.1 c) →
    ∀ i ∈ d', SubmoduleMvPolynomialCondition b.1 (d.image (ExplicitConstantsFormCarrier.smImpl c)) (i.smImpl c')

def TailGtCountCondition : Prop := GenusExtCondition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ n d, IntegralIdentityLogCondition E n d → CharZeroIsHomogeneousCondition fun b : FieldPointAbsoluteValueStrictData L t =>
  tailGt b.1 d = {v | ∀ j, b.1 (v j) ≤ 1} ∧ MatrixTailGtCondition E b.1 d 0 0 ∧ (∀ v ∈ tailGt b.1 d, b.1 (E.κ ⬝ᵥ v * t) ≤ 1) ∧
  CountImpl t E n b.1 d 0 ∅ 0 ∧ ∀ V, ValuationConditionConjCondition b.1 V → injectiveIdentity d V ≠ 0 ∧ mvPolynomialPolynomial_3 d V ≠ 0 ∧
    mvPolynomialPolynomial_3 d V ^ 3 * mapDomainEqDegree t E V = injectiveIdentity d V ^ 3 * E.l.sup V.valuation

def MvPolynomialLenData : Prop := GenusExtCondition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b₀ : FieldPointAbsoluteValueStrictData L t) n d, SubfieldWittVectorCondition L t E n b₀.1 d →
  CharZeroIsHomogeneousCondition fun b : FieldPointAbsoluteValueStrictData L t => SubfieldWittVectorCondition L t E n b.1 d

def MaxCandidateOrderCondition : Prop := ArithmeticCondition_49 fun L Ω _ _ _ t => ∀ (I : Type) (N : GenElimCondition L t) (smImpl : Ω → I → I)
  (mv : (Ω ≃ₐ[N.1] Ω) → I → I) (p : FieldPointAbsoluteValueStrictData L t → Finset I → Prop) (dom : FieldPointAbsoluteValueStrictData L t → Finset I → I → Prop),
  (∀ i, ∃ N' : GenElimCondition L t, ∀ γ γ', (∀ a ∈ N'.1, γ a = γ' a) → mv γ i = mv γ' i) →
  (∀ (γ : Ω ≃ₐ[N.1] Ω) b b' d, b.MatrixAlgCondition γ b' → p b' d → p b (d.image (mv γ))) → (∀ b, ∃ d, p b d) →
  (∀ b d, p b d → CharZeroIsHomogeneousCondition fun b' => p b' d) → (∀ b d d', p b d → d ⊆ d' → (∀ i ∈ d', i ∈ d ∨ dom b d i) → p b d') →
  (∀ b d c, c ≠ 0 → p b d → p b (d.image (smImpl c))) →
  (∀ b₀ b₁ d d', p b₀ d → p b₁ d' → ∃ A : Finset Ω, ∀ b c c', c ≠ 0 → b.1 c' ≤ b.1 c →
    (∀ a ∈ A, b.1 (c' * a) ≤ b.1 c) → ∀ i ∈ d', dom b (d.image (smImpl c)) (smImpl c' i)) → ∃ d, ∀ b, p b d

def TopIdentityGenusCondition : Prop := GenusExtCondition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ =>
  (∀ b : FieldPointAbsoluteValueStrictData L t, ∃ (S : FintFieldAlgRedData L) (M : EtaleCoordinates Ω F S), ModelRangeBoundGenParData E.X b.1 M ∅) ∧ CharZeroIsHomogeneousCondition fun b : FieldPointAbsoluteValueStrictData L t =>
    ∃ (S : FintFieldAlgRedData L) (M : EtaleCoordinates Ω F S), ModelRangeBoundGenParData E.X b.1 M ∅ ∧ S.rangeBound = ∅ ∧ dimInProof E.X b.1 M ∅ ξ ≤ 0

def UniformImpl : Prop := GenusExtCondition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (φ : FieldPointAbsoluteValueStrictData L t → ℝ) (ε : ℝ), SubmoduleColIdentityCondition φ →
  (∀ b, EtaleCoordinatesGenusCondition L E.X b.1 ξ (φ b)) → 0 < ε → ∃ (y : FieldPointAbsoluteValueStrictData L t → ℝ) (n : ℕ), SubmoduleColIdentityCondition y ∧ eNNRealLeBall y ≤ eNNRealLeBall φ + ε ∧
    ∀ b, ∃ d, ValuationCondition L t E n b.1 d (y b)

def NumberFieldFinrankCondition_13 : Prop := GenusExtCondition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (y : FieldPointAbsoluteValueStrictData L t → ℝ) n, SubmoduleColIdentityCondition y →
  (∀ b, ∃ d, ValuationCondition L t E n b.1 d (y b)) → ∃ d, ∀ b, ValuationCondition L t E n b.1 d (y b)

def CharZeroTrdegCondition : Prop := ∀ (L Ω F : Type) [Field L] [Infinite L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (ι : Type)
  [Fintype ι] (s : ι → F), (∀ p, EvalGtNcardCondition L Ω s p → ∃ l : ι → L, p (∑ i, coeffEqSupport Ω (l i) * s i)) ∧ (s ≠ 0 →
    ∀ 𝒱 : Finset (ValuationSubring F), (∀ V ∈ 𝒱, Over L Ω V) →
      EvalGtNcardCondition L Ω s fun q => q ≠ 0 ∧ ∀ V ∈ 𝒱, V.valuation q = Finset.univ.sup fun i => V.valuation (s i))

def ValuationSubringIntermediateField : Prop := GenusExtCondition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ =>
  ((fun q : E.l => q.1) ≠ 0 ∧ aMemB Ω (fun q : E.l => q.1) = (3 : ℤ) • E.X.K) ∧ ∀ n d, IntegralIdentityLogCondition E n d →
    ((fun i : d => i.1.s) ≠ 0 ∧ aMemB Ω (fun i : d => i.1.s) = (n : ℤ) • E.X.K) ∧
    ((fun i : d => i.1.g.2) ≠ 0 ∧ aMemB Ω (fun i : d => i.1.g.2) = (n + 1 : ℤ) • E.X.K) ∧
    ∀ i ∈ d, i.s ∈ E.X.R n 0 ∧ i.g.2 ∈ E.X.R (n + 1) 0

def IntermediateFieldAlgebraicClosure : Prop := GenusExtCondition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (y z : FieldPointAbsoluteValueStrictData L t → ℝ) (n : ℕ) d, SubmoduleColIdentityCondition z →
  (∀ b, ValuationCondition L t E n b.1 d (y b)) → (∀ b z', MatrixTailGtCondition E b.1 d z' (y b) → z' ≤ z b) →
    EvalGtNcardCondition L Ω (fun i : d => i.1.g.2) (FormsNcardCondition L t E d (n + 1) z) ∧ EvalGtNcardCondition L Ω (fun i : d => i.1.s) (FormsNcardCondition L t E d n 0) ∧
      EvalGtNcardCondition L Ω (fun q : E.l => q.1) (FormsNcardCondition L t E d 3 0)

def FilterExpCondition_3 : Prop := GenusExtCondition fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ n d, IntegralIdentityLogCondition E n d → ∀ y : PlaceImpl Ω F,
  ∃ ψ : FieldPointAbsoluteValueStrictData L t → ℝ, SubmoduleColIdentityCondition ψ ∧ 3 * eNNRealLeBall ψ = 3 * affineHeightImpl L (fun i : d => i.1.s) t y + affineHeightImpl L (fun q : E.l => q.1) t y -
    E.k - 3 * affineHeightImpl L (fun i : d => i.1.g.2) t y ∧ ∀ b μ, PlaceValuationSubringCondition_2 t E b.1 d μ → ψ b ≤ μ y

def FinrankPolynomialCondition : Prop := AlgebraMapCondition_21 fun L Ω F K _ _ _ _ _ _ _ _ _ t ρ r E B => ∀ n d, IntegralIdentityLogCondition E n d → ∀ (ι : Type) [Fintype ι]
  (s : ι → F) (k : ℤ) (z : FieldPointAbsoluteValueStrictData L t → ℝ), s ≠ 0 → aMemB Ω s = k • E.X.K → SubmoduleColIdentityCondition z → EvalGtNcardCondition L Ω s (FormsNcardCondition L t E d k z) →
    finrank Ω⟮E.X.x⟯ F * B (polynomialInProof_5 t K E d) (idealInclusion (algebraMap F K ∘ s)) ≤ eNNRealLeBall z

def AlgebraMapFinrankCondition_2 : Prop := AlgebraMapCondition_21 fun L Ω F K _ _ _ _ _ _ _ _ _ t ρ r E B => EffectiveFormCondition L Ω B (algebraMapInProof t K E) ∧
  B (ringHomBound K t) (ringHomBound K t) = 0 ∧ finrank Ω⟮E.X.x⟯ F * B (ringHomBound K t) (algebraMapInProof t K E) = 2 * genusImpl Ω F - 2

def FinrankAlgebraMapCondition : Prop := AlgebraMapCondition_21 fun L Ω F K _ _ _ _ _ _ _ _ _ t ρ r E B => ∀ C : MvPolynomialDenCondition L F t, C.X = E.X →
  C.isNonarchimedeanFactorial ≤ finrank Ω⟮E.X.x⟯ F * B (algebraMapInProof t K E) (algebraMapInProof t K E)

def SpaceAnalyticAtCondition : Prop := AlgebraMapCondition_21 fun L Ω F K _ _ _ _ _ _ _ _ _ t ρ r E B => ∀ (A A' : Derivation ℤ K K) n d
  (ν : FieldPointAbsoluteValueStrictData L t → (Fin ρ → Ω) → ℝ≥0),
  (∀ f, A (algebraMap F K f) = algebraMap F K (E.a f) ∧ A' (algebraMap F K f) = algebraMap F K (E.X.D f)) →
  (∀ b : FieldPointAbsoluteValueStrictData L t, SubfieldWittVectorCondition L t E n b.1 d) → SubmoduleSpanCondition_2 ν (⊤ : Submodule Ω (Fin ρ → Ω)) →
  (∀ b v, ν b v ≤ 1 ↔ v ∈ tailGt b.1 d) →
    EffectiveFormImpl L Ω (polynomialInProof_5 t K E d) ∧ ∃ G, submoduleInProof_7 A A' E.κ ν (mvPolynomialSubring d) G (continuousGtFderiv K d) (algebraMapInProof t K E) (polynomialInProof_5 t K E d)

def PrimeCondition_16 : Prop := AlgebraMapCondition_21 fun L Ω F K _ _ _ _ _ _ _ _ _ t ρ r E B => ∀ n d (z : FieldPointAbsoluteValueStrictData L t → ℝ) (k : ℕ), IntegralIdentityLogCondition E n d →
  SubmoduleColIdentityCondition z → EffectiveFormImpl L Ω (polynomialInProof_5 t K E d) → EvalGtNcardCondition L Ω (fun i : d => i.1.g.2) (FormsNcardCondition L t E d (n + 1) z) →
  EvalGtNcardCondition L Ω (fun i : d => i.1.s) (FormsNcardCondition L t E d n 0) → EvalGtNcardCondition L Ω (fun q : E.l => q.1) (FormsNcardCondition L t E d 3 0) →
    LamLowDepData L t B (continuousGtFderiv K d + (k : ℚ) • ringHomBound K t) (algebraMapInProof t K E) (polynomialInProof_5 t K E d) (eNNRealLeBall z / finrank Ω⟮E.X.x⟯ F)

def IndepConditionBoundedDegreeCondition : Prop := SchemeBranchSmoothCurveIntegralData → UnderRingsCentreRedData → IndepCondition
def ArithmeticCondition_95 : Prop := SchemeBranchSmoothCurveIntegralData → ValuationSubringIdealCondition_2
def BoundedDegreeCondition_11 : Prop := SchemeBranchSmoothCurveIntegralData → SubmoduleConditionCondition_25
def BoundedDegreeCondition_12 : Prop := SchemeBranchSmoothCurveIntegralData → DistConditionImageCondition
def BoundedDegreeCondition_13 : Prop := SchemeBranchSmoothCurveIntegralData → DistConditionCountCondition
def BoundedDegreeRulesConditionCondition : Prop := SchemeBranchSmoothCurveIntegralData → MonoFamIsClosedIInterData
def SubmoduleCoreCondition : Prop := SchemeBranchSmoothCurveIntegralData → UltrafilterTendstoAtTopRepData
def BoundedDegreeCondition_4 : Prop := SchemeBranchSmoothCurveIntegralData → UnderRingsCentreRedData → ValuationSubringIntermediateField → BoundedDegreeImpl
def RulesConditionUniformCondition_3 : Prop := SchemeBranchSmoothCurveIntegralData → UnderRingsCentreRedData → ValuationSubringIntermediateField → TailGtCountCondition
def ArithmeticCondition_43 : Prop := SchemeBranchSmoothCurveIntegralData → UnderRingsCentreRedData → ValuationSubringIntermediateField → TailGtCountCondition → MvPolynomialLenData
def ArithmeticCondition_37 : Prop := SchemeBranchSmoothCurveIntegralData → MaxCandidateOrderCondition
def RulesConditionUniformCondition_2 : Prop := SchemeBranchSmoothCurveIntegralData → UnderRingsCentreRedData → TopIdentityGenusCondition
def RulesConditionUniformCondition : Prop := SchemeBranchSmoothCurveIntegralData → CharZeroInjectiveCondition → RulesCondition → SubmoduleConditionCondition_25 → DistConditionImageCondition → DistConditionCountCondition → TopIdentityGenusCondition → UniformImpl
def InterPositivityCondition : Prop := SchemeBranchSmoothCurveIntegralData → SubmoduleConditionCondition_25 → DistConditionImageCondition → DistConditionCountCondition → MonoFamIsClosedIInterData → UltrafilterTendstoAtTopRepData → BoundedDegreeImpl → TailGtCountCondition → MvPolynomialLenData → MaxCandidateOrderCondition →
  NumberFieldFinrankCondition_13
def ArithmeticCondition_239 : Prop := CharZeroTrdegCondition
def ArithmeticCondition_214 : Prop := SchemeBranchSmoothCurveIntegralData → ValuationSubringIntermediateField
def ArithmeticAbelianHeightsCondition_28 : Prop := SchemeBranchSmoothCurveIntegralData → SubmoduleConditionCondition_25 → DistConditionCountCondition → TailGtCountCondition → CharZeroTrdegCondition → ValuationSubringIntermediateField → IntermediateFieldAlgebraicClosure
def ArithmeticCondition_226 : Prop := SchemeBranchSmoothCurveIntegralData → UnderRingsCentreRedData → ValuationSubringIntermediateField → FilterExpCondition_3
def ArithmeticCondition_203 : Prop := SchemeBranchSmoothCurveIntegralData → CharZeroTrdegCondition → ValuationSubringIntermediateField → FilterExpCondition_3 → FinrankPolynomialCondition
def PrimeConditionCondition_15 : Prop := SchemeBranchSmoothCurveIntegralData → UnderRingsCentreRedData → ValuationSubringIntermediateField → AlgebraMapFinrankCondition_2
def PrimeConditionCondition_23 : Prop := SchemeBranchSmoothCurveIntegralData → UnderRingsCentreRedData → GenusFrameCondition_2 → TopIdentityGenusCondition → ValuationSubringIntermediateField → AlgebraMapFinrankCondition_2 → FinrankAlgebraMapCondition
def FamIndepCondition : Prop := SchemeBranchSmoothCurveIntegralData → UnderRingsCentreRedData → CharZeroIsHomogeneousCondition_2 → ValuationSubringIntermediateField → TailGtCountCondition → SpaceAnalyticAtCondition
def PrimeConditionCondition_20 : Prop := SchemeBranchSmoothCurveIntegralData → ValuationSubringIdealCondition_2 → ValuationSubringIntermediateField → FinrankPolynomialCondition → AlgebraMapFinrankCondition_2 → FinrankAlgebraMapCondition → PrimeCondition_16

end Arithmetic.Parshin.CanonicalClassInequality
