import P.MilnorWoodMethod.NormalCrossingCharts.SystemCondition
import P.ArithmeticHyperbolicity.BranchedCovers.Algebraic
import P.MilnorWoodMethod.NormalCrossingCharts.TopologicalSpaceTowerConstants2

noncomputable section

open Set Module Arithmetic.V.SchemeSetting

namespace Arithmetic.MilnorWood.Cone
open CoversAndRothBounds
open Hyperbolic (Space detIdentity DominatesImpl)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

variable (k K n) in
abbrev MvPolynomialLenData : Type := GenIndexLocRedData k (![0, 1] : Fin (0 + 2) → K) n

def FilterCondition_2.FilterConditionCondition_15 (P : FilterCondition_2 K) (S : Set K) (z : Fin n → K) (a : Fin n → ℕ) (l : Fin 5 → Fin P.len) : Prop :=
  (∀ i, P.w i (l i) ≠ 0 ∧ ∀ j, P.w i j / P.w i (l i) ∈ S) ∧ (P.w 4 (l 4) ∈ S ∨ (P.w 4 (l 4))⁻¹ ∈ S) ∧
    P.w 3 (l 3) / P.w 2 (l 2) / ∏ i, z i ^ a i ∈ S ∧ (∏ i, z i ^ a i) / (P.w 3 (l 3) / P.w 2 (l 2)) ∈ S

def ArithmeticConeCondition (A : MvPolynomialLenData k K n) (c : ℕ) (ω : Fin A.N → K) : Prop :=
  ∀ b, ω b ≠ 0 ∧ ∀ b', (A.σ b / A.σ b') ^ c * (ω b / ω b') ∈ A.ring b'

def integralIdentity_3 (A : MvPolynomialLenData k K n) (a : Fin A.N → Fin n → ℕ) (b : Fin A.N) : K := A.integralIdentity b / divNatInProof (a b) (A.z b)

def CharZeroFilterConditionCondition_3 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (P : FilterCondition_2 K),
  Nonempty (Model k K) → HasTrdeg k K n → (∀ i, ∃ l, P.w i l ≠ 0) → (∀ l, DominatesImpl k (P.w 2) (P.w 3 l)) →
  ∃ Y : Model k K, ∀ b, Algebra.FormallySmooth k (Y.chartImpl b) ∧ ∀ q : PrimeSpectrum (Y.chartImpl b), q.asIdeal.IsMaximal →
    ∃ (z : Fin n → K) (a : Fin n → ℕ) (l : Fin 5 → Fin P.len), MemSpanKaehlerDifferentialFormally k ![0, 1] (asIdealInProof (Y.chartImpl b) q) z 0 ∧
      P.FilterConditionCondition_15 (asIdealInProof (Y.chartImpl b) q) z a l

def CharZeroFilterConditionCondition_2 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (P : FilterCondition_2 K),
  Nonempty (Model k K) → HasTrdeg k K n → (∀ i, ∃ l, P.w i l ≠ 0) → (∀ l, DominatesImpl k (P.w 2) (P.w 3 l)) →
    ∃ (A : MvPolynomialLenData k K n) (a : Fin A.N → Fin n → ℕ) (l : Fin A.N → Fin 5 → Fin P.len),
      ∀ b, P.FilterConditionCondition_15 (A.ring b) (A.z b) (a b) (l b)

def CharZeroFilterConditionCondition : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (P : FilterCondition_2 K)
  (A : MvPolynomialLenData k K n) (a : Fin A.N → Fin n → ℕ) (l : Fin A.N → Fin 5 → Fin P.len),
  (∀ b, P.FilterConditionCondition_15 (A.ring b) (A.z b) (a b) (l b)) → ∃ c, A.ValuationSubringAlgebraMapCondition_4 c ∧
    ArithmeticConeCondition A c (integralIdentity_3 A a) ∧ ArithmeticConeCondition A c fun b => P.w 0 (l b 0) / P.w 1 (l b 1)

def DerivationValuationSubringCondition_2 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n : ℕ) (z : Fin n → K) (a : Fin n → ℕ)
  (D : Fin n → Derivation k K K) (O : ValuationSubring K), (∀ i, z i ∈ O ∧ z i ≠ 0) → ∃ u : Fin n → K,
    (1 ≤ O.valuation (∏ i, z i ^ a i) → ∀ i, O.valuation (u i) = 1) ∧
      O.valuation (eNNReal_2 D u) = O.valuation (arithmeticEqMvPolynomial D z / divNatInProof a z)

def ArithmeticConeCondition_4 : Prop := TopologicalSpaceSpaceCondition_8 fun {n _ _ _} _ U _ _ T c => ∀ Λ, U.ContinuousOnClosedBallCondition Λ → (∀ γ, (T γ).CharZeroSchemeCondition Λ) →
  U.ValuationSubringMvPolynomial Λ (c * (n + 2))

def TopologicalSpaceElimCondition_4 : Prop := ∀ (n N : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) (T : Fin N → ValuationAlgebraMapNatTraceDualData X n)
  (θ κ : X → ℝ) (a : Fin N → Fin n → ℕ), U.IsConnectedCondition → ElimCondition_2 U T → ContinuousOn θ U.Ω → ContinuousOn κ U.Ω →
  (∀ γ, ((T γ).IsomorphicImpl_2 θ fun ζ => (∏ i, ζ i ^ a γ i)⁻¹) ∧ (T γ).IsomorphicImpl_2 κ fun ζ => (T γ).J ((T γ).ι ζ) / divNatInProof (a γ) ζ) →
    ∀ ε > (0 : ℝ), U.eNNRealLeMetric (fun x => ENNReal.ofReal (Real.exp (κ x - ε * θ x))) < ⊤

def TopologicalSpaceSpaceCondition_6 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) (φ φ' : X → ℝ),
  (∀ (T : ValuationAlgebraMapNatTraceDualData X n) (l l' : Space n → ℂ) (e : ℤ), T.IsomorphicImpl_2 φ l → T.IsomorphicImpl_2 φ' l' →
    T.IsomorphicImpl_2 (φ + (e : ℝ) • φ') fun ζ => l ζ * l' ζ ^ e) ∧
  (∀ (T : ValuationAlgebraMapNatTraceDualData X n) (e : ℤ), T.CharZeroSchemeCondition 0 ∧ (T.CharZeroSchemeCondition φ → T.CharZeroSchemeCondition φ' → T.CharZeroSchemeCondition (φ + (e : ℝ) • φ'))) ∧
  (∀ (N : ℕ) (T : Fin N → ValuationAlgebraMapNatTraceDualData X n), U.IsConnectedCondition → ElimCondition_2 U T → ContinuousOn φ U.Ω → ContinuousOn φ' U.Ω →
    (∀ γ, ∃ l, (T γ).IsomorphicImpl_2 φ l ∧ (T γ).IsomorphicImpl_2 φ' l) → U.Le φ φ') ∧
  (U.Le φ φ' → U.isBoundedAtImInftyGtModularForm φ ⊆ U.isBoundedAtImInftyGtModularForm φ' ∧ (U.EffectiveFormImpl φ → U.EffectiveFormImpl φ') ∧
    (U.Le φ' φ → ∀ A : TowerConstantsImpl X, A.PlaceIsOfFinOrderCondition U φ → A.PlaceIsOfFinOrderCondition U φ'))

def TopologicalSpaceEffectiveForm_2 : Prop := ∀ (n e a b : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) (φ φ' B : X → ℝ), U.IsConnectedCondition →
  (∀ ε > (0 : ℝ), U.EffectiveFormImpl (φ + ε • U.α)) → (∀ ε > (0 : ℝ), U.EffectiveFormImpl (φ' + ε • U.α)) → U.Le 0 B →
    U.EffectiveFormImpl ((e : ℝ) • B - U.α) → U.EffectiveFormImpl ((a : ℝ) • φ + (b : ℝ) • φ' + B)

def TopologicalSpaceIndepCondition : Prop := ∀ (n r : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) (y : Fin r → X → ℂ)
  (b : Fin n → Fin r) (Λ : X → ℝ), U.IsConnectedCondition → (∀ i, U.MvPolynomialEvalCondition_3 (y i)) → U.Indep (y ∘ b) 1 → ContinuousOn Λ U.Ω →
    U.EffectiveFormImpl Λ → ∃ g ∈ U.countableLeIntermediateField (Λ + (n + 1 : ℝ) • fun x => Real.log (1 + sNeMass y x)), g ≠ 0

def TopologicalSpaceTowerConstants_13 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) (A : TowerConstantsImpl X) (κ Λ : X → ℝ),
  U.MvPolynomialEvalCondition → A.GenusConditionDerivationCondition U κ Λ → U.countableLeIntermediateField Λ ⊆ U.isBoundedAtImInftyGtModularForm (κ + Λ)

variable [Algebra k ℂ]

def fieldEquivMatrixCondition (A : MvPolynomialLenData k K n) {R : Subalgebra k K} (U : SpaceMvPolynomialIsCoveringMapOnData (MvPolynomialAevalCondition R) n) (c : ℕ) (ω : Fin A.N → K) (φ : MvPolynomialAevalCondition R) : ℝ :=
  Real.log (detIdentity (φ.inlIdentity fun b => A.σ b ^ c * ω b)) - c * U.α φ

def FilterCondition_2.factorialBound (P : FilterCondition_2 K) {R : Subalgebra k K} (φ : MvPolynomialAevalCondition R) : ℝ := Real.log (1 + detIdentity (φ.inlIdentity (P.w 4)))

def SubalgebraCondition_17 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n c : ℕ) (A : MvPolynomialLenData k K n)
  (R : Subalgebra k K) (U : SpaceMvPolynomialIsCoveringMapOnData (MvPolynomialAevalCondition R) n), A.ValuationSubringAlgebraMapCondition_4 c → A.SignIdentityWittVectorCondition R → DerivationDimKerIsClopenFormallyData U A.submonoidEndRes A.D →
  (∀ ω, ArithmeticConeCondition A c ω → (∀ b, ω b ∈ R ∧ (ω b)⁻¹ ∈ R) → U.LinearIndependentCondition (fieldEquivMatrixCondition A U c ω + (c : ℝ) • U.α) ∧
    ∀ b T, A.DifferentiableOnBallCondition b T → T.MonoMonotoneFiniteSetoidData U → T.IsomorphicImpl_2 (fieldEquivMatrixCondition A U c ω) (MvPolynomialAevalCondition.val (ω b) ∘ T.ι)) ∧
  ∀ b T, A.DifferentiableOnBallCondition b T → T.MonoMonotoneFiniteSetoidData U → (∀ s ∈ R, DifferentiableOn ℂ (MvPolynomialAevalCondition.val s ∘ T.ι) T.mvPolynomialEqAdjoin) ∧
    ∀ (r : ℕ) (w : Fin r → K) (s : K), s ≠ 0 → s ∈ R → s⁻¹ ∈ R → (∀ j, w j / s ∈ A.ring b) → (∃ j, s / w j ∈ A.ring b ∧
      w j ≠ 0) → T.IsomorphicImpl_2 (fun φ => Real.log (detIdentity (φ.inlIdentity w))) (MvPolynomialAevalCondition.val s ∘ T.ι)

def FilterConditionLenCondition (Q : ∀ {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n : ℕ} {R : Subalgebra k K}
    (A : MvPolynomialLenData k K n), FilterCondition_2 K → (Fin A.N → Fin n → ℕ) → SpaceMvPolynomialIsCoveringMapOnData (MvPolynomialAevalCondition R) n → ℕ → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n c : ℕ) (P : FilterCondition_2 K) (A : MvPolynomialLenData k K n)
    (a : Fin A.N → Fin n → ℕ) (l : Fin A.N → Fin 5 → Fin P.len) (R : Subalgebra k K) (U : SpaceMvPolynomialIsCoveringMapOnData (MvPolynomialAevalCondition R) n), (∀ b, P.FilterConditionCondition_15 (A.ring b) (A.z b) (a b) (l b)) →
    A.ValuationSubringAlgebraMapCondition_4 c → ArithmeticConeCondition A c (integralIdentity_3 A a) → (ArithmeticConeCondition A c fun b => P.w 0 (l b 0) / P.w 1 (l b 1)) → A.SignIdentityWittVectorCondition R →
    (∀ i j, P.w i j ∈ R ∧ (P.w i j)⁻¹ ∈ R) → DerivationDimKerIsClopenFormallyData U A.submonoidEndRes A.D → 0 < P.m → Q A P a U c

def FactorialBoundInfinitePlaceCondition : Prop := FilterConditionLenCondition fun A P a U c => (∀ i, U.LinearIndependentCondition (P.vEqAlgebraicIndependent i)) ∧ U.LinearIndependentCondition P.factorialBound ∧
  ∃ (N : ℕ) (b : Fin N → Fin A.N) (T : Fin N → ValuationAlgebraMapNatTraceDualData _ _) (infinitePlaceInProof ψ : _ → ℝ) (σ : _) (a₀ : _),
    U.ContinuousInjectiveCondition (MvPolynomialAevalCondition.inlIdentity ![0, 1]) ∧ UnivRelativeInequalityAtCondition U (MvPolynomialAevalCondition.inlIdentity ![0, 1]) infinitePlaceInProof T σ a₀ c ∧ U.Le ψ P.ψ ∧ U.Le P.ψ ψ ∧ U.Le 0 P.θ ∧
    U.LinearIndependentCondition ((P.m : ℝ) • ψ + (c : ℝ) • U.α) ∧ U.LinearIndependentCondition (fieldEquivMatrixCondition A U c (integralIdentity_3 A a) + (c : ℝ) • U.α) ∧ ∀ γ,
      ((T γ).IsomorphicImpl_2 P.θ fun ζ => (∏ i, ζ i ^ a (b γ) i)⁻¹) ∧
      ((T γ).IsomorphicImpl_2 (fieldEquivMatrixCondition A U c (integralIdentity_3 A a)) fun ζ => (T γ).J ((T γ).ι ζ) / divNatInProof (a (b γ)) ζ) ∧
      (T γ).CharZeroSchemeCondition U.α ∧ (T γ).CharZeroSchemeCondition ((P.m : ℝ) • ψ) ∧ (T γ).CharZeroSchemeCondition (fieldEquivMatrixCondition A U c (integralIdentity_3 A a)) ∧
      (T γ).CharZeroSchemeCondition P.factorialBound ∧ ∀ i, (T γ).CharZeroSchemeCondition (P.vEqAlgebraicIndependent i)

def target (A : MvPolynomialLenData k K n) (P : FilterCondition_2 K) (a : Fin A.N → Fin n → ℕ) {R : Subalgebra k K} (U : SpaceMvPolynomialIsCoveringMapOnData (MvPolynomialAevalCondition R) n)
    (c M j e r : ℕ) : MvPolynomialAevalCondition R → ℝ :=
  (M : ℝ) • fieldEquivMatrixCondition A U c (integralIdentity_3 A a) - (j : ℝ) • (P.vEqAlgebraicIndependent 0 - P.vEqAlgebraicIndependent 1) - (e : ℝ) • P.vEqAlgebraicIndependent 4 + (r : ℝ) • P.factorialBound

def TowerFactorialCondition : Prop := FilterConditionLenCondition fun {_ _} _ _ _ _ {n _} A P a U c => ∀ B : TowerConstantsImpl _, 0 < n → B.PlaceIsOfFinOrderCondition U P.ψ →
  B.LogConditionCondition_2 U P.θ → U.CoeffFrameCondition P.θ → (∀ ε > (0 : ℝ), U.EffectiveFormImpl (fieldEquivMatrixCondition A U c (integralIdentity_3 A a) - P.ψ + ε • U.α)) ∧ ∀ M j e r,
    ContinuousOn (target A P a U c M j e r) U.Ω ∧
      U.countableLeIntermediateField (target A P a U c M j e r) ⊆ U.isBoundedAtImInftyGtModularForm (target A P a U c (M + 1) j e r)

def TargetValuationSubringCondition : Prop := FilterConditionLenCondition fun {_ K} _ _ _ _ {_ _} A P a U c => ∀ M j e r,
  (∃ h ∈ U.isBoundedAtImInftyGtModularForm (target A P a U c M j e r), h ≠ 0) → ∃ f ≠ (0 : K), ∀ (O : ValuationSubring K) b,
    (∀ x ∈ A.ring b, x ∈ O) → ∀ B, 1 ≤ B → (∀ p, O.valuation (P.w 4 p) ≤ B) → ∀ l p, ∃ l',
      O.valuation (P.w 0 l ^ j * P.w 4 p ^ e * f) ≤ O.valuation (P.w 1 l') ^ j * B ^ r * O.valuation (integralIdentity_3 A a b) ^ M

structure DomIntegralIdentityFinFaceData : Prop where
  bGt : ModelCondition
  point : TopologicalSpaceCharpolyIdentity
  logInProof_20 : Hyperbolic.Log.CharZeroModelCondition
  spanBound_3 : Hyperbolic.CharZeroHasTrdegCondition
  aevalEqPolynomial : EtaleCoordinatesDerivationCondition
  away : SubalgebraFormallySmoothCondition
  cardBound : SubalgebraPrimeSpectrumCondition_2
  cocyclesInProof_3 : ModelSubalgebraCondition
  two : CharZeroSubalgebraCondition_3
  glue : MaxCandidateOrderCondition
  factorialBound : ContainsSpecialLinearImpl
  cardBoundBGt : DerivationModelCondition
  projection : PolynomialMvPolynomialNumRelData
  baseIdealMembership : ElimConditionCondition
  cocyclesInProof_2 : InlIdentityElimConditionCondition
  common : TopologicalSpaceCoeffCondition
  fderivIdentity_2 : TopologicalSpaceContinuousOn_2
  cover : TopologicalSpaceElimCondition_3
  integral : SpaceBallCondition_2
  limit : TopologicalSpaceContinuousOn_6
  level : IntermediateFieldFiniteDimensional_4
  bound : TopologicalSpaceTowerConstants_7
  cocyclesInProof : TopologicalSpaceTowerConstants_6
  valuationIdentity_19 : CoeffCondition.TopologicalSpaceTowerConstants_4
  rangeMemNonunits : CoeffCondition.TopologicalSpaceTowerConstants_5
  positive : TopologicalSpaceTowerConstants_3

def ArithmeticConeCondition_3 : Prop := DomIntegralIdentityFinFaceData → CharZeroFilterConditionCondition_3
def ArithmeticConeCondition_2 : Prop := DomIntegralIdentityFinFaceData → CharZeroFilterConditionCondition_3 → CharZeroFilterConditionCondition_2
def SubalgebraConditionCondition_12 : Prop := DomIntegralIdentityFinFaceData → CharZeroFilterConditionCondition
def SubalgebraConditionCondition_16 : Prop := DomIntegralIdentityFinFaceData → TopologicalSpaceSpaceCondition_6
def SubalgebraConditionCondition_11 : Prop := DomIntegralIdentityFinFaceData → TopologicalSpaceSpaceCondition_6 → ArithmeticConeCondition_4
def SubalgebraConditionCondition_20 : Prop := DomIntegralIdentityFinFaceData → TopologicalSpaceElimCondition_4
def SubalgebraConditionCondition_17 : Prop := DomIntegralIdentityFinFaceData → TopologicalSpaceEffectiveForm_2
def SubalgebraConditionCondition_13 : Prop := DomIntegralIdentityFinFaceData → TopologicalSpaceIndepCondition
def SubalgebraConditionCondition_9 : Prop := DomIntegralIdentityFinFaceData → TopologicalSpaceTowerConstants_13
def SubalgebraConditionCondition_8 : Prop := DomIntegralIdentityFinFaceData → SubalgebraCondition_17
def SubalgebraConditionCondition_2 : Prop := DomIntegralIdentityFinFaceData → TopologicalSpaceSpaceCondition_6 → SubalgebraCondition_17 → FactorialBoundInfinitePlaceCondition
def SystemConditionCondition_2 : Prop := DomIntegralIdentityFinFaceData → TopologicalSpaceSpaceCondition_6 → ArithmeticConeCondition_4 → TopologicalSpaceElimCondition_4 → TopologicalSpaceTowerConstants_13 → FactorialBoundInfinitePlaceCondition → TowerFactorialCondition
def SystemConditionCondition_3 : Prop := DomIntegralIdentityFinFaceData → FactorialBoundInfinitePlaceCondition → TargetValuationSubringCondition
def SystemConditionCondition_4 : Prop := DomIntegralIdentityFinFaceData → CharZeroFilterConditionCondition_2 → CharZeroFilterConditionCondition → DerivationValuationSubringCondition_2 → TopologicalSpaceEffectiveForm_2 → TopologicalSpaceIndepCondition → TowerFactorialCondition →
  TargetValuationSubringCondition → FilterConditionBasisCondition
def SystemConditionCondition : Prop := FilterConditionBasisCondition → SystemCondition_2

theorem principalWeights (loc : ArithmeticConeCondition_3) (atlas : ArithmeticConeCondition_2) (cocycles : SubalgebraConditionCondition_12) (frame : DerivationValuationSubringCondition_2)
    (principal : SubalgebraConditionCondition_16) (exact : SubalgebraConditionCondition_11) (finite : SubalgebraConditionCondition_20) (sum : SubalgebraConditionCondition_17)
    (adjoint : SubalgebraConditionCondition_13) (base : SubalgebraConditionCondition_9) (weights : SubalgebraConditionCondition_8) (baseIdealMembership : SubalgebraConditionCondition_2)
    (normLeEval : SystemConditionCondition_2) (form : SystemConditionCondition_3) (formsImpl : SystemConditionCondition_4) (h : DomIntegralIdentityFinFaceData) : FilterConditionBasisCondition :=
  have hd := baseIdealMembership h (principal h) (weights h)
  formsImpl h (atlas h (loc h)) (cocycles h) frame (sum h) (adjoint h)
    (normLeEval h (principal h) (exact h (principal h)) (finite h) (base h) hd) (form h hd)

end Arithmetic.MilnorWood.Cone
