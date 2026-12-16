import P.PointedCurveHeights.RootDifferenceHeights.PrimeSum
import P.MilnorWoodMethod.NormalCrossingCharts.Isomorphic
import P.ArithmeticHyperbolicity.LogGeneralType.IsLogGeneralType

noncomputable section

open Metric Set Topology Module Arithmetic.V.SchemeSetting

namespace Arithmetic.MilnorWood.CoversAndRothBounds
open Hyperbolic (Space detIdentity tendstoGtAtTop_3 DominatesImpl UniformlyEncardCondition AlgebraMapPolynomialCondition subalgebraMetric derivationInProof_2 polynomialMvPolynomial_8)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n d : ℕ}

variable (k) in
structure MemSpanKaehlerDifferentialFormally (y : Fin d → K) (S : Set K) (z : Fin n → K) (a : Fin n → ℕ) : Prop where
  mem : ∀ i, z i ∈ S ∧ z i ≠ 0
  span : ∀ w ∈ S, ∃ c : Fin n → K, (∀ i, c i ∈ S) ∧
    KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (z i)
  coprime : ∀ i, ∀ w ∈ S, w * (∏ j ∈ Finset.univ.erase i, z j) / z i ∈ S → w / z i ∈ S
  monomial : ∃ l, y l ≠ 0 ∧ (∀ j, y j / y l ∈ S) ∧ completionIdentity (fun j => y j / y l) / ∏ i, z i ^ a i ∈ S ∧
    (∏ i, z i ^ a i) / completionIdentity (fun j => y j / y l) ∈ S

def CommGroupTopologicalSpaceOpenData (y : Fin d → K) (A : Subalgebra k K) (z : Fin n → K) (a : Fin n → ℕ) : Prop :=
  Algebra.FormallySmooth k A ∧ MemSpanKaehlerDifferentialFormally k y A z a

def localizationAwayMap (A : Subalgebra k K) (s : K) : Subalgebra k K := Algebra.adjoin k (insert s⁻¹ A)

variable (k) in
def insertDistinct_2 {M : ℕ} (w : Fin M → K) (s : K) : Subalgebra k K := Algebra.adjoin k (range fun i => w i / s)

def arithmeticEqMvPolynomial (D : Fin n → Derivation k K K) (z : Fin n → K) : K := (Matrix.of fun i j => D j (z i)).det

variable (k) in
structure GenIndexLocRedData (y : Fin d → K) (n : ℕ) where
  M : ℕ
  N : ℕ
  w : Fin M → K
  o : Fin (n + 1) → Fin M
  s : Fin N → Fin M
  z : Fin N → Fin n → K
  a : Fin N → Fin n → ℕ
  D : Basis (Fin n) K (Derivation k K K)
  one : w (o 0) = 1
  basis : IsTranscendenceBasis k fun i : Fin n => w (o i.succ)
  dual : ∀ i j, D j (w (o i.succ)) = if i = j then 1 else 0
  ne : ∀ b, w (s b) ≠ 0
  top : IntermediateField.adjoin k (range w) = ⊤
  dom : ∀ i, DominatesImpl k (w ∘ o) (w i) ∧ DominatesImpl k (w ∘ s) (w i)
  chartImpl : ∀ b, CommGroupTopologicalSpaceOpenData y (insertDistinct_2 k w (w (s b))) (z b) (a b)

namespace GenIndexLocRedData
variable {y : Fin d → K} (A : GenIndexLocRedData k y n)

def submonoidEndRes (i : Fin n) : K := A.w (A.o i.succ)
def σ (b : Fin A.N) : K := A.w (A.s b)
def ring (b : Fin A.N) : Subalgebra k K := insertDistinct_2 k A.w (A.σ b)
def integralIdentity (b : Fin A.N) : K := arithmeticEqMvPolynomial A.D (A.z b)
def integralIdentity_3 (b : Fin A.N) : K := A.integralIdentity b / divNatInProof (A.a b) (A.z b)

def ValuationSubringAlgebraMapCondition_4 (c : ℕ) : Prop := (∀ O : ValuationSubring K, (∀ x : k, algebraMap k K x ∈ O) → ∃ b, ∀ x ∈ A.ring b, x ∈ O) ∧
  ∀ b, A.integralIdentity b ≠ 0 ∧ IsTranscendenceBasis k (A.z b) ∧ IsFractionRing (A.ring b) K ∧ ∀ b',
    (∀ i, (A.σ b / A.σ b') ^ c * A.z b i ∈ A.ring b') ∧ (A.σ b / A.σ b') ^ c * (A.integralIdentity b' / A.integralIdentity b) ∈ A.ring b' ∧
      (A.σ b / A.σ b') ^ c * (A.integralIdentity_3 b / A.integralIdentity_3 b') ∈ A.ring b'

def SignIdentityWittVectorCondition (R : Subalgebra k K) : Prop := (∀ i, A.w i ∈ R) ∧ (∀ i, y i ∈ R ∧ ∀ j, (y i - y j)⁻¹ ∈ R) ∧
  ∀ b, (A.σ b)⁻¹ ∈ R ∧ A.integralIdentity b ∈ R ∧ (A.integralIdentity b)⁻¹ ∈ R ∧ ∀ i, (A.z b i)⁻¹ ∈ R

end GenIndexLocRedData

def EtaleCoordinatesDerivationCondition : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ),
  (∀ ξ : Fin n → K, IsTranscendenceBasis k ξ →
    ∃ D : Basis (Fin n) K (Derivation k K K), ∀ i j, D j (ξ i) = if i = j then 1 else 0) ∧
  ∀ D : Basis (Fin n) K (Derivation k K K),
    (∀ (d : ℕ) (y : Fin d → K), Algebra.IsAlgebraic (IntermediateField.adjoin k (range y)) K →
      ∃ b : Fin n → Fin d, IsTranscendenceBasis k (y ∘ b)) ∧
    (HasTrdeg k K n → ∀ z : Fin n → K, IsTranscendenceBasis k z ↔ arithmeticEqMvPolynomial D z ≠ 0) ∧
    ∀ D' : Basis (Fin n) K (Derivation k K K), ∃ c ≠ (0 : K), ∀ u, eNNReal_2 D' u = c * eNNReal_2 D u

def CharZeroModelCondition_27 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n d : ℕ) (y : Fin (d + 2) → K),
  Nonempty (Model k K) → HasTrdeg k K n → Function.Injective y → y 0 = 0 → y 1 = 1 → ∃ Y : Model k K, ∀ b,
    Algebra.FormallySmooth k (Y.chartImpl b) ∧ ∀ q : PrimeSpectrum (Y.chartImpl b), q.asIdeal.IsMaximal →
      ∃ (z : Fin n → K) (a : Fin n → ℕ), MemSpanKaehlerDifferentialFormally k y (asIdealInProof (Y.chartImpl b) q) z a

def SubalgebraFormallySmoothCondition : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (A : Subalgebra k K), ∀ s ∈ A, s ≠ 0 →
  (∀ x, x ∈ localizationAwayMap A s ↔ ∃ e : ℕ, s ^ e * x ∈ A) ∧ (Algebra.FormallySmooth k A → Algebra.FormallySmooth k (localizationAwayMap A s)) ∧
    ∀ (n d : ℕ) (y : Fin d → K) (z : Fin n → K) (a : Fin n → ℕ), MemSpanKaehlerDifferentialFormally k y A z a → MemSpanKaehlerDifferentialFormally k y (localizationAwayMap A s) z a

def SubalgebraPrimeSpectrumCondition_2 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n d : ℕ) (y : Fin d → K) (A : Subalgebra k K)
  (q : PrimeSpectrum A) (z : Fin n → K) (a : Fin n → ℕ), A.FG → MemSpanKaehlerDifferentialFormally k y (asIdealInProof A q) z a →
    ∃ s : A, s ∉ q.asIdeal ∧ MemSpanKaehlerDifferentialFormally k y (localizationAwayMap A s) z a

def ModelSubalgebraCondition : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (Y : Model k K) (P : Subalgebra k K → Prop),
  (∀ b (q : PrimeSpectrum (Y.chartImpl b)), q.asIdeal.IsMaximal → ∃ s : Y.chartImpl b, s ∉ q.asIdeal ∧ P (localizationAwayMap (Y.chartImpl b) s)) →
  ∃ (M N : ℕ) (w : Fin (M + 1) → K) (s : Fin N → Fin (M + 1)), w 0 = 1 ∧ IntermediateField.adjoin k (range w) = ⊤ ∧
    (∀ i, DominatesImpl k (w ∘ s) (w i)) ∧ ∀ b, w (s b) ≠ 0 ∧ P (insertDistinct_2 k w (w (s b)))

def NumberFieldEqnConditionCondition : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n d : ℕ) (y : Fin (d + 2) → K),
  Nonempty (Model k K) → HasTrdeg k K n → Function.Injective y → y 0 = 0 → y 1 = 1 → Nonempty (GenIndexLocRedData k y n)

def CharZeroSubalgebraCondition_3 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n d : ℕ) (y : Fin d → K)
  (A : Subalgebra k K) [IsFractionRing A K] (D : Basis (Fin n) K (Derivation k K K)) (z z' : Fin n → K)
  (a a' : Fin n → ℕ), Function.Injective y → MemSpanKaehlerDifferentialFormally k y A z a → MemSpanKaehlerDifferentialFormally k y A z' a' →
    arithmeticEqMvPolynomial D z ≠ 0 ∧ arithmeticEqMvPolynomial D z' / arithmeticEqMvPolynomial D z ∈ A ∧ arithmeticEqMvPolynomial D z' / divNatInProof a' z' / (arithmeticEqMvPolynomial D z / divNatInProof a z) ∈ A

def MaxCandidateOrderCondition : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n d : ℕ) (y : Fin d → K)
  (A : GenIndexLocRedData k y n), Function.Injective y → ∃ c, A.ValuationSubringAlgebraMapCondition_4 c

def DependentEqnMvPolynomialDependent : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n M : ℕ) (A : Subalgebra k K)
  [IsFractionRing A K] (z : Fin n → K) (x : Fin M → K), Algebra.adjoin k (range (Sum.elim z x)) = A →
  Algebra.FormallySmooth k A → IsTranscendenceBasis k z → (∀ j, ∃ c : Fin n → K, (∀ i, c i ∈ A) ∧
    KaehlerDifferential.D k K (x j) = ∑ i, c i • KaehlerDifferential.D k K (z i)) →
  ∃ (f : Fin M → MvPolynomial (Fin n ⊕ Fin M) k) (g : MvPolynomial (Fin n ⊕ Fin M) k),
    (∀ i, MvPolynomial.aeval (Sum.elim z x) (f i) = 0 ∧ ∀ j,
      MvPolynomial.aeval (Sum.elim z x) (MvPolynomial.pderiv (Sum.inr j) (f i)) = if i = j then 1 else 0) ∧
    MvPolynomial.aeval (Sum.elim z x) g = 1 ∧
      ∀ h, MvPolynomial.aeval (Sum.elim z x) h = 0 → g * h ∈ Ideal.span (range f)

def ContainsSpecialLinearImpl : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (d r : ℕ) (y : Fin (d + 2) → K) (x : Fin r → K),
  y 1 = 1 → Algebra.IsAlgebraic (IntermediateField.adjoin k (range y)) K →
    ∃ (s : K) (e : ℕ), s ≠ 0 ∧ ∀ i, DominatesImpl k (fun a => y a ^ e) (s * x i)

def MatrixCondition_2 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n d : ℕ) (y : Fin (d + 2) → K) (S : Set K)
  (z : Fin n → K) (a : Fin n → ℕ) (D : Fin n → Derivation k K K) (O : ValuationSubring K), y 0 = 0 → MemSpanKaehlerDifferentialFormally k y S z a →
  (∀ x ∈ S, x ∈ O) → ∃ u : Fin n → K, ((∀ i j, i ≠ j → O.valuation (y i - y j) = 1) → ∀ i, O.valuation (u i) = 1) ∧
    O.valuation (eNNReal_2 D u) = O.valuation (arithmeticEqMvPolynomial D z / divNatInProof a z)

variable [Algebra k ℂ]

def MvPolynomialAevalCondition (R : Subalgebra k K) : Type := R →ₐ[k] ℂ

open Classical in
def MvPolynomialAevalCondition.val {R : Subalgebra k K} (s : K) (φ : MvPolynomialAevalCondition R) : ℂ := if h : s ∈ R then (show R →ₐ[k] ℂ from φ) ⟨s, h⟩ else 0

instance (R : Subalgebra k K) : TopologicalSpace (MvPolynomialAevalCondition R) := .induced (fun φ s => φ.val s) Pi.topologicalSpace

def MvPolynomialAevalCondition.inlIdentity {R : Subalgebra k K} {ι : Type} (s : ι → K) (φ : MvPolynomialAevalCondition R) (i : ι) : ℂ := φ.val (s i)

def subalgebraInProof_43 (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) : Subalgebra k K :=
  Algebra.adjoin k (insert t (insert (MvPolynomial.aeval ξ Δ)⁻¹ (range ξ)))

def subalgebraInProof_148 (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Ω : Set (MvPolynomialAevalCondition (subalgebraInProof_43 ξ t Δ))) :
    SpaceMvPolynomialIsCoveringMapOnData (MvPolynomialAevalCondition (subalgebraInProof_43 ξ t Δ)) n := ⟨Ω, MvPolynomialAevalCondition.inlIdentity ξ, MvPolynomial.map (algebraMap k ℂ) Δ⟩

section
variable {R : Subalgebra k K} (U : SpaceMvPolynomialIsCoveringMapOnData (MvPolynomialAevalCondition R) n)

def FderivCondition_3 (D : Fin n → Derivation k K K) : Prop := ∀ s ∈ R, ∀ j, D j s ∈ R ∧ ∀ O τ, U.IsOpenDifferentiableOnCondition O τ → ∀ ζ ∈ O,
  fderiv ℂ (MvPolynomialAevalCondition.val s ∘ τ) ζ (tendstoGtAtTop_3 j) = (τ ζ).val (D j s)

variable (R) in
def PosMatrixSubData : Prop := ∀ (ι : Type) [Fintype ι] (g : ι → K) (f : K), (∀ i, g i ∈ R) → f ∈ R → DominatesImpl k g f →
  ∃ B : ℝ, ∀ φ : MvPolynomialAevalCondition R, ‖φ.val f‖ ^ 2 ≤ B * detIdentity (φ.inlIdentity g)

def SubmoduleSystemBasisSubmoduleRetData : Prop := ∀ h, U.MvPolynomialEvalCondition_3 h → (∃ φ ∈ U.Ω, h φ ≠ 0) → ∃ f ≠ (0 : K), ∀ (ι : Type) [Fintype ι] [Nonempty ι]
  (g : ι → K) (s : K) (B : ℝ), (∀ i, g i ∈ R) → s ∈ R → (∀ φ ∈ U.Ω, ‖h φ * φ.val s‖ ^ 2 ≤ B * detIdentity (φ.inlIdentity g)) →
    DominatesImpl k g (f * s)

structure DerivationDimKerIsClopenFormallyData (ξ : Fin n → K) (D : Fin n → Derivation k K K) : Prop where
  fg : R.FG
  dimKer : U.IsConnectedCondition
  valueNeZero_103 : IsClopen U.Ω
  proj : U.p = MvPolynomialAevalCondition.inlIdentity ξ
  detIdentityZeroLeOne : ∀ s ∈ R, U.MvPolynomialEvalCondition_3 (MvPolynomialAevalCondition.val s)
  fderivCondition : FderivCondition_3 U D
  normLeEval : PosMatrixSubData R
  descendsImpl : SubmoduleSystemBasisSubmoduleRetData U

def GenIndexLocRedData.expBound {y : Fin d → K} (A : GenIndexLocRedData k y n) (c : ℕ) (φ : MvPolynomialAevalCondition R) : ℝ :=
  Real.log (detIdentity (φ.inlIdentity fun b => A.σ b ^ c * A.integralIdentity_3 b)) - c * U.α φ

def GenIndexLocRedData.DifferentiableOnBallCondition {y : Fin d → K} (A : GenIndexLocRedData k y n) (b : Fin A.N) (T : ValuationAlgebraMapNatTraceDualData (MvPolynomialAevalCondition R) n) : Prop :=
  (∀ φ ∈ T.V.Ω, T.V.p φ = φ.inlIdentity (A.z b) ∧ T.J φ = φ.val (A.integralIdentity b)) ∧ ∃ Φ : Space n → MvPolynomialAevalCondition (A.ring b),
    ContinuousOn Φ (closedBall T.c (2 * T.r)) ∧ (∀ ζ ∈ closedBall T.c (2 * T.r), (Φ ζ).inlIdentity (A.z b) = ζ) ∧
      ∀ ζ ∈ T.mvPolynomialEqAdjoin, ∀ s ∈ A.ring b, (T.ι ζ).val s = (Φ ζ).val s

end

def SubmonoidCondition_4 (P : ∀ {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n : ℕ},
    (Fin n → K) → K → MvPolynomial (Fin n) k → UniformlyEncardCondition n → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (ξ : Fin n → K) (t : K)
    (Δ : MvPolynomial (Fin n) k) (Z : UniformlyEncardCondition n), AlgebraMapPolynomialCondition ξ t Δ Z → P ξ t Δ Z

def SpacePtsCondition_3 : Prop := SubmonoidCondition_4 fun {k _} _ _ _ _ {n} ξ t Δ Z =>
  IsEmbedding (fun φ : MvPolynomialAevalCondition (subalgebraInProof_43 ξ t Δ) => (φ.inlIdentity ξ, φ.val t)) ∧
  range (fun φ : MvPolynomialAevalCondition (subalgebraInProof_43 ξ t Δ) => (φ.inlIdentity ξ, φ.val t)) = Z.pts ∧ MvPolynomial.aeval ξ Δ ≠ 0 ∧
  (∀ S : Polynomial (MvPolynomial (Fin n) k), subalgebraMetric ξ t S ∈ subalgebraInProof_43 ξ t Δ ∧
    ∀ φ : MvPolynomialAevalCondition (subalgebraInProof_43 ξ t Δ), φ.val (subalgebraMetric ξ t S) = derivationInProof_2 (polynomialMvPolynomial_8 S) (φ.inlIdentity ξ, φ.val t)) ∧
  ∀ s ∈ subalgebraInProof_43 ξ t Δ, ∀ᶠ e : ℕ in Filter.atTop,
    ∃ S : Polynomial (MvPolynomial (Fin n) k), subalgebraMetric ξ t S = MvPolynomial.aeval ξ Δ ^ e * s

def SubalgebraUnivCondition : Prop := SubmonoidCondition_4 fun ξ t Δ _ => (subalgebraInProof_148 ξ t Δ univ).MvPolynomialEvalCondition ∧
  Nonempty (MvPolynomialAevalCondition (subalgebraInProof_43 ξ t Δ)) ∧ ∀ s ∈ subalgebraInProof_43 ξ t Δ, (subalgebraInProof_148 ξ t Δ univ).MvPolynomialEvalCondition_3 (MvPolynomialAevalCondition.val s)

def DerivationFderivConditionCondition : Prop := SubmonoidCondition_4 fun {k K} _ _ _ _ {n} ξ t Δ _ => ∀ D : Fin n → Derivation k K K,
  (∀ i j, D j (ξ i) = if i = j then 1 else 0) → FderivCondition_3 (subalgebraInProof_148 ξ t Δ univ) D

def SubalgebraCondition_14 : Prop := SubmonoidCondition_4 fun ξ t Δ _ => PosMatrixSubData (subalgebraInProof_43 ξ t Δ)

def TopFormModelValuationSubring : Prop := SubmonoidCondition_4 fun ξ t Δ _ => ∀ Ω, IsClopen Ω → SubmoduleSystemBasisSubmoduleRetData (subalgebraInProof_148 ξ t Δ Ω)

def DerivationModelCondition : Prop := ∀ (k K ι : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] [Finite ι] (n : ℕ)
  (ξ : Fin n → K) (D : Fin n → Derivation k K K) (u : ι → K), Nonempty (Model k K) → IsTranscendenceBasis k ξ →
  (∀ i j, D j (ξ i) = if i = j then 1 else 0) →
    ∃ (R : Subalgebra k K) (U : SpaceMvPolynomialIsCoveringMapOnData (MvPolynomialAevalCondition R) n), DerivationDimKerIsClopenFormallyData U ξ D ∧ ∀ i, u i ∈ R

def SubalgebraAdjoinCondition : Prop := ∀ (k K ι : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (A : Subalgebra k K) (x : ι → K),
  Algebra.adjoin k (range x) = A → IsClosedEmbedding (MvPolynomialAevalCondition.inlIdentity x : MvPolynomialAevalCondition A → ι → ℂ) ∧
    range (MvPolynomialAevalCondition.inlIdentity x : MvPolynomialAevalCondition A → ι → ℂ) = {v | ∀ h : MvPolynomial ι k, MvPolynomial.aeval x h = 0 → MvPolynomial.aeval v h = 0}

def SubalgebraIsFractionRingCondition_8 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n d : ℕ) (y : Fin d → K)
  (A : Subalgebra k K) [IsFractionRing A K] (z : Fin n → K) (a : Fin n → ℕ), A.FG → CommGroupTopologicalSpaceOpenData y A z a →
    IsTranscendenceBasis k z → IsLocalHomeomorph (MvPolynomialAevalCondition.inlIdentity z : MvPolynomialAevalCondition A → Space n)

def TopologicalSpaceSpaceCondition_5 : Prop := ∀ (n : ℕ) (E : Type) [TopologicalSpace E] (p : E → Space n) (Q : Set E),
  IsLocalHomeomorph p → IsCompact Q → ∃ (N : ℕ) (c : Fin N → Space n) (r : Fin N → ℝ) (Φ : Fin N → Space n → E),
    (∀ γ, 0 < r γ ∧ ContinuousOn (Φ γ) (closedBall (c γ) (2 * r γ)) ∧ ∀ ζ ∈ closedBall (c γ) (2 * r γ), p (Φ γ ζ) = ζ) ∧
      ∀ x ∈ Q, ∃ γ, p x ∈ ball (c γ) (r γ) ∧ Φ γ (p x) = x

def SubalgebraIsFractionRingCondition_7 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (A R : Subalgebra k K)
  [IsFractionRing A K] [Nonempty (MvPolynomialAevalCondition R)] (z : Fin n → K), A ≤ R → R.FG → (∀ i, z i ∈ A) → IsTranscendenceBasis k z →
  ∃ (H : MvPolynomial (Fin n) ℂ) (e : MvPolynomialAevalCondition A → MvPolynomialAevalCondition R), H ≠ 0 ∧ ContinuousOn e {φ | MvPolynomial.eval (φ.inlIdentity z) H ≠ 0} ∧
    ∀ φ : MvPolynomialAevalCondition A, MvPolynomial.eval (φ.inlIdentity z) H ≠ 0 → ∀ ψ : MvPolynomialAevalCondition R, ψ = e φ ↔ ∀ s ∈ A, ψ.val s = φ.val s

def PolynomialMvPolynomialNumRelData : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (R : Subalgebra k K)
  (U : SpaceMvPolynomialIsCoveringMapOnData (MvPolynomialAevalCondition R) n) (ξ z : Fin n → K) (D : Fin n → Derivation k K K), DerivationDimKerIsClopenFormallyData U ξ D → (∀ i, z i ∈ R) →
  arithmeticEqMvPolynomial D z ≠ 0 → (arithmeticEqMvPolynomial D z)⁻¹ ∈ R → U.Indep (fun i => MvPolynomialAevalCondition.val (z i)) 1 ∧ ∀ H : MvPolynomial (Fin n) ℂ, H ≠ 0 →
    ∃ V J, U.CoeffCondition_4 V J ∧ V.Ω = {φ ∈ U.Ω | MvPolynomial.eval (φ.inlIdentity z) V.Δ ≠ 0} ∧
      (∀ ζ, MvPolynomial.eval ζ V.Δ ≠ 0 → MvPolynomial.eval ζ H ≠ 0) ∧
        ∀ φ ∈ V.Ω, V.p φ = φ.inlIdentity z ∧ J φ = φ.val (arithmeticEqMvPolynomial D z)

def SubalgebraInjectiveCondition (P : ∀ {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n d : ℕ} {y : Fin (d + 2) → K}
    {R : Subalgebra k K}, GenIndexLocRedData k y n → SpaceMvPolynomialIsCoveringMapOnData (MvPolynomialAevalCondition R) n → ℕ → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n d c : ℕ) (y : Fin (d + 2) → K) (A : GenIndexLocRedData k y n)
    (R : Subalgebra k K) (U : SpaceMvPolynomialIsCoveringMapOnData (MvPolynomialAevalCondition R) n), Function.Injective y → y 0 = 0 → y 1 = 1 → A.ValuationSubringAlgebraMapCondition_4 c → A.SignIdentityWittVectorCondition R →
      DerivationDimKerIsClopenFormallyData U A.submonoidEndRes A.D → P A U c

def ElimConditionCondition : Prop := SubalgebraInjectiveCondition fun A U _ => ∃ (N : ℕ) (b : Fin N → Fin A.N) (T : Fin N → ValuationAlgebraMapNatTraceDualData _ _),
  ElimCondition_2 U T ∧ ∀ γ, A.DifferentiableOnBallCondition (b γ) (T γ)

def InlIdentityElimConditionCondition : Prop := SubalgebraInjectiveCondition fun {_ _} _ _ _ _ {_ _ y _} A U c => U.ContinuousInjectiveCondition (MvPolynomialAevalCondition.inlIdentity y) ∧
  ∀ (N : ℕ) (b : Fin N → Fin A.N) (T : Fin N → ValuationAlgebraMapNatTraceDualData _ _), ElimCondition_2 U T → (∀ γ, A.DifferentiableOnBallCondition (b γ) (T γ)) →
    UnivRelativeInequalityAtCondition U (MvPolynomialAevalCondition.inlIdentity y) (A.expBound U c) T (fun γ => MvPolynomialAevalCondition.val (A.σ (b γ))) (A.a ∘ b) c

def ModelSubmoduleCondition_3 : Prop := SubalgebraInjectiveCondition fun {k K} _ _ _ _ {_ _ y _} A U c => ∀ q : ℕ, 0 < q →
  U.EffectiveFormImpl (A.expBound U c - maxLeRange (MvPolynomialAevalCondition.inlIdentity y) + (q : ℝ)⁻¹ • U.α) → ∃ (e : ℕ) (f : K), 0 < e ∧ f ≠ 0 ∧
    ∀ (O : ValuationSubring K) b, (∀ x ∈ A.ring b, x ∈ O) → ∀ j, ∃ i,
      O.valuation (y j ^ (e * q) * f) ≤ O.valuation (A.integralIdentity_3 b) ^ (e * q) * O.valuation (A.w (A.o i)) ^ e

end Arithmetic.MilnorWood.CoversAndRothBounds
