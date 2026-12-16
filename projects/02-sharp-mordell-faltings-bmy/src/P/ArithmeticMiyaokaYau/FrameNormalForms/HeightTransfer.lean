import P.CurvesOverFunctionFields.CurveUltraproducts.MemIInfOfMemMat
import P.ArithmeticMiyaokaYau.FinitePlaceHeights.FinitePlaceInf
import P.CurvesOverFunctionFields.LocalNodalReduction.OrderOneCentersIsolated
import P.CurvesOverFunctionFields.PlacesAndReductionData.Size

noncomputable section

namespace Arithmetic.Parshin.SpecialisationHeights

open Filter Module FunctionFieldCurves IntermediateField DynamicalSetting
open scoped NNReal Classical Pointwise

set_option linter.unusedVariables false

def AbsoluteValueMatrixCondition_13 (p : ∀ (k J : Type) [Field k] [Fintype J] (r : ℕ) (_ : k → ℝ) (_ : Matrix (Fin r) J k), (J → ℝ) → Prop) :
    Prop := ∀ (k J : Type) [Field k] [Fintype J] (r : ℕ) (v : AbsoluteValue k ℝ) (A : Matrix (Fin r) J k) (ω : J → ℝ),
  IsNonarchimedean v → (∀ j, ∃ c, ω j = v c) → p k J r v A ω

def TruncCarrier : Prop := ∀ (k J : Type) [Field k] [Fintype J] (r : ℕ) (A : Matrix (Fin r) J k),
  (LinearIndependent k A ↔ ∃ σ : Fin r → J, (A.submatrix id σ).det ≠ 0) ∧
  ∀ (v : AbsoluteValue k ℝ) (ω : J → ℝ), (∀ j, 0 ≤ ω j) →
    (∀ g : Matrix (Fin r) (Fin r) k, submatrixDet v (g * A) ω = v g.det * submatrixDet v A ω) ∧
    (∀ σ : Fin r → J, v (A.submatrix id σ).det * ∏ j, ω (σ j) ≤ submatrixDet v A ω) ∧ 1 ≤ maxTop v A ω ∧
    ((∃ σ : Fin r → J, submatrixDet v A ω = v (A.submatrix id σ).det * ∏ j, ω (σ j)) ∨ submatrixDet v A ω = 0) ∧
    (LinearIndependent k A → (∀ j, 0 < ω j) → 0 < submatrixDet v A ω)

def NumberFieldFinrankCondition_16 : Prop := AbsoluteValueMatrixCondition_13 fun k J _ _ r v A ω => (0 < submatrixDet v A ω → ∀ a,
  (⨆ i, v (a i)) ≤ maxTop v A ω * idealEqLog v A ω a ∧ idealEqLog v A ω a ≤ maxTop v A ω * ⨆ i, v (a i)) ∧
  ((∀ a, idealEqLog v A ω a = ⨆ i, v (a i)) → submatrixDet v A ω = 1 ∧ maxTop v A ω = 1)

def SubmatrixDetIdealMembershipCondition : Prop := AbsoluteValueMatrixCondition_13 fun k J _ _ r v A ω => (∃ c, submatrixDet v A ω = v c) ∧ (0 < submatrixDet v A ω → ∀ p (t : ℝ), 0 ≤ t →
  ((∀ a, idealEqLog v A ω a ≤ 1 → v (∑ i, a i * p i) ≤ t) ↔ idealMembership_2 v A ω p ≤ t))

def Span : Prop := AbsoluteValueMatrixCondition_13 fun k J _ _ r v A _ => 0 < submatrixDet v A 1 → ∀ y, (∃ c : J → k, (∀ j, v (c j) ≤ 1) ∧
  y = A.mulVec c) ↔ ∀ (σ : Fin r → J) i, v ((A.submatrix id σ).updateCol i y).det ≤ submatrixDet v A 1

section

variable {K : Type} [Field K] (A : Subfield K)

structure AlgGenAtomSpanData : Prop where
  congr : ∀ f g, AlgImpl A f → (∀ᶠ τ in gen K, f τ = g τ) → AlgImpl A g
  atom : ∀ a ∈ A, AlgImpl A fun τ => τ.φ a
  nat : ∀ n : ℕ, AlgImpl A fun _ => n
  add : ∀ f g, AlgImpl A f → AlgImpl A g → AlgImpl A fun τ => f τ + g τ
  sub : ∀ f g, AlgImpl A f → AlgImpl A g → AlgImpl A fun τ => f τ - g τ
  mul : ∀ f g, AlgImpl A f → AlgImpl A g → AlgImpl A fun τ => f τ * g τ
  div : ∀ f g, AlgImpl A f → AlgImpl A g → AlgImpl A fun τ => f τ / g τ
  det : ∀ (r : ℕ) (M : ∀ τ : IsCompactContDiffCondition K, Matrix (Fin r) (Fin r) τ.k), (∀ i j, AlgImpl A fun τ => M τ i j) →
    AlgImpl A fun τ => (M τ).det

structure GenAtomAlgSpanData : Prop where
  congr : ∀ f g, ProjectiveVarietiesCondition A f → (∀ᶠ τ in gen K, f τ = g τ) → ProjectiveVarietiesCondition A g
  atom : ∀ f, AlgImpl A f → ProjectiveVarietiesCondition A fun τ => τ.v (f τ)
  zero : ProjectiveVarietiesCondition A fun _ => 0
  one : ProjectiveVarietiesCondition A fun _ => 1
  mul : ∀ f g, ProjectiveVarietiesCondition A f → ProjectiveVarietiesCondition A g → ProjectiveVarietiesCondition A fun τ => f τ * g τ
  inv : ∀ f, ProjectiveVarietiesCondition A f → ProjectiveVarietiesCondition A fun τ => (f τ)⁻¹
  pow : ∀ f (n : ℕ), ProjectiveVarietiesCondition A f → ProjectiveVarietiesCondition A fun τ => f τ ^ n
  max : ∀ f g, ProjectiveVarietiesCondition A f → ProjectiveVarietiesCondition A g → ProjectiveVarietiesCondition A fun τ => max (f τ) (g τ)
  min : ∀ f g, ProjectiveVarietiesCondition A f → ProjectiveVarietiesCondition A g → ProjectiveVarietiesCondition A fun τ => min (f τ) (g τ)
  prod : ∀ (ι : Type) (s : Finset ι) (f : ι → IsCompactContDiffCondition K → ℝ), (∀ i ∈ s, ProjectiveVarietiesCondition A (f i)) → ProjectiveVarietiesCondition A fun τ => ∏ i ∈ s, f i τ
  sup : ∀ (ι : Type) [Finite ι] (f : ι → IsCompactContDiffCondition K → ℝ), (∀ i, ProjectiveVarietiesCondition A (f i)) → ProjectiveVarietiesCondition A fun τ => ⨆ i, f i τ
  inf : ∀ (ι : Type) [Finite ι] (f : ι → IsCompactContDiffCondition K → ℝ), (∀ i, ProjectiveVarietiesCondition A (f i)) → ProjectiveVarietiesCondition A fun τ => ⨅ i, f i τ

structure GenLogNegSpanData : Prop where
  congr : ∀ f g, EvenEvenData A f → (∀ᶠ τ in gen K, f τ = g τ) → EvenEvenData A g
  log : ∀ f, ProjectiveVarietiesCondition A f → EvenEvenData A fun τ => Real.log (f τ)
  zero : EvenEvenData A fun _ => 0
  add : ∀ f g, EvenEvenData A f → EvenEvenData A g → EvenEvenData A fun τ => f τ + g τ
  neg : ∀ f, EvenEvenData A f → EvenEvenData A fun τ => -f τ
  int : ∀ f (n : ℤ), EvenEvenData A f → EvenEvenData A fun τ => n * f τ
  max : ∀ f g, EvenEvenData A f → EvenEvenData A g → EvenEvenData A fun τ => max (f τ) (g τ)
  min : ∀ f g, EvenEvenData A f → EvenEvenData A g → EvenEvenData A fun τ => min (f τ) (g τ)
  inf : ∀ (ι : Type) [Finite ι] (f : ι → IsCompactContDiffCondition K → ℝ), (∀ i, EvenEvenData A (f i)) → EvenEvenData A fun τ => ⨅ i, f i τ

end

def PullAlgLamProjData : Prop := ∀ (K : Type) [Field K] (A : Subfield K), AlgGenAtomSpanData A

def MaxGenCondition : Prop := ∀ (K : Type) [Field K] (S T : Finset K), (∀ τ : IsCompactContDiffCondition K, 0 ≤ τ.submoduleEqTop S ∧
  τ.submoduleEqTop (S ∪ T) = max (τ.submoduleEqTop S) (τ.submoduleEqTop T) ∧ (∀ a ∈ S, τ.v (τ.φ a) ≤ τ.submoduleEqTop S) ∧ (∀ a, τ.submoduleEqTop {a} = τ.v (τ.φ a)) ∧
    (S.Nonempty → ∃ a ∈ S, τ.submoduleEqTop S = τ.v (τ.φ a))) ∧
  ∀ᶠ τ in gen K, τ.submoduleEqTop (S * T) = τ.submoduleEqTop S * τ.submoduleEqTop T ∧ (0 < τ.submoduleEqTop S ↔ ∃ a ∈ S, a ≠ 0)

def PullLamAtomProjData : Prop := ∀ (K : Type) [Field K] (A : Subfield K), GenAtomAlgSpanData A
def PullLamLogProjData : Prop := ∀ (K : Type) [Field K] (A : Subfield K), GenLogNegSpanData A

def MatrixLamCondition : Prop := ∀ (K J : Type) [Field K] [Fintype J] (A : Subfield K) (r : ℕ)
  (M : ∀ τ : IsCompactContDiffCondition K, Matrix (Fin r) J τ.k) (ω : IsCompactContDiffCondition K → J → ℝ), (∀ i j, AlgImpl A fun τ => M τ i j) →
  (∀ j, ProjectiveVarietiesCondition A fun τ => ω τ j) → ProjectiveVarietiesCondition A (fun τ => submatrixDet τ.v (M τ) (ω τ)) ∧ ProjectiveVarietiesCondition A (fun τ => maxTop τ.v (M τ) (ω τ)) ∧
    ∀ p : ∀ τ : IsCompactContDiffCondition K, Fin r → τ.k, (∀ i, AlgImpl A fun τ => p τ i) → ProjectiveVarietiesCondition A fun τ => idealMembership_2 τ.v (M τ) (ω τ) (p τ)

def SourceContDiffAtCondition {K : Type} [Field K] (β : Valuation K ℝ≥0) : Prop := ∀ n : ℕ, n ≠ 0 → β n = 1

def SubmoduleMvPolynomialCondition {K : Type} [Field K] (S T : Finset K) : Prop := ∀ β : Valuation K ℝ≥0, SourceContDiffAtCondition β → ∀ s ∈ S, ∃ t ∈ T, β s ≤ β t

def ValuationAlgebraMapCondition_5 : Prop := ∀ (K E : Type) [Field K] [Field E] [Algebra K E] (v : Valuation K ℝ≥0),
  ∃ w : Valuation E ℝ≥0, ∀ a, w (algebraMap K E a) = v a

def IsDomainUniqueFactorizationMonoid_2 : Prop := ∀ (R M : Type) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [Field M] [Algebra R M]
  [IsFractionRing R M] (c : M), c ∉ (algebraMap R M).range →
    ∃ β : Valuation M ℝ≥0, (∀ a, β (algebraMap R M a) ≤ 1) ∧ 1 < β c

def Integral : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (s : Finset K) (y : K),
  (∀ β : Valuation K ℝ≥0, SourceContDiffAtCondition β → (∀ a ∈ s, β a ≤ 1) → β y ≤ 1) → IsIntegral (Algebra.adjoin ℚ (s : Set K)) y

def NumberFieldFinrankCondition_5 : Prop := ∀ (K : Type) [Field K] [CharZero K] (s : Finset K) (y : K),
  IsIntegral (Algebra.adjoin ℚ (s : Set K)) y → ∃ M L : ℕ, M ≠ 0 ∧ ∀ᶠ τ : IsCompactContDiffCondition K in gen K,
    (∀ a ∈ s, τ.v (τ.φ a) ≤ 1) →
    τ.v M * τ.v (τ.φ y) ≤ L ∧ (IsNonarchimedean τ.v → τ.v M * τ.v (τ.φ y) ≤ 1)

def DepMatrixCondition : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (S T : Finset K), SubmoduleMvPolynomialCondition S T →
  ∃ M L : ℕ, M ≠ 0 ∧ L ≠ 0 ∧ ∀ᶠ τ : IsCompactContDiffCondition K in gen K, τ.v M * τ.submoduleEqTop S ≤ L * τ.submoduleEqTop T ∧
    (IsNonarchimedean τ.v → τ.v M * τ.submoduleEqTop S ≤ τ.submoduleEqTop T)

def AlgebraicImpl : Prop := ∀ (K : Type) [Field K] [CharZero K] (H S : Finset K), 1 ∈ H →
  Algebra.IsAlgebraic (adjoin ℚ (H : Set K)) K → ∃ (f : K) (n : ℕ), f ≠ 0 ∧ SubmoduleMvPolynomialCondition ({f} * S) (H ^ n)

def mvPowerSeriesDvdDiagonal {K : Type} (φ : K → AlgebraicClosureCarrier) (S : Finset K) : ℝ := heightImpl fun a : S => φ a

def FilterCharZeroCondition (p : ∀ (I : Type) (_ : Filter I) (K : Type) [Field K] (_ : I → K → AlgebraicClosureCarrier) (κ : Type) [Finite κ],
    (κ → K) → Prop) : Prop := ∀ (I : Type) (U : Filter I) (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
  (φ : I → K → AlgebraicClosureCarrier) (κ : Type) [Finite κ] (a : κ → K), FilterNatCastData U (B := fun _ => AlgebraicClosureCarrier) φ →
    Algebra.IsAlgebraic (adjoin ℚ (Set.range a)) K → p I U K φ κ a

def HyperbolicUniformPointsCondition : Prop := FilterCharZeroCondition fun I U K _ φ κ _ a => (∀ S T : Finset K, (∃ s ∈ S, s ≠ 0) → (∃ s ∈ T, s ≠ 0) →
  (∀ᶠ i in U, 0 ≤ mvPowerSeriesDvdDiagonal (φ i) S ∧ mvPowerSeriesDvdDiagonal (φ i) (S * T) = mvPowerSeriesDvdDiagonal (φ i) S + mvPowerSeriesDvdDiagonal (φ i) T) ∧
    (SubmoduleMvPolynomialCondition S T → ∃ C, ∀ᶠ i in U, mvPowerSeriesDvdDiagonal (φ i) S ≤ mvPowerSeriesDvdDiagonal (φ i) T + C)) ∧ (∀ f i, mvPowerSeriesDvdDiagonal (φ i) {f} = 0) ∧
  ∀ (ι : Type) [Fintype ι] (c : ι → K), ∀ᶠ i in U, mvPowerSeriesDvdDiagonal (φ i) (insert 1 (Finset.univ.image c)) = ht fun j => φ i (c j)

def ArithmeticCondition_177 : Prop := FilterCharZeroCondition fun I U K _ φ κ _ a => ∀ (ι : Type) [Finite ι] (c : ι → K),
  ∃ C, ∀ᶠ i in U, ht (fun j => φ i (c j)) ≤ C * (ht (fun t => φ i (a t)) + 1)

def ArithmeticLocCondition : Prop := ∀ (K L Ω : Type) [Field K] [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t →
  ∀ i : K →+* Ω, (∀ A f, EvenEvenData A f → SubmoduleColIdentityCondition fun b : FieldPointAbsoluteValueStrictData L t => f ⟨Ω, i, avImpl b.1⟩) ∧ ∀ (S : Finset K), ∀ s ∈ S, s ≠ 0 →
    SubmoduleColIdentityCondition (fun b : FieldPointAbsoluteValueStrictData L t => Real.log (IsCompactContDiffCondition.submoduleEqTop ⟨Ω, i, avImpl b.1⟩ S)) ∧
      eNNRealLeBall (fun b : FieldPointAbsoluteValueStrictData L t => Real.log (IsCompactContDiffCondition.submoduleEqTop ⟨Ω, i, avImpl b.1⟩ S)) = ModuliHeights.ht L t i ({s⁻¹} * S)

def PrimeSubfieldCondition_3 : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (S T H : Finset K) (m : ℕ), 1 ∈ H →
  (∃ s ∈ S, s ≠ 0) → (∃ s ∈ T, s ≠ 0) → Algebra.IsAlgebraic (adjoin ℚ (H : Set K)) K →
  (∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t → ∀ i : K →+* Ω,
    eNNRealLeBall (fun b : FieldPointAbsoluteValueStrictData L t => Real.log (IsCompactContDiffCondition.submoduleEqTop ⟨Ω, i, avImpl b.1⟩ T)) ≤
      eNNRealLeBall fun b : FieldPointAbsoluteValueStrictData L t => Real.log (IsCompactContDiffCondition.submoduleEqTop ⟨Ω, i, avImpl b.1⟩ S)) →
  ∃ (f : K) (n : ℕ), f ≠ 0 ∧ SubmoduleMvPolynomialCondition ({f} * T ^ (m * n + 1)) (S ^ (m * n) * H ^ n)

def GenLogCondition : Prop := FilterCharZeroCondition fun I U K _ φ κ _ a => ∀ S T : Finset K, (∃ s ∈ S, s ≠ 0) → (∃ s ∈ T, s ≠ 0) →
  ∀ f : IsCompactContDiffCondition K → ℝ, (∀ᶠ τ in gen K, f τ = Real.log (τ.submoduleEqTop S) - Real.log (τ.submoduleEqTop T)) → ∀ᶠ i in U,
    PluricanonicalDegree.NumberFieldCondition_2 fun E _ _ _ => ∀ T' : Ext E, (∀ c ∈ S ∪ T, subalgebraInProof E (φ i c)) →
      (Function.support fun v => f ⟨AlgebraicClosureCarrier, φ i, T'.fin v⟩).Finite ∧
        T'.disjointUnionImpl (fun v => f ⟨AlgebraicClosureCarrier, φ i, v⟩) = finrank ℚ E * (mvPowerSeriesDvdDiagonal (φ i) S - mvPowerSeriesDvdDiagonal (φ i) T)

def HeightTransferImpl : Prop := FilterCharZeroCondition fun I U K _ φ κ _ a => ∀ A f, EvenEvenData A f →
  (∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t → ∀ i : K →+* Ω,
    0 ≤ eNNRealLeBall fun b : FieldPointAbsoluteValueStrictData L t => f ⟨Ω, i, avImpl b.1⟩) → ∀ ε > (0 : ℝ), ∃ (C : ℝ) (Z : Finset K), (Z : Set K) ⊆ A ∧
  ∀ᶠ i in U, PluricanonicalDegree.NumberFieldCondition_2 fun E _ _ _ => ∀ T : Ext E, (∀ c ∈ Z, subalgebraInProof E (φ i c)) →
    (Function.support fun v => f ⟨AlgebraicClosureCarrier, φ i, T.fin v⟩).Finite ∧
      -(finrank ℚ E * (ε * ht (fun t => φ i (a t)) + C)) ≤ T.disjointUnionImpl fun v => f ⟨AlgebraicClosureCarrier, φ i, v⟩

def PolynomialAevalCondition_2 : Prop := PluricanonicalDegree.NumberFieldCondition_2 fun F _ _ _ => ∀ (c : AlgebraicClosureCarrier) (p : Polynomial F), p ≠ 0 → Polynomial.aeval c p = 0 →
  ∃ M : ℕ, M ≠ 0 ∧ Real.log M ≤ p.natDegree * finrank ℚ F * ht ![c] ∧
    ∀ v : AbsoluteValue AlgebraicClosureCarrier ℝ, IsNonarchimedean v → v M * v c ≤ 1

def AvoidsCenters : Prop := FilterCharZeroCondition fun I U K _ φ κ _ a => ∀ A f, ProjectiveVarietiesCondition A f → ∃ C : ℝ, ∀ᶠ i in U,
  PluricanonicalDegree.NumberFieldCondition_2 fun F _ _ _ => (∀ t, subalgebraInProof F (φ i (a t))) → ∃ M : ℕ, M ≠ 0 ∧
    Real.log M ≤ finrank ℚ F * (C * (ht (fun t => φ i (a t)) + 1)) ∧
      ∀ v : AbsoluteValue AlgebraicClosureCarrier ℝ, IsNonarchimedean v → v M * f ⟨AlgebraicClosureCarrier, φ i, v⟩ ≤ 1

def SpanCondition_6 : Prop := TruncCarrier
def SpanCondition_4 : Prop := TruncCarrier → NumberFieldFinrankCondition_16
def SpanValCondition : Prop := TruncCarrier → SubmatrixDetIdealMembershipCondition
def FactorialConditionMonicCondition : Prop := TruncCarrier → Span
def ArithmeticEffectiveFormCondition_8 : Prop := PullAlgLamProjData
def ValValuationConditionCondition : Prop := MaxGenCondition
def ArithmeticEffectiveFormCondition_6 : Prop := MaxGenCondition → PullLamAtomProjData
def ArithmeticEffectiveFormCondition_7 : Prop := MaxGenCondition → PullLamAtomProjData → PullLamLogProjData
def LamConditionSubConditionCondition : Prop := PullAlgLamProjData → PullLamAtomProjData → MatrixLamCondition
def ValValuationConditionCondition_2 : Prop := NodalReduction.IsAlgebraicValuationCondition_2 → Val.ValuationTranscendentalCondition → Val.ValuationCondition_7 → ValuationAlgebraMapCondition_5
def IntegralCoreConditionCondition : Prop := IsDomainUniqueFactorizationMonoid_2
def LiftSpanCondition : Prop := ValuationAlgebraMapCondition_5 → IsDomainUniqueFactorizationMonoid_2 → Integral
def CoreCondition_2 : Prop := NumberFieldFinrankCondition_5
def FilterConditionCondition : Prop := MaxGenCondition → Integral → NumberFieldFinrankCondition_5 → DepMatrixCondition
def AlgebraicDualCondition_2 : Prop := AlgebraicImpl
def AlgebraicDualCondition_3 : Prop := PluricanonicalDegree.NumberFieldPlaceCondition → MaxGenCondition → DepMatrixCondition → HyperbolicUniformPointsCondition
def AlgebraicDualCondition : Prop := PluricanonicalDegree.NumberFieldPlaceCondition → AlgebraicImpl → HyperbolicUniformPointsCondition → ArithmeticCondition_177
def DualHeightTransferCondition : Prop := NormValuationMeanVData → MaxGenCondition → ArithmeticLocCondition
def LiftConeConditionCondition_2 : Prop := NormValuationMeanVData → ModuliHeights.Dual → MaxGenCondition → ArithmeticLocCondition → PrimeSubfieldCondition_3
def HeightTransferAvoidsCentersCondition : Prop := PluricanonicalDegree.NumberFieldPlaceCondition → GenLogCondition
def HeightTransferCondition : Prop := NormValuationMeanVData → HyperbolicUniformPointsCondition → ArithmeticLocCondition → PrimeSubfieldCondition_3 → GenLogCondition → HeightTransferImpl
def AvoidsCentersCondition_4 : Prop := PluricanonicalDegree.NumberFieldPlaceCondition → PolynomialAevalCondition_2
def AvoidsCentersCondition : Prop := PluricanonicalDegree.NumberFieldPlaceCondition → MaxGenCondition → ArithmeticCondition_177 → PolynomialAevalCondition_2 → AvoidsCenters

structure ModelCondition : Prop where
  mvPolynomialIffEval : TruncCarrier
  polynomialMvPolynomial_2 : NumberFieldFinrankCondition_16
  spanInProof_7 : SubmatrixDetIdealMembershipCondition
  span : Span
  alg : PullAlgLamProjData
  mon : PullLamAtomProjData
  trop : PullLamLogProjData
  mat : MatrixLamCondition
  isAlgebraicHaveI : ArithmeticCondition_177
  meanInProof : ArithmeticLocCondition
  totals : GenLogCondition
  transfer : HeightTransferImpl
  clear : AvoidsCenters

end Arithmetic.Parshin.SpecialisationHeights
