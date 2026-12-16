module
public import P.AbcPolynomialMethod.AbcStatements.ProjVariety

@[expose] public section

namespace Arithmetic.V.SchemeSetting

open MvPolynomial Module AbcStatement

def BombieriLang : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ProjVariety k) (n : ℕ), 0 < n →
    IsGeneralType k V.functionFieldInProof n →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], V.MvPolynomialIsHomogeneousCondition_27 F

def NumberFieldModelCondition_5 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ProjVariety k) (n : ℕ), 0 < n →
    ∀ Y : Model k V.functionFieldInProof, Y.HasTrdegPluriFormCondition_2 n →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], V.MvPolynomialIsHomogeneousCondition_27 F

def HasTrdegPluriFormCondition (k K : Type) [Field k] [Field K] [Algebra k K] (n : ℕ) : Prop :=
  HasTrdeg k K n ∧ ∃ (m : ℕ) (ω : Fin (n + 1) → PluriForm k K n m), IndependentRatios k n m ω ∧
    ∀ i (O : ValuationSubring K), (∀ a : k, algebraMap k K a ∈ O) →
      IsRegularOn k n m (O : Set K) (ω i)

def NumberFieldFunctionFieldCondition_2 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ProjVariety k) (n : ℕ), 0 < n →
    HasTrdegPluriFormCondition k V.functionFieldInProof n →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], V.MvPolynomialIsHomogeneousCondition_27 F

def CharZeroHasTrdegCondition_3 : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ), HasTrdeg k K n →
    Nonempty (Model k K) → ∃ (J : ℕ) (A : Fin J → Subalgebra k K), (∀ j, PrimeSpectrumIsRegularLocalRing n (A j)) ∧
      ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) → ∃ j, ∀ a ∈ A j, (a : K) ∈ O

def NumberFieldCharZeroCondition_4 : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K] (n : ℕ),
    HasTrdeg k K n → HasTrdeg ℚ K n

def CharZeroHasTrdegCondition_2 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n : ℕ), HasTrdeg ℚ K n →
    Nonempty (Basis (Fin n) K (Derivation ℚ K K))

def NumberFieldCharZeroCondition_2 : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K] (n m : ℕ)
    (aevalEqPolynomial : Basis (Fin n) K (Derivation ℚ K K)), ∃ ev : PluriForm k K n m →ₗ[K] K,
      Function.Injective ev ∧ ∀ z : Fin m → Fin n → K,
        ev (PiTensorProduct.tprod K fun e => wedgeD k n (z e)) =
          ∏ e, (Matrix.of fun i j => aevalEqPolynomial j (z e i)).det

def PairMatrixCondition : Prop :=
  ∀ (P : Pair) (m : ℕ) (f : P.K), (∀ b q, ∃ (t : ℕ) (c : Fin t → P.K)
    (z : Fin t → Fin m → Fin P.n → P.K), (∀ a, P.ChartAsIdealCondition b q (c a)) ∧
      (∀ a e i, P.ChartAsIdealCondition b q (z a e i)) ∧
        f = ∑ a, c a * ∏ e, (Matrix.of fun i j => P.aevalEqPolynomial j (z a e i)).det) →
    P.AevalConditionMatrixDetCondition m 0 f

def NumberFieldCharZeroCondition_11 : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K] (n : ℕ)
    (Y : Model k K), 0 < n → Y.HasTrdegPluriFormCondition_2 n → ∀ (F : Type) [Field F] [NumberField F],
      ∃ A : Subalgebra ℚ K, A.FG ∧ IsEmpty (A →ₐ[ℚ] F)

def ArithmeticSchemeSettingCondition_17 : Prop :=
  IsCMConditionCurvesCondition → NumberFieldCharZeroCondition_4 → CharZeroHasTrdegCondition_2 → NumberFieldCharZeroCondition_2 → PairMatrixCondition →
    NumberFieldCharZeroCondition_11

def NumberFieldSubalgebraCondition_24 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ProjVariety k) (F : Type) [Field F]
    [NumberField F] [Algebra k F] (A : Subalgebra ℚ V.functionFieldInProof), A.FG →
      IsEmpty (A →ₐ[ℚ] F) → V.MvPolynomialIsHomogeneousCondition_27 F

def ModelFunctionFieldCondition : Prop :=
  ∀ (k : Type) [Field k] (V : ProjVariety k), Nonempty (Model k V.functionFieldInProof)

def ModelSubalgebraCondition_3 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K], Nonempty (Model k K) → ∀ (J : ℕ)
    (A : Fin J → Subalgebra k K), (∀ j, (A j).FG) →
      (∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) →
        ∃ j, ∀ a ∈ A j, (a : K) ∈ O) →
      ∃ Y : Model k K, ∀ b (q : PrimeSpectrum (Y.chartImpl b)),
        ∃ j, ∃ p : PrimeSpectrum (A j), asIdealInProof (A j) p ⊆ Y.localRingImpl b q

def PluriFormModelCondition : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n m r : ℕ) (ω : Fin r → PluriForm k K n m),
    Nonempty (Model k K) →
      (∀ i (O : ValuationSubring K), (∀ a : k, algebraMap k K a ∈ O) →
        IsRegularOn k n m (O : Set K) (ω i)) →
      ∃ Y : Model k K, ∀ i b (q : PrimeSpectrum (Y.chartImpl b)),
        IsRegularOn k n m (Y.localRingImpl b q) (ω i)

def IsDomainIsNoetherianRingCondition_4 : Prop :=
  ∀ (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A],
    (∀ P : PrimeSpectrum A, IsRegularLocalRing (Localization.AtPrime P.asIdeal)) →
      IsIntegrallyClosed A

def CharZeroSubalgebraCondition_6 : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (A : Subalgebra k K),
    PrimeSpectrumIsRegularLocalRing n A → ∀ (q : PrimeSpectrum A) (y : K),
      (∀ p : PrimeSpectrum A, p ≤ q → p.asIdeal.height = 1 → y ∈ asIdealInProof A p) → y ∈ asIdealInProof A q

def ArithmeticSchemeSettingCondition_4 : Prop := IsDomainIsNoetherianRingCondition_4 → CharZeroSubalgebraCondition_6

def CharZeroSubalgebraCondition_4 : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (A : Subalgebra k K),
    PrimeSpectrumIsRegularLocalRing n A → HasTrdeg k K n → ∀ p : PrimeSpectrum A, p.asIdeal.height = 1 →
      ∃ O : ValuationSubring K, IsDivisorial k n O ∧ (O : Set K) = asIdealInProof A p

def SubalgebraPrimeSpectrumCondition : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n m : ℕ) (A : Subalgebra k K)
    (q : PrimeSpectrum A) (y : Fin n → K), (∀ i, y i ∈ asIdealInProof A q) →
      (∀ z ∈ asIdealInProof A q, ∃ c : Fin n → K, (∀ i, c i ∈ asIdealInProof A q) ∧
        KaehlerDifferential.D k K z = ∑ i, c i • KaehlerDifferential.D k K (y i)) →
      ∀ p : PrimeSpectrum A, p ≤ q → ∀ ω : PluriForm k K n m,
        IsRegularOn k n m (asIdealInProof A p) ω → ∃ h ∈ asIdealInProof A p,
          ω = h • (PiTensorProduct.tprod K fun _ => wedgeD k n y : PluriForm k K n m)

def PluriFormIsRegularOnCondition : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n m : ℕ) (ω : PluriForm k K n m),
    IsRegularOn k n m Set.univ ω

def CharZeroSubalgebraCondition : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n m : ℕ) (A : Subalgebra k K),
    PrimeSpectrumIsRegularLocalRing n A → HasTrdeg k K n → ∀ ω : PluriForm k K n m,
      (∀ O : ValuationSubring K, IsDivisorial k n O → IsRegularOn k n m (O : Set K) ω) →
        ∀ q : PrimeSpectrum A, IsRegularOn k n m (asIdealInProof A q) ω

def ArithmeticSchemeSettingCondition_8 : Prop :=
  CharZeroSubalgebraCondition_6 → CharZeroSubalgebraCondition_4 → SubalgebraPrimeSpectrumCondition → PluriFormIsRegularOnCondition →
    CharZeroSubalgebraCondition

def ModelIsGeneralTypeCondition : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n : ℕ) (Y : Model k K),
    Y.HasTrdegPluriFormCondition_2 n → IsGeneralType k K n

def ModelCondition_7 : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (Y : Model ℚ K), Y.HasTrdegPluriFormCondition_2 1

def IdealCondition_8 : Prop :=
  ∀ V : ProjVariety ℚ, V.M = 1 → V.ideal = ⊥ → ¬ V.MvPolynomialIsHomogeneousCondition_27 ℚ

end Arithmetic.V.SchemeSetting
