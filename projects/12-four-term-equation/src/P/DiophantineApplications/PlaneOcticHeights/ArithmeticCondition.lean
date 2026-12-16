import P.DiophantineApplications.PlaneOcticHeights.FermatSurfaceStatements

noncomputable section
namespace Arithmetic.PlaneOctic
open NumberField IsDedekindDomain Height Module Arithmetic.LevelSeven Arithmetic.LevelSeven.Field Arithmetic.PadicValuationGraphs Arithmetic.TwoAdicEighthPowers

def UnivGcdCondition : Prop := ∀ (F : Type) [Field F] [NumberField F] (s : Fin 4 → F), IsNondegenerateZeroSum s →
  (BoxCondition_2 fun i => algebraMap F (AlgebraicClosure F) (s i)) ∨
    logHeight s ≤ ack 13 28 * countHeightOneSpectrum s + ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|)

def NormedAddCommGroupInnerProduct : Prop := ∀ (F : Type) [Field F] [NumberField F] (N : ℕ), 7 ≤ N → N ≠ 8 → ∀ c x : Fin 4 → F,
  (IsNondegenerateZeroSum fun i => c i * x i ^ N) → HeightLe 28 N c x

def SubmoduleCondition : Prop := ∀ (k L : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field L] [Algebra k L], IsCurveFunctionField k L →
  functionFieldGenus k L ≤ 1 → SquarefreeNatDegreeCondition k L

def CharZeroFiniteDimensionalCondition_11 : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L], IsCurveFunctionField k L →
  FiniteDimensional k (regularDifferentials k L)

def BoxConditionCondition_2 : Prop := ∀ (K : Type) [Field K] (u : Fin 4 → K), BoxCondition_2 u → IsOnOctic u

def CharZeroIsAlgClosedCondition_78 : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (u : Fin 4 → K), ∑ i, u i = 0 →
  IsOnOctic u → BoxCondition_2 u

def ArithmeticPlaneOcticCondition_5 : Prop := PlaneOcticParametrization → CharZeroIsAlgClosedCondition_78

def PrimeCharPCondition : Prop := ∀ (F : Type) [Field F] [CharZero F],
  {u : Fin 4 → F | u 3 = -32 ∧ ∑ i, u i = 0 ∧ planeOctic u = 0 ∧ u ∉ octicParam '' ellipticAffinePoints F}.Finite

def AbcRelativeFixedDegreeCondition : Prop := PlaneOcticParametrization → OcticParamBirational → PrimeCharPCondition

def ArithmeticPlaneOcticCondition_6 : Prop := UnivGcdCondition → BoxConditionCondition_2 → SevenFullHeightBound

def ArithmeticPlaneOcticCondition_4 : Prop := SevenFullHeightBound → PrimeCharPCondition → SevenFullSumsInfiniteIff

def ArithmeticCondition_280 : Prop := SevenFullHeightBound → PrimeCharPCondition → OcticEqualSumsFinite

def OffLinesCondition : Prop := NormedAddCommGroupInnerProduct → OffLines

def UniformlyEncardCondition : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (f : Polynomial k), Squarefree f →
  0 < f.natDegree → ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (t y : L), IsCurveFunctionField k L ∧ TranscendentalAevalCondition f t y

def ArithmeticPlaneOcticCondition_3 : Prop := PlaneOcticParametrization → UniformlyEncardCondition → PlaneOcticIrreducible

def GenusCondition_9 (k : Type) [Field k] : Prop := ∀ (L : Type) [Field L] [Algebra k L] (N : ℕ) (a : Fin 4 → L), 7 ≤ N →
  IsCurveFunctionField k L → functionFieldGenus k L ≤ 1 → IsNonconstantTuple k a → (IsNondegenerateZeroSum fun i => a i ^ N) → IsOnOctic fun i => a i ^ N

def GenusConditionCondition_9 : Prop := FourTermFunctionFields.GenusTranscendentalCondition → BoxConditionCondition_2 → GenusCondition_9 ℂ

def UnivGcdCondition_9 : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k], GenusCondition_9 k

def FullCondition_5 : Prop := SubmoduleCondition → CharZeroTrdegCondition → UniformlyEncardCondition → GenusCondition_9 ℂ → UnivGcdCondition_9

def AtTopPullCondition : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (P : L × L) (τ : L) (c : k)
  (m n : ℕ), IsCurveFunctionField k L → P ∈ ellipticAffinePoints L → Transcendental k P.1 → c ≠ 0 → 0 < m → 2 * m < n →
    τ ^ n = c • (P.1 + 1) ^ m → 2 ≤ functionFieldGenus k L

def CorollariesCondition_230 : Prop := CharZeroFiniteDimensionalCondition_11 → AtTopPullCondition

def CharZeroGenusCondition : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (N : ℕ) (a : Fin 4 → L), 7 ≤ N →
  IsCurveFunctionField k L → functionFieldGenus k L ≤ 1 → IsNonconstantTuple k a → ∑ i, a i ^ N = 0 → (IsOnOctic fun i => a i ^ N) →
    N = 8 ∧ ∀ i j, i ≠ j → Transcendental k (a i / a j)

def BirationalCondition_2 : Prop := PlaneOcticParametrization → OcticParamBirational → AtTopPullCondition → CharZeroGenusCondition

def SubMatrixLowRelEqCases : Prop := ∀ (k L : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field L] [Algebra k L] (a : Fin 4 → L),
  (BoxCondition_2 fun i => algebraMap L (AlgebraicClosure L) (a i ^ 8)) →
    ∃ (j : Fin 3) (δ β γ : k), δ ^ 2 = -2 ∧ β ^ 8 = 4 ∧ γ ^ 8 = 4 ∧ IsOnQuadricPair δ β γ (a ∘ pairSwap j)

def ConeCondition_12 : Prop := ∀ (k L : Type) [Field k] [Field L] [Algebra k L] (ζ η : k) (a : Fin 4 → L),
  IsNonconstantTuple k a → IsOnPairedLine ζ η a → homogeneousZeroLocus k a = {x | IsOnPairedLine ζ η x}

def CharZeroIsAlgClosedCondition_71 : Prop := ∀ (k L : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field L] [Algebra k L] (δ β γ : k)
  (a : Fin 4 → L), δ ^ 2 = -2 → β ^ 8 = 4 → γ ^ 8 = 4 → IsNonconstantTuple k a → IsOnQuadricPair δ β γ a →
    homogeneousZeroLocus k a = {x | IsOnQuadricPair δ β γ x}

def CharZeroIsAlgClosedCondition_87 : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (δ β γ : k), δ ^ 2 = -2 → β ^ 8 = 4 →
  γ ^ 8 = 4 → ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (a : Fin 4 → L), IsCurveFunctionField k L ∧ functionFieldGenus k L = 1 ∧
    IsNonconstantTuple k a ∧ IsOnQuadricPair δ β γ a ∧ ∑ i, a i ^ 8 = 0

def ArithmeticPlaneOcticCondition_7 : Prop := CharZeroTrdegCondition → UniformlyEncardCondition → CharZeroIsAlgClosedCondition_87

def ArithmeticCondition_168 : Prop := UnivGcdCondition_9 → CharZeroGenusCondition → CharZeroIsAlgClosedCondition_78 → SubMatrixLowRelEqCases → ConeCondition_12 → CharZeroIsAlgClosedCondition_71 → CharZeroIsAlgClosedCondition_87 → LowGenusFermatClassification

end Arithmetic.PlaneOctic
