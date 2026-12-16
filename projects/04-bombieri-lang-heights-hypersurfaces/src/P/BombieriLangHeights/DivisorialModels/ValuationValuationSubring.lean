module
public import P.BombieriLangHeights.IdealSheafHeights.ArithmeticCondition

@[expose] public section

noncomputable section
namespace Arithmetic.DivisorialModels
open AbcStatement MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SchemeSetting Arithmetic.CompleteVarieties

section
variable {K : Type} [Field K] [CharZero K] {n : ℕ}

abbrev ring (z : Fin n → K) : Subalgebra ℚ K := Algebra.adjoin ℚ (Set.range z)

def ArithmeticCondition_11 (D : Fin n → Derivation ℚ K K) (z : Fin n → K) : Prop := ∀ i j, D i (z j) = if i = j then 1 else 0

def ValuationMvPolynomialCondition_3 (h : ℕ) (O : ValuationSubring K) (z : Fin n → K) (i : Fin n) : Prop :=
  ArithmeticCondition_2 O z ∧ O.valuation (z i) < 1 ∧
    ∀ c : MvPolynomial (Fin n) ℤ, Bounded h c → ¬ X i ∣ c → O.valuation (aeval z c) = 1

def ArithmeticCondition_46 (O : ValuationSubring K) (z : Fin n → K) (i : Fin n) : Prop := ∀ h, ValuationMvPolynomialCondition_3 h O z i

def subalgebraMetric (z : Fin n → K) (y : K) (W : Polynomial (MvPolynomial (Fin n) ℤ)) : K := W.eval₂ (aeval z).toRingHom y

def MonicSubalgebraMetricCondition (z : Fin n → K) (y : K) (W : Polynomial (MvPolynomial (Fin n) ℤ)) : Prop :=
  W.Monic ∧ subalgebraMetric z y W = 0 ∧ subalgebraMetric z y W.derivative ≠ 0 ∧ (gen fun o : Option (Fin n) => o.elim y z) = ⊤

def IndexMatrixCondition (g : ℕ) (z : Fin n → K) : Prop := AlgebraicIndependent ℚ z ∧ n ≤ g ∧
  ∃ s ≤ g, ∃ w : Fin s → K, (∀ l, AlgOfSize g z (w l)) ∧ gen w = ⊤

def IsDivisorialAlgOfSizeCondition (g : ℕ) (z : Fin n → K) (D : Fin n → Derivation ℚ K K) (O O' : ValuationSubring K) : Prop :=
  IsDivisorial ℚ n O' ∧ (∀ j, ∀ x ∈ O', D j x ∈ O') ∧
    ∀ x, AlgOfSize g z x → (x ∈ O → x ∈ O') ∧ (O.valuation x < 1 → O'.valuation x < 1)
end

def PairFilterLogUpdateCommData : Prop := ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n → K),
  (∀ g, IndexMatrixCondition g z → IsTranscendenceBasis ℚ z) ∧ (IsTranscendenceBasis ℚ z → ∀ x, ∃ h, AlgOfSize h z x)

def CharZeroValuationSubringCondition_8 : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n h : ℕ) (z : Fin n → K)
  (c : MvPolynomial (Fin n) ℤ), ArithmeticCondition_2 O z → c ≠ 0 → Bounded h c → O.valuation (aeval z c) < 1 →
    ∃ (p : MvPolynomial (Fin n) ℤ) (i : Fin n), Bounded (h * h + h) p ∧ i ∈ c.vars ∧ O.valuation (aeval z p) < 1 ∧
      O.valuation (aeval z (pderiv i p)) = 1

def CharZeroValuationSubringCondition_13 : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n h : ℕ) (z : Fin n → K)
  (i : Fin n) (a : K), AlgebraicIndependent ℚ z → ValuationMvPolynomialCondition_3 h O z i → AlgOfSize h z a → a ∈ O →
    ∃ b, IsIntegral (ring z) b ∧ IsIntegral (ring z) (b * a) ∧ O.valuation b = 1

def FiniteDimensionalSubalgebraCondition : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n h : ℕ) (z : Fin n → K)
  (i : Fin n) (a : K), AlgebraicIndependent ℚ z → ValuationMvPolynomialCondition_3 h O z i → AlgOfSize h z a → a ≠ 0 →
    (a ∈ O → z i ^ h / a ∈ O) ∧
      (O.valuation a < 1 → ∃ e c : ℕ, 0 < e ∧ 0 < c ∧ O.valuation a ^ e = O.valuation (z i) ^ c)

def CharZeroTrdegCondition_2 : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K) (i : Fin n),
  AlgebraicIndependent ℚ z → ArithmeticCondition_2 O z → O.valuation (z i) < 1 → ∃ O' : ValuationSubring K, ArithmeticCondition_46 O' z i ∧
    ∀ b, IsIntegral (ring z) b → O.valuation b = 1 → O'.valuation b = 1

def CharZeroValuationSubringCondition_12 : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (i : Fin n), z i ≠ 0 → ArithmeticCondition_46 O z i → IsDivisorial ℚ n O

def CharZeroValuationSubringCondition_10 : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (i : Fin n), IsTranscendenceBasis ℚ z → ArithmeticCondition_11 D z → ArithmeticCondition_46 O z i → ∀ x,
    SpaceAnalyticAtCondition.ValuationStrictCondition O True (z i • D i) x ∧ ∀ j, j ≠ i → SpaceAnalyticAtCondition.ValuationStrictCondition O False (D j) x

def IntermediateFieldAdjoinCondition_5 : Prop := ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n → K) (y : K)
  (W : Polynomial (MvPolynomial (Fin n) ℤ)), AlgebraicIndependent ℚ z → MonicSubalgebraMetricCondition z y W → ∀ b,
    IsIntegral (ring z) b → subalgebraMetric z y W.derivative * b ∈ Algebra.adjoin ℚ (insert y (Set.range z))

def RingAutAlgebraicNumbersCondition : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n N : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (i : Fin n) (y : K) (W : Polynomial (MvPolynomial (Fin n) ℤ)),
  IsTranscendenceBasis ℚ z → ArithmeticCondition_11 D z → ArithmeticCondition_46 O z i → MonicSubalgebraMetricCondition z y W →
  z i ^ N / subalgebraMetric z y W.derivative ∈ O → (∀ k ≤ N + 1, (D i)^[k] y ∈ O) → ∀ j, ∀ x ∈ O, D j x ∈ O

def CharZeroDerivationCondition_13 : Prop := ∀ (K : Type) [Field K] [CharZero K] (n g k : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (i : Fin n) (y : K) (W : Polynomial (MvPolynomial (Fin n) ℤ)), ArithmeticCondition_11 D z →
  MonicSubalgebraMetricCondition z y W → NatDegreeBoundedDegreeCondition g W →
    QuotOfSize (30 * (g + k + 1) ^ 3) (fun o : Option (Fin n) => o.elim y z) ((D i)^[k] y) ∧
      QuotOfSize (4 * g) (fun o : Option (Fin n) => o.elim y z) (subalgebraMetric z y W.derivative)

def EtaleCoordinatesAlgOfSizeCondition : Prop := ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (d : Fin n → Derivation ℚ K K) (u : Fin n → K),
  (ArithmeticCondition_11 d u → ∀ i x, arithmeticEqMvPolynomial d (Function.update u i x) = d i x) ∧ (arithmeticEqMvPolynomial d u ≠ 0 → AlgebraicIndependent ℚ u ∧
    ∃ D : Fin n → Derivation ℚ K K, ArithmeticCondition_11 D u ∧ ∀ u', arithmeticEqMvPolynomial d u' = arithmeticEqMvPolynomial D u' * arithmeticEqMvPolynomial d u)

variable (G : ℕ → ℕ)

def AppSubMatrixDistribSMulData : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (n : ℕ) (z z' : Fin n → K), IndexMatrixCondition g z →
  AlgebraicIndependent ℚ z' → (∀ l, AlgOfSize g z (z' l)) → IndexMatrixCondition (G g) z' ∧ ∀ h ≥ g, ∀ x,
    (AlgOfSize h z x → AlgOfSize (G h) z' x) ∧ (AlgOfSize h z' x → AlgOfSize (G h) z x)

def IsHomogeneousGenCondition_2 : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n → K), IndexMatrixCondition g z →
  ∃ y W, MonicSubalgebraMetricCondition z y W ∧ NatDegreeBoundedDegreeCondition (G g) W ∧ AlgOfSize (G g) z y

def CharZeroValuationSubringCondition_30 : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (i : Fin n), IndexMatrixCondition g z → ArithmeticCondition_11 D z → ArithmeticCondition_2 O z → O.valuation (z i) < 1 →
  (∀ x ∈ O, AlgOfSize (G g) z x → ∀ j, D j x ∈ O) → ∃ O', IsDivisorialAlgOfSizeCondition g z D O O'

def DerivationIntermediateFieldCondition : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (c : K), IndexMatrixCondition g z → ArithmeticCondition_11 D z → ArithmeticCondition_2 O z → c ≠ 0 → AlgOfSize g z c →
  O.valuation c < 1 → (∀ x ∈ O, AlgOfSize (G g) z x → ∀ j, D j x ∈ O) → ∃ O', IsDivisorialAlgOfSizeCondition g z D O O'

def LiftDualConditionCondition_8 : Prop := SpaceAnalyticAtCondition.CharZeroIsAlgClosedCondition_13 → SpaceAnalyticAtCondition.CharZeroDerivationCondition_2 → CharZeroValuationSubringCondition_10
def CountingFieldsCondition : Prop := PairFilterLogUpdateCommData → CharZeroValuationSubringCondition_13 → FiniteDimensionalSubalgebraCondition → CharZeroValuationSubringCondition_10 → IntermediateFieldAdjoinCondition_5 → RingAutAlgebraicNumbersCondition
def DerivationConditionCondition : Prop := PairFilterLogUpdateCommData → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → AppSubMatrixDistribSMulData G'
def ArithmeticCondition_10 : Prop := PairFilterLogUpdateCommData → DualCondition_2 → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → Field.SizedPolynomialCondition G →
  IsHomogeneousGenCondition_2 G'
def LiftCondition_39 : Prop := PairFilterLogUpdateCommData → CharZeroValuationSubringCondition_8 → CharZeroValuationSubringCondition_13 → FiniteDimensionalSubalgebraCondition → CharZeroTrdegCondition_2 → CharZeroValuationSubringCondition_12 → RingAutAlgebraicNumbersCondition →
  CharZeroDerivationCondition_13 → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → IsHomogeneousGenCondition_2 G → CharZeroValuationSubringCondition_30 G'
def ArithmeticAbelianHeightsCondition_19 : Prop := CharZeroValuationSubringCondition_8 → EtaleCoordinatesAlgOfSizeCondition → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → AppSubMatrixDistribSMulData G → CharZeroValuationSubringCondition_30 G →
  DerivationIntermediateFieldCondition G'

end Arithmetic.DivisorialModels
