import P.EffectiveVojtaInequality.SizeCalculusRules.Count
import P.EffectiveVojtaInequality.FunctionFieldDerivations.ArithmeticCondition

noncomputable section

namespace Arithmetic.MilnorWood.TupleHeightInequality
open MvPolynomial Arithmetic.V.EffectiveForm

section
variable {K : Type} [Field K] [CharZero K] {n : ℕ}

def IsDivisorialImpl (n : ℕ) (O : ValuationSubring K) : Prop :=
  (∀ a : ℚ, algebraMap ℚ K a ∈ O) ∧ O ≠ ⊤ ∧ ∃ z : Fin (n - 1) → K, (∀ i, z i ∈ O) ∧
    ∀ P : MvPolynomial (Fin (n - 1)) ℚ, P ≠ 0 → O.valuation (aeval z P) = 1

def arithmeticEqMvPolynomial (δ : Fin n → Derivation ℚ K K) (u : Fin n → K) : K := (Matrix.of fun i j => δ j (u i)).det

def ArithmeticCondition_2 {ι : Type} (O : ValuationSubring K) (t : ι → K) : Prop := (∀ q : ℚ, (q : K) ∈ O) ∧ ∀ j, t j ∈ O

def ValuationStrictCondition (O : ValuationSubring K) (strict : Prop) (D : Derivation ℚ K K) (g : K) : Prop :=
  O.valuation (D g / g) ≤ 1 ∧ (strict → O.valuation g = 1 → O.valuation (D g / g) < 1)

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
  IsDivisorialImpl n O' ∧ (∀ j, ∀ x ∈ O', D j x ∈ O') ∧
    ∀ x, AlgOfSize g z x → (x ∈ O → x ∈ O') ∧ (O.valuation x < 1 → O'.valuation x < 1)
end

def CharZeroValuationSubringCondition_8 : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n h : ℕ) (z : Fin n → K)
  (c : MvPolynomial (Fin n) ℤ), ArithmeticCondition_2 O z → c ≠ 0 → Bounded h c → O.valuation (aeval z c) < 1 →
    ∃ (p : MvPolynomial (Fin n) ℤ) (i : Fin n), Bounded (h * h + h) p ∧ i ∈ c.vars ∧ O.valuation (aeval z p) < 1 ∧
      O.valuation (aeval z (pderiv i p)) = 1

def CharZeroValuationSubringCondition_12 : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (i : Fin n), z i ≠ 0 → ArithmeticCondition_46 O z i → IsDivisorialImpl n O

def CharZeroValuationSubringCondition_10 : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (i : Fin n), IsTranscendenceBasis ℚ z → ArithmeticCondition_11 D z → ArithmeticCondition_46 O z i → ∀ x,
    ValuationStrictCondition O True (z i • D i) x ∧ ∀ j, j ≠ i → ValuationStrictCondition O False (D j) x

def IntermediateFieldAdjoinCondition_5 : Prop := ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n → K) (y : K)
  (W : Polynomial (MvPolynomial (Fin n) ℤ)), AlgebraicIndependent ℚ z → MonicSubalgebraMetricCondition z y W → ∀ b,
    IsIntegral (ring z) b → subalgebraMetric z y W.derivative * b ∈ Algebra.adjoin ℚ (insert y (Set.range z))

def EtaleCoordinatesAlgOfSizeCondition : Prop := ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (d : Fin n → Derivation ℚ K K) (u : Fin n → K),
  (ArithmeticCondition_11 d u → ∀ i x, arithmeticEqMvPolynomial d (Function.update u i x) = d i x) ∧ (arithmeticEqMvPolynomial d u ≠ 0 → AlgebraicIndependent ℚ u ∧
    ∃ D : Fin n → Derivation ℚ K K, ArithmeticCondition_11 D u ∧ ∀ u', arithmeticEqMvPolynomial d u' = arithmeticEqMvPolynomial D u' * arithmeticEqMvPolynomial d u)

def CharZeroMvPolynomialCondition_5 : Prop := ∀ (ι F : Type) [Fintype ι] [Field F] [CharZero F] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
  (x : ι → F), AevalPderivCondition T ρ x → ∃ (K : Type) (_ : Field K) (_ : CharZero K) (w : ι → K), gen w = ⊤ ∧ Specialises w x ∧
    (∀ i ∉ T, aeval w (ρ i) = 0) ∧ AlgebraicIndependent ℚ fun t : T => w t

def MvPolynomialSpecialisesCondition : Prop := ∀ (ι K F : Type) [Fintype ι] [Field K] [Field F] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
  (w : ι → K) (x : ι → F), Specialises w x → (∀ i ∉ T, aeval w (ρ i) = 0) → AevalPderivCondition T ρ x → AevalPderivCondition T ρ w

variable (G : ℕ → ℕ)

def CharZeroAlgebraicIndependent : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ), Fintype.card E.τ ≤ g →
  {f | AlgOfSize g E.y f}.Finite ∧ {f | AlgOfSize g E.y f}.ncard ≤ G g

def AppSubMatrixDistribSMulData : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (n : ℕ) (z z' : Fin n → K), IndexMatrixCondition g z →
  AlgebraicIndependent ℚ z' → (∀ l, AlgOfSize g z (z' l)) → IndexMatrixCondition (G g) z' ∧ ∀ h ≥ g, ∀ x,
    (AlgOfSize h z x → AlgOfSize (G h) z' x) ∧ (AlgOfSize h z' x → AlgOfSize (G h) z x)

def IsHomogeneousGenCondition_2 : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n → K), IndexMatrixCondition g z →
  ∃ y W, MonicSubalgebraMetricCondition z y W ∧ NatDegreeBoundedDegreeCondition (G g) W ∧ AlgOfSize (G g) z y

def DerivationIntermediateFieldCondition : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (c : K), IndexMatrixCondition g z → ArithmeticCondition_11 D z → ArithmeticCondition_2 O z → c ≠ 0 → AlgOfSize g z c →
  O.valuation c < 1 → (∀ x ∈ O, AlgOfSize (G g) z x → ∀ j, D j x ∈ O) → ∃ O', IsDivisorialAlgOfSizeCondition g z D O O'

end Arithmetic.MilnorWood.TupleHeightInequality
