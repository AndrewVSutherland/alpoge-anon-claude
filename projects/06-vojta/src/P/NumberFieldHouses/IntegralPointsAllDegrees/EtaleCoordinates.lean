import P.NumberFieldHouses.IntegralPointsAllDegrees.Sized

noncomputable section
namespace Arithmetic.IntegralPoints
open NumberField Polynomial IntermediateField Module

abbrev AlgImpl := AlgebraicClosure ℚ
def ht {F : Type} [Field F] [NumberField F] (x : F) : ℝ := Height.logHeight₁ x / finrank ℚ F

def MatrixMvPolynomialCondition_2 : Prop := ∀ (E : Type) [Field E] [NumberField E] (i : E →+* AlgImpl) (ι κ : Type) [Fintype κ]
  (A : ι → κ → 𝓞 E) (b : κ → 𝓞 E) (l : ℝ), 0 ≤ l → (∀ p q, Real.log (max 1 (house (A p q : E))) ≤ l) →
    ∀ v : κ → AlgImpl, (∀ p, ∑ q, i (A p q) * v q = 0) → ∑ q, i (b q) * v q ≠ 0 →
    ∃ w : κ → 𝓞 E, (∀ p, ∑ q, A p q * w q = 0) ∧ ∑ q, b q * w q ≠ 0 ∧
      ∀ q, Real.log (max 1 (house (w q : E))) ≤ Fintype.card κ * (l + Fintype.card κ)

def MvPolynomialEvalCondition_37 (f : MvPolynomial (Fin 2) ℤ) (z : Fin 2 → ℤ) (k : ℕ) : Prop := (∀ j, |z j| ≤ 2 ^ k) ∨
  ({w : Fin 2 → ℤ | MvPolynomial.eval w f = 0 ∧ ∀ j, (w j).sign = (z j).sign}.Infinite ∧
    ∃ w : Fin 2 → ℤ, MvPolynomial.eval w f = 0 ∧ ∀ j, (w j).sign = (z j).sign ∧ |w j| ≤ 2 ^ 2 ^ k)

structure TranscendentalSubfieldCondition (f : MvPolynomial (Fin 2) ℤ) {E : Type} [Field E] [NumberField E] (i : E →+* AlgImpl) (δ e L : ℕ)
    (A : Fin 2 → E[X]) : Prop where
  deg : ∀ j, (A j).natDegree ≤ δ
  small : ∀ j k, ht ((A j).coeff k) ≤ L
  root : MvPolynomial.aeval (fun j => algebraMap AlgImpl[X] (RatFunc AlgImpl) ((A j).map i) / RatFunc.X ^ e) f = 0
  proper : IntermediateField.adjoin AlgImpl
    (Set.range fun j => algebraMap AlgImpl[X] (RatFunc AlgImpl) ((A j).map i) / RatFunc.X ^ e) = ⊤
  high : ∃ j, e < (A j).natDegree
  low : e = 0 ∨ ∃ j, (A j).coeff 0 ≠ 0

def AlgEvalCondition {E : Type} [Field E] (i : E →+* AlgImpl) (e : ℕ) (A : Fin 2 → E[X]) (z : Fin 2 → ℤ) : Prop :=
  ∃! u : AlgImpl, (e = 0 ∨ u ≠ 0) ∧ ∀ j, (z j : AlgImpl) * u ^ e = ((A j).map i).eval u

def FinrankNatDegreeCondition {E : Type} [Field E] [NumberField E] (e : ℕ) (A : Fin 2 → E[X]) : Prop :=
  finrank ℚ E = 2 ∧ 0 < e ∧ ∃ (σ : E ≃ₐ[ℚ] E) (ν : ℚ), σ ≠ 1 ∧ ν ≠ 0 ∧ ∀ j, (A j).natDegree ≤ 2 * e ∧
    ∀ k ≤ 2 * e, (A j).coeff (2 * e - k) * (ν : E) ^ e = σ ((A j).coeff k) * (ν : E) ^ k

def MonomialOrderBasisCondition : Prop := ∀ (δ H : ℕ) (f : MvPolynomial (Fin 2) ℤ) (z : Fin 2 → ℤ), SizedImpl f δ H → f ≠ 0 →
  MvPolynomial.eval z f = 0 → ∃ f₁, f₁ ∣ f ∧ Irreducible (MvPolynomial.map (Int.castRingHom ℚ) f₁) ∧
    SizedImpl f₁ δ (H + 10 * (δ + 1) ^ 2) ∧ MvPolynomial.eval z f₁ = 0

def PermEquivPermPhaseData : Prop := ∀ (f : MvPolynomial (Fin 2) ℤ) (z : Fin 2 → ℤ),
  Irreducible (MvPolynomial.map (Int.castRingHom ℚ) f) → ¬ Irreducible (MvPolynomial.map (Int.castRingHom AlgImpl) f) →
    MvPolynomial.eval z f = 0 → ∀ j, MvPolynomial.eval z (MvPolynomial.pderiv j f) = 0

def MvPolynomialSizedCondition_6 : Prop := ∀ (δ H : ℕ) (f : MvPolynomial (Fin 2) ℤ) (z : Fin 2 → ℤ), SizedImpl f δ H →
  Irreducible (MvPolynomial.map (Int.castRingHom ℚ) f) → MvPolynomial.eval z f = 0 →
    (∀ j, MvPolynomial.eval z (MvPolynomial.pderiv j f) = 0) → ∀ j, |z j| ≤ 2 ^ ((δ + 2) ^ 20 * (H + 1))

def ValuationConditionCondition (A B Q : AlgImpl[X]) : Set (Option AlgImpl) := {r | ∃ P ∈ [A, B], P ≠ 0 ∧
  match r with
  | none => Q.natDegree < P.natDegree
  | some c => P.rootMultiplicity c < Q.rootMultiplicity c}

def NumberFieldAlgCondition_2 (f : MvPolynomial (Fin 2) ℤ) (δ L : ℕ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (i : E →+* AlgImpl) (A B Q : E[X]), Q ≠ 0 ∧
    (∀ P ∈ [A, B, Q], P.natDegree ≤ δ ∧ ∀ k, ht (P.coeff k) ≤ L) ∧
    (ValuationConditionCondition (A.map i) (B.map i) (Q.map i)).encard ≤ 2 ∧
    let r := fun P : E[X] => algebraMap AlgImpl[X] (RatFunc AlgImpl) (P.map i) / algebraMap AlgImpl[X] (RatFunc AlgImpl) (Q.map i)
    MvPolynomial.aeval ![r A, r B] f = 0 ∧ IntermediateField.adjoin AlgImpl {r A, r B} = ⊤

def ValuationConditionCondition_9 : Prop := ∀ (δ L : ℕ) (f : MvPolynomial (Fin 2) ℤ), NumberFieldAlgCondition_2 f δ L →
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (i : E →+* AlgImpl) (e : ℕ) (A : Fin 2 → E[X]),
      TranscendentalSubfieldCondition f i δ e ((δ + 2) ^ 20 * (L + 1)) A

def MvPolynomialNumberFieldCondition_13 : Prop := ∀ (δ e L : ℕ) (f : MvPolynomial (Fin 2) ℤ) (E : Type) [Field E] [NumberField E]
  (i : E →+* AlgImpl) (A : Fin 2 → E[X]) (z : Fin 2 → ℤ), Irreducible (MvPolynomial.map (Int.castRingHom AlgImpl) f) →
    TranscendentalSubfieldCondition f i δ e L A → MvPolynomial.eval z f = 0 → (∃ j, MvPolynomial.eval z (MvPolynomial.pderiv j f) ≠ 0) →
    AlgEvalCondition i e A z

def MvPolynomialNumberFieldCondition_11 : Prop := ∀ (δ e L L' : ℕ) (f : MvPolynomial (Fin 2) ℤ) (E : Type) [Field E] [NumberField E]
  (i i' : E →+* AlgImpl) (A A' : Fin 2 → E[X]), Irreducible (MvPolynomial.map (Int.castRingHom AlgImpl) f) →
    TranscendentalSubfieldCondition f i δ e L A → TranscendentalSubfieldCondition f i' δ e L' A' → ∃ α β : AlgImpl, α ≠ 0 ∧ (e ≠ 0 → β = 0) ∧
      ((∀ j, C (α ^ e) * (A' j).map i' = ((A j).map i).comp (C α * X + C β)) ∨
        (e ≠ 0 ∧ ∀ j, (A j).natDegree ≤ 2 * e ∧ (A' j).natDegree ≤ 2 * e ∧
          ∀ k ≤ 2 * e, i' ((A' j).coeff (2 * e - k)) * α ^ e = i ((A j).coeff k) * α ^ k))

def PrimeCharPCondition : Prop := ∀ (δ e L : ℕ) (f : MvPolynomial (Fin 2) ℤ) (E : Type) [Field E] [NumberField E]
  (i : E →+* AlgImpl) (A : Fin 2 → E[X]), Irreducible (MvPolynomial.map (Int.castRingHom AlgImpl) f) → TranscendentalSubfieldCondition f i δ e L A →
    (∃ A' : Fin 2 → ℚ[X], TranscendentalSubfieldCondition f (algebraMap ℚ AlgImpl) δ e ((δ + 2) ^ 20 * (L + 1)) A') ∨
    ∃ (E' : Type) (_ : Field E') (_ : NumberField E') (i' : E' →+* AlgImpl) (A' : Fin 2 → E'[X]),
      TranscendentalSubfieldCondition f i' δ e ((δ + 2) ^ 20 * (L + 1)) A' ∧ FinrankNatDegreeCondition e A'
def AbcRelativeFixedDegreeCondition : Prop := MvPolynomialNumberFieldCondition_11 → PrimeCharPCondition

def MvPolynomialAlgebraMapCondition_3 : Prop := ∀ (δ L : ℕ) (f : MvPolynomial (Fin 2) ℤ) (A : Fin 2 → ℚ[X]) (z : Fin 2 → ℤ),
  TranscendentalSubfieldCondition f (algebraMap ℚ AlgImpl) δ 0 L A → AlgEvalCondition (algebraMap ℚ AlgImpl) 0 A z → MvPolynomialEvalCondition_37 f z ((δ + 2) ^ 30 * (L + 1))

def MvPolynomialAlgebraMapCondition_2 : Prop := ∀ (δ e L : ℕ) (f : MvPolynomial (Fin 2) ℤ) (A : Fin 2 → ℚ[X]) (z : Fin 2 → ℤ), 0 < e →
  TranscendentalSubfieldCondition f (algebraMap ℚ AlgImpl) δ e L A → AlgEvalCondition (algebraMap ℚ AlgImpl) e A z →
    ∀ j, |z j| ≤ 2 ^ ((δ + 2) ^ 30 * (L + 1))

def EtaleCoordinates_2 (f : MvPolynomial (Fin 2) ℤ) (z : Fin 2 → ℤ) (δ k : ℕ) : Prop :=
  ∃ (D : ℤ) (M : ℕ) (c : Fin 2 → ℕ → ℤ√D) (u : ℤ√D), ¬ IsSquare D ∧ |D| ≤ 2 ^ k ∧ 0 < M ∧ M ≤ 2 ^ k ∧ u.norm ≠ 0 ∧
    |u.norm| ≤ 2 ^ k ∧ (∀ j r, |(c j r).re| ≤ 2 ^ k ∧ |(c j r).im| ≤ 2 ^ k) ∧ (∃ j r, 0 < r ∧ r ≤ δ ∧ c j r ≠ 0) ∧
    (∀ j, M * z j = (∑ r ∈ Finset.range (δ + 1), c j r * u ^ r).re) ∧
    ∀ (u' : ℤ√D) (w : Fin 2 → ℤ), u'.norm = u.norm →
      (∀ j, M * w j = (∑ r ∈ Finset.range (δ + 1), c j r * u' ^ r).re) → MvPolynomial.eval w f = 0

def MvPolynomialNumberFieldCondition_8 : Prop := ∀ (δ e L : ℕ) (f : MvPolynomial (Fin 2) ℤ) (E : Type) [Field E] [NumberField E]
  (i : E →+* AlgImpl) (A : Fin 2 → E[X]) (z : Fin 2 → ℤ), TranscendentalSubfieldCondition f i δ e L A → FinrankNatDegreeCondition e A → AlgEvalCondition i e A z →
    EtaleCoordinates_2 f z δ ((δ + 2) ^ 20 * (L + 1))

def IsSquareCondition_6 : Prop := ∀ D : ℕ, ¬ IsSquare D → ∃ a b : ℕ, 0 < b ∧ a ^ 2 = D * b ^ 2 + 1 ∧ a ≤ 2 ^ (1000 * D ^ 5)

def MvPolynomialEtaleCoordinates : Prop := ∀ (δ k : ℕ) (f : MvPolynomial (Fin 2) ℤ) (z : Fin 2 → ℤ), EtaleCoordinates_2 f z δ k →
  MvPolynomialEvalCondition_37 f z ((δ + 2) ^ 10 * (k + 1))
def ArithmeticIntegralPointsCondition_7 : Prop := IsSquareCondition_6 → MvPolynomialEtaleCoordinates

def SubmoduleCondition_12 : Prop := ∀ (δ H : ℕ) (f : MvPolynomial (Fin 2) ℤ) (z : Fin 2 → ℤ), SizedImpl f δ H →
  MvPolynomial.eval z f = 0 → MvPolynomialEvalCondition_37 f z (indicatorIdentity_2 δ H)
def MvPolynomialSizedCondition_7 : Prop := ∀ (δ H : ℕ) (f : MvPolynomial (Fin 2) ℤ), SizedImpl f δ H →
  Irreducible (MvPolynomial.map (Int.castRingHom AlgImpl) f) →
    (∀ z : Fin 2 → ℤ, MvPolynomial.eval z f = 0 → ∀ j, |z j| ≤ 2 ^ ((15 * (δ + 1)) ^ (45 * 10 ^ 15) * (H + 1))) ∨
    (∃ a b : ℤ, a ≠ 0 ∧ f = MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b) ∨
    NumberFieldAlgCondition_2 f δ ((δ + 2) ^ 200 * (H + 1))
def LiftBoundConditionCondition : Prop := MvPolynomialSizedCondition_7 → MonomialOrderBasisCondition → PermEquivPermPhaseData → MvPolynomialSizedCondition_6 → ValuationConditionCondition_9 → MvPolynomialNumberFieldCondition_13 → PrimeCharPCondition →
  MvPolynomialAlgebraMapCondition_3 → MvPolynomialAlgebraMapCondition_2 → MvPolynomialNumberFieldCondition_8 → MvPolynomialEtaleCoordinates → SubmoduleCondition_12
def CharZeroValuationSubringCondition_6 : Prop := SubmoduleCondition_12 → MvPolynomialSizedCondition_2 ∧ MvPolynomialSizedCondition_3
def ArithmeticIntegralPointsCondition_4 : Prop := MvPolynomialSizedCondition_3 → ComputablePredTopCondition

end Arithmetic.IntegralPoints
