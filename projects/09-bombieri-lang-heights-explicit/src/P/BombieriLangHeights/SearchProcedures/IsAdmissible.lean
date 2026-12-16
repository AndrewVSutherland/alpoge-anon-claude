import P.BombieriLangHeights.SearchProcedures.AvoidsCenters
import P.ArithmeticHyperbolicity.ModelsAndBlowups.Dominates

noncomputable section

namespace Arithmetic.SearchHeights

open MvPolynomial NumberField Module Height AbcStatement V.SchemeSetting V.EffectiveForm

def matrixDependent {K : Type} [Field K] [CharZero K] {n : ℕ} (δ : Fin n → Derivation ℚ K K) (z : Fin n → K) : K :=
  (Matrix.of fun i j => δ j (z i)).det

def CharZeroIntermediateFieldCondition (K : Type) [Field K] [CharZero K] : Prop := ∀ (n : ℕ) (δ : Basis (Fin n) K (Derivation ℚ K K)), 0 < n →
  ∃ (m : ℕ) (f : Fin (n + 1) → K), (AlgebraicIndependent ℚ fun i : Fin n => f i.succ / f 0) ∧
    ∀ i (O : ValuationSubring K), (∀ q : ℚ, (q : K) ∈ O) →
      f i ∈ Submodule.span O {w | ∃ z : Fin m → Fin n → O, w = ∏ e, matrixDependent δ fun a => z e a}

def intermediateFieldRatFunc (N : ℕ) (x : ℕ → ℂ) : IntermediateField ℚ ℂ := .adjoin ℚ (x '' Set.Iio N)

def SubmoduleCondition (c : ℕ → ℕ) (N : ℕ) (x : ℕ → ℂ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (i : F →+* ℂ) (y : Fin N → F),
  (∀ j, i (y j) = x j) → logHeight (Fin.cons 1 y : Fin (N + 1) → F) ≤ c (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def ComputableConditionCondition : Prop := ∃ c : ℕ → ℕ → ℕ, Computable₂ c ∧ ∃ P : (ℕ × List SearchProcedure) × ℕ → Prop, REPred P ∧ ∀ N E,
  (∀ s, P ((N, E), s) → ∀ x, ArithmeticSearchHeightsCondition E x → SubmoduleCondition (c s) N x) ∧
    ((∀ x, ArithmeticSearchHeightsCondition E x → CharZeroIntermediateFieldCondition (intermediateFieldRatFunc N x)) → ∃ s, P ((N, E), s))

def PairAlgebraicIndependentCondition_6 (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K),
  P.M + P.r ≤ g → AlgebraicIndependent ℚ (P.x ∘ T) → (∀ b, AlgOfSize g (P.x ∘ T) (P.x b)) → (∀ j, Bounded g (P.g j)) →
  m + (P.n + 1) ≤ g → (∀ i, QuotOfSize g P.x (f i / P.matrixDet (P.x ∘ T) ^ m)) → (∃ j, P.g j = 1) →
  (∀ i, P.AevalConditionMatrixDetCondition m 0 (f i)) → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises P.x y → Exceptional (G g) (y ∘ T) ∨
      logHeight y / finrank ℚ F ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

abbrev SpacePtsConditionCondition : Type := SearchProcedure × List SearchProcedure × List SearchProcedure × ℕ × List (SearchProcedure × SearchProcedure) × List SearchProcedure ×
  List (List (ℕ × List (SearchProcedure × List (List ℕ))))

def CharZeroValuationSubringCondition_2 (Q : SearchProcedure) (a : ℂ) (t : ℕ → ℂ) : Prop := Q.val (logGtRec a t) = 0 ∧ (Q.tendstoBound 0).val (logGtRec a t) ≠ 0

namespace SpacePtsConditionCondition

variable (c : SpacePtsConditionCondition) (N : ℕ) (T : List ℕ) (η : ℕ → ℂ)

def coordImpl (j : ℕ) : ℂ := (c.2.1.getD j []).val (logGtRec (1 / c.1.val (comapEqValuation T η)) (comapEqValuation (List.range N) η))

def valuationIdentity_5 (l j : ℕ) : ℂ := 0 - ((c.2.2.1.getD j []).tendstoBound (l + 1)).val (logGtRec (c.coordImpl N T η j) (comapEqValuation T η)) /
  ((c.2.2.1.getD j []).tendstoBound 0).val (logGtRec (c.coordImpl N T η j) (comapEqValuation T η))

def natDegreeIdentity (i : ℕ) : ℂ :=
  (c.2.2.2.2.1.getD i ([], [])).1.val (c.coordImpl N T η) / (c.2.2.2.2.1.getD i ([], [])).2.val (c.coordImpl N T η)

def adjugateEqPerm (b : ℕ) (I : List ℕ) : ℂ := (Matrix.of fun a l : Fin T.length =>
  (c.valuationIdentity_5 N T η l (I.getD a 0) * c.coordImpl N T η b - c.coordImpl N T η (I.getD a 0) * c.valuationIdentity_5 N T η l b) /
    c.coordImpl N T η b ^ 2).det

def IsAdmissibleImpl : Prop := c.1.val (comapEqValuation T η) ≠ 0 ∧ c.coordImpl N T η 0 = 1 ∧ c.2.2.1.length = c.2.1.length ∧
  (∀ j < c.2.1.length, c.coordImpl N T η j ≠ 0 ∧ CharZeroValuationSubringCondition_2 (c.2.2.1.getD j []) (c.coordImpl N T η j) (comapEqValuation T η)) ∧
  (∀ i < N, η i = 0 ∨ ∃ j < c.2.1.length, η i = c.coordImpl N T η j) ∧
  (∀ l < T.length, CharZeroValuationSubringCondition_2 (c.2.2.2.2.2.1.getD l []) (comapEqValuation T η l)
    (comapEqValuation (List.range T.length) fun i => c.natDegreeIdentity N T η (i + 1) / c.natDegreeIdentity N T η 0)) ∧
  ∀ i < T.length + 1, ∀ b < c.2.1.length, let e := (c.2.2.2.2.2.2.getD i []).getD b (0, [])
    (e.1 + 1) * c.natDegreeIdentity N T η i = (e.2.map fun u => u.1.val (fun j => c.coordImpl N T η j / c.coordImpl N T η b) *
      ((List.range c.2.2.2.1).map fun k => c.adjugateEqPerm N T η b (u.2.getD k [])).prod).sum

end SpacePtsConditionCondition

def BelowInProof (N : ℕ) (η x : ℕ → ℂ) : Prop := Specialises (fun i : Fin N => η i) fun i => x i

def SubringMulVecCondition (s : ℕ) (T : List ℕ) (x : ℕ → ℂ) : Prop := Exceptional s fun l : Fin T.length => x (T.get l)

def InrInlCarrier (s N r : ℕ) (x : ℕ → ℂ) : Prop := ∀ T : List ℕ, T.length = r → (∀ i ∈ T, i < N) → SubringMulVecCondition s T x

def LamCountableCondition (N : ℕ) (T : List ℕ) (Q : List SearchProcedure) (x : ℕ → ℂ) : Prop :=
  ∀ i < N, i ∈ T ∨ CharZeroValuationSubringCondition_2 (Q.getD i []) (x i) (comapEqValuation T x)

def IsAdmissibleSearchProcedureCondition : Prop := (MvPolynomialIdealCondition_2 fun (a : (ℕ × List ℕ) × SpacePtsConditionCondition) η => a.2.IsAdmissibleImpl a.1.1 a.1.2 η) ∧
  MvPolynomialIdealCondition_2 fun (a : (ℕ × List ℕ) × List SearchProcedure) η => LamCountableCondition a.1.1 a.1.2 a.2 η

def ComputableFilterConditionCondition : Prop := ∃ σ : List ℕ × SpacePtsConditionCondition → ℕ, Computable σ ∧ ∀ G : ℕ → ℕ, PairAlgebraicIndependentCondition_6 G → ∀ N T c η x s,
  (∀ i ∈ T, i < N) → FilterCondition T η → SpacePtsConditionCondition.IsAdmissibleImpl c N T η → BelowInProof N η x → σ (T, c) ≤ s →
    SubringMulVecCondition (G s + s) T x ∨ SubmoduleCondition (fun d => d * G (s + d)) N x

def ModelIdealCondition_10 : Prop := ∀ (K : Type) [Field K] [CharZero K] (n N : ℕ) (δ : Basis (Fin n) K (Derivation ℚ K K))
  (η : Fin N → K), 0 < n → IntermediateField.adjoin ℚ (Set.range η) = ⊤ → CharZeroIntermediateFieldCondition K →
    ∃ (M m : ℕ) (x : Fin (M + 1) → K) (f : Fin (n + 1) → K), x 0 = 1 ∧ (∀ b, x b ≠ 0) ∧ (∀ i, η i = 0 ∨ ∃ j, η i = x j) ∧
      (AlgebraicIndependent ℚ fun i : Fin n => f i.succ / f 0) ∧ ∀ i b,
        f i ∈ Submodule.span (Algebra.adjoin ℚ (Set.range fun j => x j / x b))
          (Set.range fun I : Fin m → Fin n → Fin (M + 1) => ∏ e, matrixDependent δ fun a => x (I e a) / x b)

def NumberFieldDimCondition : Prop := ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (t : Fin n → K), IsTranscendenceBasis ℚ t →
  (∃ δ : Basis (Fin n) K (Derivation ℚ K K), ∀ l a, δ l (t a) = if l = a then 1 else 0) ∧ ∀ a : K, ∃ Q : SearchProcedure,
    Q.val (logGtRec a ((List.ofFn t).getD · 0)) = 0 ∧ (Q.tendstoBound 0).val (logGtRec a ((List.ofFn t).getD · 0)) ≠ 0

def FilterConditionIsAdmissibleCondition : Prop := ∀ N T Q η, T ≠ [] → (∀ i ∈ T, i < N) → FilterCondition T η → LamCountableCondition N T Q η → CharZeroIntermediateFieldCondition (intermediateFieldRatFunc N η) →
  ∃ c : SpacePtsConditionCondition, c.IsAdmissibleImpl N T η

def NodupFilterConditionCondition : Prop := ∀ N T Q x, T.Nodup → (∀ i ∈ T, i < N) → LamCountableCondition N T Q x →
  ∃ η, FilterCondition T η ∧ LamCountableCondition N T Q η ∧ BelowInProof N η x

def ModelIsAdmissibleCondition : Prop := ∀ N T Q, (∀ i ∈ T, i < N) →
  (∃ Z : Finset (ℕ → ℂ), ∀ η, FilterCondition T η → LamCountableCondition N T Q η → ∃ ζ ∈ Z, BelowInProof N η ζ ∧ BelowInProof N ζ η) ∧
    ∀ η x, FilterCondition T x → LamCountableCondition N T Q η → BelowInProof N η x → ∃ σ : ℂ →+* ℂ, ∀ i < N, σ (η i) = x i

def ModelDominatesCondition : Prop := ∃ l : (ℕ × ℕ) × ℕ → List (List SearchProcedure), Computable l ∧ ∀ s N T x, (∀ i ∈ T, i < N) →
  InrInlCarrier s N (T.length + 1) x → SubringMulVecCondition (s * s + s + 1) T x ∨ T.Nodup ∧ ∃ Q ∈ l ((N, T.length), s), LamCountableCondition N T Q x

def SubmoduleConditionCondition_33 : Prop := ∀ s N x, InrInlCarrier s N 1 x → SubmoduleCondition (fun d => d * (N * (s + 1))) N x

def cardCharZero : Prop := ∃ P : ((ℕ × List SearchProcedure) × List ℕ × List SearchProcedure) × ℕ → Prop, REPred P ∧ ∀ N E T Q, (∀ i ∈ T, i < N) →
  (∀ s, P (((N, E), T, Q), s) → ∀ G : ℕ → ℕ, PairAlgebraicIndependentCondition_6 G → T.Nodup → ∀ x, ArithmeticSearchHeightsCondition E x → LamCountableCondition N T Q x →
    SubringMulVecCondition (G s + s) T x ∨ SubmoduleCondition (fun d => d * G (s + d)) N x) ∧
  (T ≠ [] → (∀ x, ArithmeticSearchHeightsCondition E x → CharZeroIntermediateFieldCondition (intermediateFieldRatFunc N x)) → ∃ s₀, ∀ s, s₀ ≤ s → P (((N, E), T, Q), s))

def NumberFieldCharZeroCondition_6 : Prop := (∀ (k K : Type) [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K] (n : ℕ),
    HasTrdeg k K n → (0 < n → HasTrdegPluriFormCondition k K n) → CharZeroIntermediateFieldCondition K) ∧
  ∀ (K L : Type) [Field K] [CharZero K] [Field L] [CharZero L], K ≃+* L → CharZeroIntermediateFieldCondition K → CharZeroIntermediateFieldCondition L

def IntermediateFieldNumberField_2 : Prop := ∀ (k : IntermediateField ℚ ℂ) [NumberField k] (N : ℕ) (S Δ : Set (Fin N → ℂ))
  (y : Fin N → ℂ) (b : Fin N) (e : ℕ) (h : MvPolynomial (Fin N) k), Hyperbolic.HyperbolicModulo S Δ → y b = 1 →
  (∀ x : Fin N → ℂ, x ≠ 0 → (∀ a (f : MvPolynomial (Fin N) k), f.IsHomogeneous a → aeval y f = 0 → aeval x f = 0) →
    x ∈ S) → h.IsHomogeneous e → (∀ x ∈ Δ, aeval x h = 0) → aeval y h ≠ 0 →
      CharZeroIntermediateFieldCondition (IntermediateField.adjoin k (Set.range y))

def GetDCondition_4 : Prop := PrimcodableComputableVarREPredData → PrimcodableComputablePureREPredData → PrimcodableComputableVarREPredData_2 → IsAdmissibleSearchProcedureCondition

def GetDCondition : Prop := SearchProcedureMvPolynomialCondition → MvPolynomialBoundedDegreeCondition → PrimcodableComputableVarREPredData → PairMatrixCondition → NumberFieldDimCondition → ComputableFilterConditionCondition

def PrimeArithmeticCondition : Prop := NumberFieldCharZeroCondition_2 → PluriFormModelCondition → ModelIdealCondition_10

def LiftCondition_24 : Prop := SearchProcedureMvPolynomialCondition → CharZeroHasTrdegCondition_2 → NumberFieldDimCondition

def GetDCondition_3 : Prop := SearchProcedureMvPolynomialCondition → NumberFieldDimCondition → ModelIdealCondition_10 → FilterConditionIsAdmissibleCondition

def GetDCondition_2 : Prop := SearchProcedureMvPolynomialCondition → NodupFilterConditionCondition

def ModelConditionCondition_9 : Prop := SearchProcedureMvPolynomialCondition → ModelIsAdmissibleCondition

def BirationalLiftConditionCondition : Prop := SearchProcedureMvPolynomialCondition → MvPolynomialBoundedDegreeCondition → PrimcodableComputableVarREPredData → PrimcodableREPredComputableData → ModelDominatesCondition

def IntegralCondition_3 : Prop := SearchProcedureMvPolynomialCondition → MvPolynomialBoundedDegreeCondition → PrimcodableComputableVarREPredData → PrimcodableREPredComputableData → PrimcodableComputablePureREPredData → PrimcodableComputableVarREPredData_2 → AvoidsCenters →
  PrimcodableREPredCondition → IsAdmissibleSearchProcedureCondition → ComputableFilterConditionCondition → FilterConditionIsAdmissibleCondition → NodupFilterConditionCondition → ModelIsAdmissibleCondition → cardCharZero

def RothConditionUniformCondition : Prop := (∃ G, Computable G ∧ Monotone G ∧ PairAlgebraicIndependentCondition_6 G) → MvPolynomialBoundedDegreeCondition → PrimcodableREPredComputableData → ModelDominatesCondition →
  SubmoduleConditionCondition_33 → cardCharZero → ComputableConditionCondition

def GetDCondition_5 : Prop := NumberFieldCharZeroCondition_4 → CharZeroHasTrdegCondition_2 → NumberFieldCharZeroCondition_2 → NumberFieldCharZeroCondition_6

def HyperbolicCondition : Prop := Hyperbolic.ModelMvPolynomialCondition → NumberFieldCharZeroCondition_6 → IntermediateFieldNumberField_2

end Arithmetic.SearchHeights
