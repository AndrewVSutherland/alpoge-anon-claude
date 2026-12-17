import P.TranscendenceValuations.CurvePlaces.Quantitative
import P.TranscendenceValuations.TranscendenceBasisExistence.GeneralPositionUniformBounds
import P.TranscendenceValuations.CurveOrbitPoints.Split
import P.TranscendenceValuations.MordellLangCurves.AddSubmonoidSquarefreeCondition
import P.TranscendenceValuations.MordellLangCurves.SumIdentity
import P.TranscendenceValuations.ProjectiveEndomorphisms.LengthSingletonLengthAppend

set_option autoImplicit false
noncomputable section
namespace submoduleInProof_65
open IntermediateField FunctionFieldHeights ValuationHeightToolkit UniformBounds GT Set NumberField Module Height
open Real (log posLog)
section uniformMordellCountSharpEqRoot
variable {k E F : Type} [Field k] [Field E] [Algebra k E] [Field F]
def ArithmeticCardConditionCarrier (v : PlaceImpl k E) (ζ : E) : Prop := v.valuationIdentity ζ < 0 ∧ ∀ v' : PlaceImpl k E, v' ≠ v → v'.WithTopCondition ζ 0
variable (k) in
def LtImpl (t ω : E) (d : ℕ) : Prop := ∀ v : PlaceImpl k E, v.WithTopCondition ω (d * min (v.valuationIdentity t) 0)
def lam (ζ : PlaceImpl k E → E) (p : E → F) (w : AbsoluteValue F ℝ) (v : PlaceImpl k E) : ℝ := posLog (w (p (ζ v))) / (-v.valuationIdentity (ζ v) : ℤ)
def matrixInProof_38 [NumberField F] (ζ : PlaceImpl k E → E) (p : E → F) (v : PlaceImpl k E) : ℝ := logHeight₁ (p (ζ v)) / (-v.valuationIdentity (ζ v) : ℤ)
open Classical in
def detLog {σ : Type} (j : E) (u : σ → E) (v : PlaceImpl k E) : ℤ := -v.valuationIdentity j - if ∃ i, v.valuationIdentity (u i) ≠ 0 then 1 else 0
def sumIdentityLog {B σ : Type} [NumberField F] (p : E → F) (j : B → E) (u : B → σ → E) (a : InfinitePlace F → B) (b : FinitePlace F → B) : ℝ :=
  sumIdentity_5 (fun w => log (idealEqLog w)) (p ∘ j) (fun β i => p (u β i)) a b
variable (k E)
def CondSuccCondition (q : ∀ (F : Type) [Field F], (E → F) → AbsoluteValue F ℝ → ℝ → ℝ → Prop) : Prop := ∃ (G : Finset E) (T : Finset k) (C : ℕ),
  ∀ (F : Type) [Field F] (p : E → F) (w : AbsoluteValue F ℝ), Pt ℤ G p → (IsNonarchimedean w ∨ w 2 = 2) →
    q F p w C (C * (posLog (w 2) + ∑ c ∈ T, posLog (w (p (algebraMap k E c)))))
def AtTopHQCondition (q : ∀ (F : Type) [Field F] [NumberField F], (E → F) → ℝ → Prop) : Prop := ∃ (G : Finset E) (T : Finset k) (C : ℕ),
  ∀ (F : Type) [Field F] [NumberField F] (p : E → F), Pt ℤ G p → q F p (C * (finrank ℚ F + ∑ c ∈ T, logHeight₁ (p (algebraMap k E c))))
end uniformMordellCountSharpEqRoot
def MvPolynomialSubringCondition_3 (q : ∀ (k E : Type) [Field k] [Field E] [Algebra k E], Prop) : Prop :=
  ∀ (k E : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field E] [Algebra k E] [IrreducibleSubmoduleCondition k E], q k E
def SubalgebraEndCondition (q : ∀ (k E : Type) [Field k] [Field E] [Algebra k E], E → Prop) : Prop := MvPolynomialSubringCondition_3 fun k E _ _ _ => ∀ t : E, Transcendental k t → q k E t
def AlgebraMapCondition_12 (Ω R : Type) [Field Ω] [Field R] [Algebra Ω R] (q : ℕ → ∀ (k E : Type) [Field k] [Field E] [Algebra k E], (R → E) → ℕ → Prop) : Prop :=
  ∃ (G : Finset R) (T : Finset Ω) (C : ℕ), MvPolynomialSubringCondition_3 fun k E _ _ _ => ∀ p : R → E, Pt ℤ G p → q C k E p (∑ c ∈ T, asIdealEqP k (p (algebraMap Ω R c)))

def LinearIndependentPlaceCondition : Prop := SubalgebraEndCondition fun k E _ _ _ t => ∀ (ω : Fin (asIdealEqP k t) → E) (d : Fin (asIdealEqP k t) → ℕ), LinearIndependent k⟮t⟯ ω → (∀ j, LtImpl k t (ω j) (d j)) →
  ∀ D : PlaceImpl k E →₀ ℕ, ∃ f : Fin (D.degree + asIdealEqP k t - ∑ j, d j) → E, LinearIndependent k f ∧ ∀ i (v : PlaceImpl k E), v.WithTopCondition (f i) (-D v)
def DifferentiableContinuousCondition : Prop := MvPolynomialSubringCondition_3 fun k E _ _ _ => (∀ D : PlaceImpl k E →₀ ℕ, (∃ f : Fin (D.degree + 1 - genusImpl k E) → E, LinearIndependent k f ∧ ∀ i (v : PlaceImpl k E), v.WithTopCondition (f i) (-D v)) ∧
    (∀ n (f : Fin n → E), LinearIndependent k f → (∀ i (v : PlaceImpl k E), v.WithTopCondition (f i) (-D v)) → n ≤ D.degree + 1) ∧
    ∀ D' : PlaceImpl k E →₀ ℕ, genusImpl k E + D'.degree ≤ D.degree → ∃ f ≠ (0 : E), ∀ v : PlaceImpl k E, v.WithTopCondition f (D' v - D v)) ∧
  (∀ v : PlaceImpl k E, ∃ ζ, ArithmeticCardConditionCarrier v ζ ∧ asIdealEqP k ζ ≤ genusImpl k E + 1) ∧ ∀ t : E, Transcendental k t → ∀ (ω : Fin (asIdealEqP k t) → E) (d : Fin (asIdealEqP k t) → ℕ),
    LinearIndependent k⟮t⟯ ω → (∀ j, LtImpl k t (ω j) (d j)) → genusImpl k E + asIdealEqP k t ≤ ∑ j, d j + 1
def SubmoduleIsHomogeneousCondition : Prop := SubalgebraEndCondition fun k E _ _ _ t => ∃ (ω : Fin (asIdealEqP k t) → E) (d : Fin (asIdealEqP k t) → ℕ), LinearIndependent k⟮t⟯ ω ∧ (∀ j, LtImpl k t (ω j) (d j)) ∧
  ∑ j, d j + 1 ≤ genusImpl k E + asIdealEqP k t ∧ ∀ r f, LtImpl k t f r → ∃ c : Fin (asIdealEqP k t) → Polynomial k, f = ∑ j, Polynomial.aeval t (c j) * ω j ∧ ∀ j, c j ≠ 0 → (c j).natDegree + d j ≤ r
def LieRingLieAlgebraCondition_2 : Prop := SubalgebraEndCondition fun k E _ _ _ t => ∀ a d, LtImpl k t a d → ∃ τ : Polynomial k, τ.natDegree ≤ d ∧ (Algebra.trace k⟮t⟯ E a : E) = Polynomial.aeval t τ
def PlaceGenusCondition : Prop := MvPolynomialSubringCondition_3 fun k E _ _ _ => ∀ S : Finset (PlaceImpl k E), 2 * genusImpl k E + S.card ≤ 2 → ∃ (E' : Type) (_ : Field E') (_ : Algebra k E') (_ : IrreducibleSubmoduleCondition k E')
  (φ : E →ₐ[k] E') (S' : Finset (PlaceImpl k E')), finrankLeMinpoly φ = 2 ∧ 2 * genusImpl k E' + S'.card ≤ 2 ∧ ∀ v ∈ S, ∀ w : PlaceImpl k E', (∀ u, v.WithTopCondition u 0 → w.WithTopCondition (φ u) 0) → w ∈ S'
def SubfieldSubringCondition : Prop := MvPolynomialSubringCondition_3 fun k E _ _ _ => aevalIdentity_3 k E = 2 - 2 * genusImpl k E

def MvPolynomialTopCondition : Prop := MvPolynomialSubringCondition_3 fun k E _ _ _ => ∀ (Y : Finset E) (a : E), (∀ v : PlaceImpl k E, (∀ y ∈ Y, v.WithTopCondition y 0) → v.WithTopCondition a 0) →
  CondSuccCondition k E fun _ _ p w C e => posLog (w (p a)) ≤ C * ∑ y ∈ Y, posLog (w (p y)) + e
def CharZeroCondition_12 (q : ∀ (k E : Type) [Field k] [Field E] [Algebra k E], (PlaceImpl k E → E) → Prop) : Prop := MvPolynomialSubringCondition_3 fun k E _ _ _ => ∀ ζ, (∀ v, ArithmeticCardConditionCarrier v (ζ v)) → q k E ζ
def IsCompactSpanBoundCondition : Prop := CharZeroCondition_12 fun k E _ _ _ ζ => ∀ (S : Finset (PlaceImpl k E)) (Y : Finset E), (∀ f ∈ Y, f ≠ 0 ∧ ∀ v ∉ S, v.valuationIdentity f = 0) → CondSuccCondition k E fun _ _ p w _ e =>
  (∀ f ∈ Y, p f ≠ 0 ∧ |log (w (p f)) + ∑ v ∈ S, v.valuationIdentity f * lam ζ p w v| ≤ e) ∧ ∀ v ∈ S, ∀ v' ∈ S, v ≠ v' → min (lam ζ p w v) (lam ζ p w v') ≤ e
def ValueGroupCondition : Prop := CharZeroCondition_12 fun k E _ _ _ ζ => ∀ (v₀ v : PlaceImpl k E) (y : E), ∀ δ > (0 : ℝ), AtTopHQCondition k E fun _ _ _ p e =>
  |matrixInProof_38 ζ p v - matrixInProof_38 ζ p v₀| ≤ δ * matrixInProof_38 ζ p v₀ + e ∧ |logHeight₁ (p y) - asIdealEqP k y * matrixInProof_38 ζ p v₀| ≤ δ * matrixInProof_38 ζ p v₀ + e
def PlaceValuationIdentityCondition_21 : Prop := CharZeroCondition_12 fun k E _ _ _ ζ => ∀ (B σ : Type) [Fintype B] [Fintype σ] (j : B → E) (u : B → σ → E) (b : PlaceImpl k E → B) (S : Finset (PlaceImpl k E)),
  (∀ β, j β ≠ 0 ∧ (∀ i, u β i ≠ 0) ∧ ∀ v ∉ S, v.valuationIdentity (j β) = 0 ∧ ∀ i, v.valuationIdentity (u β i) = 0) → AtTopHQCondition k E fun _ _ _ p e =>
    ∃ a b', ∑ v ∈ S, detLog (j (b v)) (u (b v)) v * matrixInProof_38 ζ p v ≤ sumIdentityLog p j u a b' + e
def CharZeroFamCondition : Prop := ∀ (F₀ : Type) [Field F₀] [NumberField F₀] (n : ℕ) (M : ℝ), 0 < n → ∃ C : ℝ, ∀ (A : Type) [CommRing A] [Algebra F₀ A] (ω : Basis (Fin n) F₀ A) (r : Fin n → ℝ),
  (∀ i, IsIntegral ℤ (ω i) ∧ 1 ≤ r i) → Algebra.discr F₀ ω ≠ 0 → (∀ (s : F₀ →+* ℂ) i j, ‖s (Algebra.trace F₀ A (ω i * ω j))‖ ≤ M * (r i * r j)) →
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra F₀ F) (_ : A →ₐ[F₀] F), finrank F₀ F ≤ n ∧
      n * log |(discr F : ℝ)| ≤ finrank ℚ F * (2 * ∑ i, log (r i) + C)
def FamIsAlgClosedCondition : Prop := SubalgebraEndCondition fun k E _ _ _ t => ∀ (G : Finset E) (T : Finset k), ∃ C b₀ : ℕ, ∀ b ≥ b₀, ∃ (F : Type) (_ : Field F) (_ : NumberField F) (p : E → F),
  Pt ℤ G p ∧ p t = b ∧ finrank ℚ F ≤ C ∧ (∀ c ∈ T, logHeight₁ (p (algebraMap k E c)) ≤ C) ∧
    asIdealEqP k t * log |(discr F : ℝ)| ≤ finrank ℚ F * (2 * (genusImpl k E + asIdealEqP k t - 1 : ℕ) * log b + C)
def FlipClosedCondition : Prop := MvPolynomialSubringCondition_3 fun k E _ _ _ => ∀ (B σ ι : Type) [Fintype B] [Fintype σ] [Fintype ι] (j : B → E) (u : B → σ → E) (y : ι → E) (e : ι → ℝ) (C : ℕ) (c : ℕ → ℝ)
  (G : Finset E), (∀ β, j β ≠ 0 ∧ ∀ i, u β i ≠ 0) → (∀ (F : Type) [Field F] [NumberField F] (p : E → F), Pt ℤ G p → ∀ a b,
    sumIdentityLog p j u a b ≤ ∑ i, e i * logHeight₁ (p (y i)) + c (finrank ℚ F) + C * log |(discr F : ℝ)|) →
  ∀ b : PlaceImpl k E → B, (∑ᶠ v, detLog (j (b v)) (u (b v)) v : ℤ) ≤ ∑ i, e i * asIdealEqP k (y i) + 4 * C * genusImpl k E

def MvPolynomialTotalDegreeCondition_13 (q : ∀ (Ω R : Type) [Field Ω] [Field R] [Algebra Ω R] (n : ℕ), (Fin n → R) → (Fin n → Derivation Ω R R) → Prop) : Prop :=
  CharZeroCondition_5 fun Ω R _ _ _ => ∀ n z D, ArithmeticRelativeFormCarrier z D → q Ω R n z D
def AevalNumberFieldCondition : Prop := MvPolynomialTotalDegreeCondition_13 fun Ω R _ _ _ n z D => ∀ (B : Type) [Fintype B] (u : B → Fin n → R), (∀ β, aevalInProof_3 D (u β) ≠ 0) → ∀ ε > (0 : ℝ),
  ∃ (G : Finset R) (T : Finset Ω) (C : ℕ) (c : ℕ → ℝ), ∀ (F : Type) [Field F] [NumberField F] (p : R → F), Pt ℤ G p → ∀ a b,
    sumIdentityLog p (fun β => aevalInProof_3 D (u β)) u a b ≤ ε * ∑ i, (logHeight₁ (p (z i)) + ∑ β, logHeight₁ (p (u β i))) +
      C * ∑ t ∈ T, logHeight₁ (p (algebraMap Ω R t)) + c (finrank ℚ F) + C * log |(discr F : ℝ)|
def IsAlgebraicAdjoinCondition_3 : Prop := CharZeroCondition_5 fun Ω R _ _ _ => ∀ (ι : Type) [Fintype ι] (s : ι → R) (y : R), IsAlgebraic (adjoin Ω (range s)) y →
  AlgebraMapCondition_12 Ω R fun C k _ _ _ _ p h => asIdealEqP k (p y) ≤ C * (∑ i, asIdealEqP k (p (s i)) + h)
def AevalPlaceCondition : Prop := MvPolynomialTotalDegreeCondition_13 fun Ω R _ _ _ n z D => ∀ (B : Type) [Fintype B] (u : B → Fin n → R), (∀ β, aevalInProof_3 D (u β) ≠ 0) → ∀ ε > (0 : ℝ), AlgebraMapCondition_12 Ω R fun C k E _ _ _ p h =>
  ∀ b : PlaceImpl k E → B, (∑ᶠ v, detLog (p (aevalInProof_3 D (u (b v)))) (p ∘ u (b v)) v : ℤ) ≤ ε * ∑ i, asIdealEqP k (p (z i)) + C * (genusImpl k E + h)
def ValuationSubringAdjoinCondition : Prop := ∀ (R E : Type) [Field R] [Field E] (G : Finset R) (p : R → E) (V : ValuationSubring E), Pt ℤ G p → ∃ O : ValuationSubring R,
  ∀ a ∈ Algebra.adjoin ℤ (G : Set R), ∀ a' ∈ Algebra.adjoin ℤ (G : Set R), p a' ≠ 0 → (O.valuation a ≤ O.valuation a' ↔ V.valuation (p a) ≤ V.valuation (p a'))
def UltrafilterFilterCondition : Prop := CharZeroCondition_5 fun Ω R _ _ _ => (∀ (A : Type) (q : A → ValuationSubring R → Prop), (∀ a, ∃ Y : Finset R, ∀ O O', (∀ y ∈ Y, y ∈ O ↔ y ∈ O') → q a O → q a O') →
    (∀ O, Over Ω O → ∃ a, q a O) → ∃ (U : Finset A) (T : Finset Ω), ∀ O, (∀ c ∈ T, algebraMap Ω R c ∈ O) → ∃ a ∈ U, q a O) ∧
  ∀ (ι : Type) [Fintype ι] (y : ι → R) (f : R), (∀ O, Over Ω O → O.valuation f ≤ valueGroupInProof O y) →
    ∃ T : Finset Ω, ∀ O : ValuationSubring R, O.valuation f ≤ UniformBounds.ht (fun c : T => algebraMap Ω R c) O * valueGroupInProof O y
def UniformBoundsOverCondition : Prop := MvPolynomialTotalDegreeCondition_13 fun Ω R _ _ _ _ _ D => ∀ m > 0, ∀ (ι : Type) [Fintype ι] (s : ι → R) c g, TwoFamGenSymData D m (fun O => UniformBounds.ht s O ^ c) g →
  ∀ O, Over Ω O → (∀ i, s i ∈ O) → BoundedByJacobianPower D O m g 1
def ValuationSubringCondition_4 (q : ∀ (Ω R ι α : Type) [Field Ω] [Field R] [Algebra Ω R] [Fintype ι] [Fintype α] (n : ℕ), (Fin n → R) → (Fin n → Derivation Ω R R) → Set ι → (ι → R) → ι →
    ℕ → (α → R) → Prop) : Prop := MvPolynomialTotalDegreeCondition_13 fun Ω R _ _ _ n z D => ∀ (ι α : Type) [Fintype ι] [Fintype α] J x j₀, j₀ ∈ J → x j₀ ≠ 0 → ∀ m > 0, ∀ a ≠ 0, q Ω R ι α n z D J x j₀ m a
def LogOverCondition : Prop := ValuationSubringCondition_4 fun Ω R _ _ _ _ _ _ _ n _ D J x j₀ m a => ∀ f, LogImpl D J x m a f → ∀ A > 0, ∀ O, Over Ω O → ∃ u : Fin n → R, aevalInProof_3 D u ≠ 0 ∧
  (subalgebraMvPolynomial J O.valuation x → ∀ j, O.valuation (u j) = 1) ∧ O.valuation (f ^ A * x j₀) ≤ (valueGroupInProof O a * O.valuation (aevalInProof_3 D u) ^ m) ^ A * valueGroupInProof O x
def LogCountCondition : Prop := ValuationSubringCondition_4 fun Ω R _ _ _ _ _ _ _ _ z D J x _ m a => ∀ s (f : Fin s → R), (∀ i, LogImpl D J x m a (f i)) → ∀ ε > (0 : ℝ), AlgebraMapCondition_12 Ω R fun C k E _ _ _ p h =>
  (FunctionFieldHeights.ht k (p ∘ f) : ℝ) ≤ m * countImpl k J (p ∘ x) + FunctionFieldHeights.ht k (p ∘ a) + ε * (FunctionFieldHeights.ht k (p ∘ x) + ∑ i, asIdealEqP k (p (z i))) + C * (genusImpl k E + h)
def GenusCountCondition : Prop := CharZeroCondition_5 fun Ω R _ _ _ => ∀ (ι : Type) [Fintype ι] (J : Set ι) (x : ι → R), (∃ j ∈ J, x j ≠ 0) → DerivationLogCondition Ω J x →
  AlgebraMapCondition_12 Ω R fun C k E _ _ _ p h => FunctionFieldHeights.ht k (p ∘ x) ≤ (C * (2 * genusImpl k E + countImpl k J (p ∘ x) - 2 + h) : ℕ)
def UnivGeneralTypeCondition : Prop := CharZeroCondition_5 fun Ω R _ _ _ => ∀ (ι : Type) [Fintype ι] [Nonempty ι] (x : ι → R), DerivationLogCondition Ω univ x ↔ GeneralType Ω R
def HyperbolicSubmoduleCondition : Prop := IsAlgebraicAdjoinCondition_3 → (LogCountCondition → IsCMConditionIsAlgebraicCondition) ∧ (GenusCountCondition → IsCMConditionCurvesCondition)
def MatrixAnalyticOnNhdCondition : Prop := GeneralTypeIsAlgebraicCondition → ElimAlgebraMapCondition → UnivGeneralTypeCondition → GenusCountCondition → HyperbolicImpl
def AddSubmonoidProjCondition : Prop := MatrixIsHomogeneousCondition → IsCMConditionIsAlgebraicCondition → NumberFieldMvPolynomialCondition_6
end submoduleInProof_65
