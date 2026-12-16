import P.ArithmeticMiyaokaYau.NodalCharts.NodalFamily

noncomputable section
namespace Arithmetic.SmoothCurve
open CategoryTheory AlgebraicGeometry Module NumberField Height

def IsAmple {X T : Scheme.{0}} [IsIntegral X] (π : X ⟶ T) (c : X → X.functionField) : Prop := ∀ (O : X.Opens), ∀ y ∈ O,
  ∃ m > 0, ∃ (V : T.Opens) (s : X.functionField), π y ∈ V ∧ IsUnitAt y (s / c y ^ m) ∧
    ∀ z, π z ∈ V → s / c z ^ m ∈ localRing z ∧ (IsUnitAt z (s / c z ^ m) → z ∈ O)

structure PointedFamily : Type 1 extends NodalFamily where
  Z : Scheme.{0}
  z : Z ⟶ X
  [closed : IsClosedImmersion z]
  [etale : Etale (z ≫ π)]
  f : X → X.functionField
  equation : ∀ y, ∃ (U : X.affineOpens) (h : genericPoint X ∈ U.1) (a : Γ(X, U.1)), y ∈ U.1 ∧
    z.ker.ideal U = Ideal.span {a} ∧ ∀ w ∈ U.1, IsUnitAt w ((X.presheaf.germ U.1 _ h a : X.functionField) / f w)

structure Pair.Split {F : Type} [Field F] (P : Pair F) (E : Type) [Field E] [Algebra F E] (n : ℕ) : Type 1 where
  C : SmoothCurve E
  p : C.X ⟶ P.C.X
  x : C.Point
  y : Fin n → C.Point
  change : IsPullbackSpecCondition p
  point : p x.valuationLtOne_4 = P.x.valuationLtOne_4
  injective : Function.Injective y
  divisor : p ⁻¹' P.Δ = Set.range fun j => (y j).valuationLtOne_4

def NumberFieldPairCondition_16 (g n d : ℕ) (Q : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {P : Pair F}, P.Split E n → Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)) → Prop) : Prop := ∀ (F E : Type)
  [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (P : Pair F) (σ : P.Split E n) S,
    finrank ℚ F ≤ d → P.C.genus = g → P.PrimeIsDedekindDomainCondition S → Q σ S

namespace PointedFamily
attribute [instance] closed etale
variable (Φ : PointedFamily)

def valuationBound_8 (y : Φ.X) : Φ.X.functionField := Φ.c y / Φ.f y

def SmoothCurvePointCondition (n : ℕ) : Prop := ∀ (K : Type) [Field K] (C : SmoothCurve K) (x : C.Point) (y : Fin n → C.Point),
  Function.Injective y → x ∉ Set.range y → {q : Spec (.of K) ⟶ Φ.X | ∃ i : C.X ⟶ Φ.X, IsPullback i C.hom Φ.π (q ≫ Φ.π) ∧
    x.1 ≫ i = q ∧ ∀ j, i (y j).valuationLtOne_4 ∈ Set.range Φ.z}.Finite

def SpecIsPullbackCondition {ν ν' : ℕ} (s : Fin ν → Φ.X.functionField) (r : Fin ν' → Φ.X.functionField) (k g n d : ℕ) (ε B : ℝ) :
    Prop := NumberFieldPairCondition_16 g n d fun {F E} _ _ _ _ _ {P} σ S => ∀ (t : Spec (.of E) ⟶ Φ.T) (i : σ.C.X ⟶ Φ.X) a b,
    IsPullback i σ.C.hom Φ.π t → i ⁻¹' Set.range Φ.z = σ.p ⁻¹' P.Δ → IsImage (σ.x.1 ≫ i) s a → IsImage (σ.x.1 ≫ i) r b →
      logHeight a - logHeight b ≤ k * finrank F E * bound S (1 + ε) (1 + ε) B

end PointedFamily

def PointedHeight (g n : ℕ) : Prop := ∀ (Φ : PointedFamily) (ν ν' : ℕ) (s : Fin ν → Φ.X.functionField)
  (r : Fin ν' → Φ.X.functionField) (k : ℕ), IsAmple Φ.π Φ.valuationBound_8 → Φ.SmoothCurvePointCondition n → 0 < k →
    IsPresentation Φ.valuationBound_8 s r k → ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ B, Φ.SpecIsPullbackCondition s r k g n d ε B

def SplittingProperties : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : Pair F) (E : Type) [Field E] [NumberField E]
  [Algebra F E], (∀ n, P.Split E n → n = P.degree) ∧ ∃ (E' : Type) (_ : Field E') (_ : NumberField E')
    (_ : Algebra F E') (_ : Algebra E E') (_ : IsScalarTower F E E'), Nonempty (P.Split E' P.degree)

def FunctionFieldValuationBoundCondition_2 : Prop := ∃ (Φ : PointedFamily) (s : Fin 2 → Φ.X.functionField), IsAmple Φ.π Φ.valuationBound_8 ∧
  Φ.SmoothCurvePointCondition 3 ∧ IsPresentation Φ.valuationBound_8 s ![1] 1 ∧ ∀ a : ℚ, a ≠ 0 → a ≠ 1 → ∃ (P : Pair ℚ) (σ : P.Split ℚ 3) (t : _)
    (i : σ.C.X ⟶ Φ.X), P.C.genus = 0 ∧ IsPullback i σ.C.hom Φ.π t ∧ i ⁻¹' Set.range Φ.z = σ.p ⁻¹' P.Δ ∧
      IsImage (σ.x.1 ≫ i) s ![a, 1]

def DivisorFormsAt (g n d : ℕ) (ε B : ℝ) : Prop := NumberFieldPairCondition_16 g n d fun {F E} _ _ _ _ _ {P} σ S => ∀ m : ℕ, 0 < m →
  FieldInfinitePlaceCondition σ.x (σ.p ⁻¹' P.Δ) m (m * finrank F E * bound S (1 + ε) (1 + ε) B)

def NumberFieldFieldCondition {E : Type} [Field E] [NumberField E] {C : SmoothCurve E} (Y : Set C.Point) (n : ℕ) (H : ℝ) : Prop :=
  ∃ (E' L : Type) (_ : Field E') (_ : NumberField E') (_ : Field L) (_ : Algebra E E') (_ : Algebra E' L)
    (e : C.field →+* L) (z : Fin 2 → L) (G : MvPolynomial (Fin 2) E'),
    (∀ a, e (algebraMap E _ a) = algebraMap E' L (algebraMap E E' a)) ∧ IntermediateField.adjoin E' (Set.range e) = ⊤ ∧
    CoeffConditionCondition n z G ∧ Transcendental E' (z 0) ∧ supportLogHeight G ≤ finrank E E' * H ∧ ∀ y ∈ Y, ∃ W : ValuationSubring L,
      (∀ f, e f ∈ W ↔ f ∈ localRing y.valuationLtOne_4) ∧
        (z 0 ∉ W ∨ ∃ a, W.valuation (z 0 - algebraMap E' L a) < 1 ∧ logHeight₁ a ≤ finrank E E' * H)

def InsertRangeCondition_3 (g n : ℕ) : Prop := ∀ d : ℕ, ∃ (N : ℕ) (A : ℝ), NumberFieldPairCondition_16 g n d fun {F E} _ _ _ _ _ _ σ S =>
  NumberFieldFieldCondition (insert σ.x (Set.range σ.y)) N (finrank F E * bound S A A A)

def FunctionFieldCondition_5 : Prop := ∀ g n : ℕ, (∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ B, DivisorFormsAt g n d ε B) → InsertRangeCondition_3 g n →
  PointedHeight g n

def NumberFieldSubalgebraCondition_11 : Prop := ∀ (g n d : ℕ) (ε B : ℝ), 0 < g → PairHeightAt g n d ε B → DivisorFormsAt g n d ε (B + 4 * d)

def FunctionFieldCondition_4 : Prop := ∀ n : ℕ, 2 ≤ n →
  (∀ (d : ℕ) (ε B : ℝ), LineHeightWith n d (1 + ε) (1 + ε) B → DivisorFormsAt 0 n d ε (B + 4 * d)) ∧
    ((∀ d : ℕ, ∃ B, LineHeightWith n d 2 2 B) → InsertRangeCondition_3 0 n)

def FunctionFieldCondition_2 : Prop := ∀ n : ℕ, (∀ d : ℕ, ∃ B, PairHeightAt 1 n d 1 B) → InsertRangeCondition_3 1 n

def NumberFieldSmoothCurveCondition_44 (g : ℕ) : Prop := ∀ d : ℕ, ∃ (n : ℕ) (A : ℝ), ∀ (F : Type) [Field F] [NumberField F]
  (C : SmoothCurve F) S, finrank ℚ F ≤ d → C.genus = g → C.PrimeIsDedekindDomainCondition S → ∃ z : Fin 2 → C.field,
    ∃ G : MvPolynomial (Fin 2) F, CoeffConditionCondition n z G ∧ Irreducible G ∧ supportLogHeight G ≤ bound S A A A

def ArithmeticCondition_103 : Prop := ∀ d n : ℕ, ∃ A : ℝ, ∀ (E : Type) [Field E] [NumberField E] (i : E →+* AlgebraicClosure ℚ)
  (G : MvPolynomial (Fin 2) E) (C : SmoothCurve (AlgebraicClosure ℚ)) (z : Fin 2 → C.field) (a : Fin 2 → E),
  finrank ℚ E ≤ d → 2 ≤ C.genus → CoeffConditionCondition n z (G.map i) → Irreducible (G.map i) →
  Transcendental (AlgebraicClosure ℚ) (z 0) → MvPolynomial.eval a G = 0 →
    ∀ j, logHeight₁ (a j) ≤ A * (supportLogHeight G + Real.log |(discr E : ℝ)| + 1)

def ArithmeticConditionCondition_12 : Prop := ∀ g n : ℕ, 2 ≤ g → NumberFieldSmoothCurveCondition_44 g → ArithmeticCondition_103 → InsertRangeCondition_3 g n

def SmoothFunctionFieldCondition : Prop := ∃ Φ : NodalFamily, OpensFunctionFieldCondition Φ.π Φ.c ∧ SmoothCurvePointCondition Φ.π ∧ ¬ Smooth Φ.π ∧
  ∃ (n n' : ℕ) (s : Fin n → Φ.X.functionField) (r : Fin n' → Φ.X.functionField), IsPresentation Φ.c s r 1

end Arithmetic.SmoothCurve
