import P.PointedCurveHeights.ExpansionRingsOfCurves.ArithmeticSmoothCurveCondition

noncomputable section
namespace Arithmetic.SmoothCurve
open CategoryTheory AlgebraicGeometry Module NumberField MvPolynomial KaehlerDifferential Height IsDedekindDomain

section
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

def jacobianWith {n : ℕ} (f : Fin n → MvPolynomial (Fin (n + 1)) A) (p : MvPolynomial (Fin (n + 1)) A) :
    MvPolynomial (Fin (n + 1)) A := (Matrix.of fun i j => pderiv j (Fin.cons (α := fun _ => _) p f i)).det

def IsDualising (δ : Derivation A B B) : Prop := ∃ (n : ℕ) (P : Algebra.Presentation A B (Fin (n + 1)) (Fin n)),
  ∀ p, δ (aeval P.val p) = aeval P.val (jacobianWith P.relation p)

def IsNodal (δ : Derivation A B B) : Prop := Algebra.FormallyUnramified A (B ⧸ Ideal.span (Set.range δ))

end

section
variable {X T : Scheme.{0}} [IsIntegral X]

def IsUnitAt (y : X) (f : X.functionField) : Prop := f ≠ 0 ∧ f ∈ localRing y ∧ f⁻¹ ∈ localRing y

def Value {L : Type} [Field L] (p : Spec (.of L) ⟶ X) (f : X.functionField) (z : L) : Prop :=
  ∃ a, algebraMap _ X.functionField a = f ∧ Scheme.stalkClosedPointTo p a = z

def IsFrame {n : ℕ} (y : X) (s : Fin n → X.functionField) (u : X.functionField) : Prop :=
  (∀ i, u * s i ∈ localRing y) ∧ ∃ i, IsUnitAt y (u * s i)

def IsImage {L : Type} [Field L] {n : ℕ} (p : Spec (.of L) ⟶ X) (s : Fin n → X.functionField) (a : Fin n → L) : Prop :=
  a ≠ 0 ∧ ∃ u, ∀ i, Value p (u * s i) (a i)

def OpensFunctionFieldCondition (π : X ⟶ T) (c : X → X.functionField) : Prop := ∀ y, ∃ m > 0, ∃ (V : T.Opens) (s : X.functionField),
  π y ∈ V ∧ (∀ z, π z ∈ V → s / c z ^ m ∈ localRing z) ∧ IsUnitAt y (s / c y ^ m)

def IsPresentation {n n' : ℕ} (c : X → X.functionField) (s : Fin n → X.functionField) (r : Fin n' → X.functionField)
    (k : ℕ) : Prop := ∀ y, ∃ u, IsFrame y s u ∧ IsFrame y r (u * c y ^ k)

def Base (π : X ⟶ T) : Type := T.presheaf.stalk (π (genericPoint X))

instance (π : X ⟶ T) : CommRing (Base π) := inferInstanceAs (CommRing (T.presheaf.stalk _))

instance (π : X ⟶ T) : Algebra (Base π) X.functionField := (π.stalkMap (genericPoint X)).hom.toAlgebra

def IsNodalChart (π : X ⟶ T) (U : X.Opens) (θ : Ω[X.functionField⁄Base π]) : Prop := ∃ (V : T.Opens)
  (h : U ≤ π ⁻¹ᵁ V) (g : genericPoint X ∈ U), IsAffineOpen U ∧ IsAffineOpen V ∧ letI := (π.appLE V U h).hom.toAlgebra
    ∃ δ : Derivation Γ(T, V) Γ(X, U) Γ(X, U), IsDualising δ ∧ IsNodal δ ∧ ∀ a, D (Base π) X.functionField
      (X.presheaf.germ U _ g a) = (X.presheaf.germ U _ g (δ a) : X.functionField) • θ

end

structure NodalFamily : Type 1 where
  X : Scheme.{0}
  T : Scheme.{0}
  π : X ⟶ T
  b : T ⟶ Spec (.of ℚ)
  [integral : IsIntegral X]
  [proper : IsProper π]
  [properBase : IsProper b]
  [connected : GeometricallyConnected π]
  θ : Ω[X.functionField⁄Base π]
  ne : θ ≠ 0
  c : X → X.functionField
  chart : ∀ y, ∃ U e, y ∈ U ∧ IsNodalChart π U (e • θ) ∧ ∀ z ∈ U, IsUnitAt z (e / c z)

def SmoothCurvePointCondition {X T : Scheme.{0}} (π : X ⟶ T) : Prop := ∀ (K : Type) [Field K] (C : SmoothCurve K),
  {t : Spec (.of K) ⟶ T | ∃ i : C.X ⟶ X, IsPullback i C.hom π t}.Finite

namespace NodalFamily
attribute [instance] integral proper properBase connected
variable (Φ : NodalFamily) {n n' : ℕ} (s : Fin n → Φ.X.functionField) (r : Fin n' → Φ.X.functionField) (k : ℕ)

def SpecIsPullbackCondition (g d : ℕ) (ε B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] (C : SmoothCurve F) (x : C.Point) (C' : SmoothCurve E) (p : C'.X ⟶ C.X) (x' : C'.Point) S
  (t : Spec (.of E) ⟶ Φ.T) (i : C'.X ⟶ Φ.X) a b, finrank ℚ F ≤ d → C.genus = g → C.PrimeIsDedekindDomainCondition S → IsPullbackSpecCondition p →
  p x'.valuationLtOne_4 = x.valuationLtOne_4 → IsPullback i C'.hom Φ.π t → IsImage (x'.1 ≫ i) s a → IsImage (x'.1 ≫ i) r b →
    logHeight a - logHeight b ≤ k * finrank F E * bound S (1 + ε) (1 + ε) B

end NodalFamily

def FunctionFieldCondition_7 (g : ℕ) : Prop := ∀ (Φ : NodalFamily) (n n' : ℕ) (s : Fin n → Φ.X.functionField)
  (r : Fin n' → Φ.X.functionField) (k : ℕ), OpensFunctionFieldCondition Φ.π Φ.c → SmoothCurvePointCondition Φ.π → 0 < k →
    IsPresentation Φ.c s r k → ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ B, Φ.SpecIsPullbackCondition s r k g d ε B

def SchemeIsIntegralCondition_8 : Prop := ∀ (X : Scheme.{0}) [IsIntegral X] (L : Type) [Field L] (n : ℕ) (p : Spec (.of L) ⟶ X)
  (s : Fin n → X.functionField), ((∃ a, IsImage p s a) ↔ ∃ u, IsFrame (p (IsLocalRing.closedPoint L)) s u) ∧
    ∀ a a', IsImage p s a → IsImage p s a' → ∃ l : Lˣ, a' = l • a

def PresentationDerivationCondition_2 : Prop := ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B],
  (∀ (n : ℕ) (P : Algebra.Presentation A B (Fin (n + 1)) (Fin n)), ∃ δ : Derivation A B B,
    ∀ p, δ (aeval P.val p) = aeval P.val (jacobianWith P.relation p)) ∧
  ∀ δ δ' : Derivation A B B, IsDualising δ → IsDualising δ' → ∃ a : B, δ' = a • δ

abbrev PlaneRing {A : Type} [CommRing A] (f : MvPolynomial (Fin 2) A) : Type := MvPolynomial (Fin 2) A ⧸ Ideal.span {f}

def NumberFieldIsDedekindDomainCondition : Prop := (∀ (A : Type) [CommRing A] (a : A) (f : MvPolynomial (Fin 2) A), f = .X 0 * .X 1 - C a →
  ∃ δ : Derivation A (PlaneRing f) (PlaneRing f), IsDualising δ ∧ IsNodal δ ∧
    (Ideal.span (Set.range δ) = ⊤ ↔ IsUnit a)) ∧ ∀ f : MvPolynomial (Fin 2) ℚ, f = .X 0 ^ 2 - .X 1 ^ 3 →
      ∃ δ : Derivation ℚ (PlaneRing f) (PlaneRing f), IsDualising δ ∧ ¬ IsNodal δ

def NumberFieldSmoothCurveCondition_42 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F), 0 < C.genus →
  ∃ (Φ : NodalFamily) (t : Spec (.of F) ⟶ Φ.T) (i : C.X ⟶ Φ.X) (n : ℕ) (s : Fin n → Φ.X.functionField) (k : ℕ),
    OpensFunctionFieldCondition Φ.π Φ.c ∧ SmoothCurvePointCondition Φ.π ∧ IsPullback i C.hom Φ.π t ∧ 0 < k ∧ IsPresentation Φ.c s ![1] k

def CoeffConditionCondition {E L : Type} [Field E] [Field L] [Algebra E L] (n : ℕ) (z : Fin 2 → L)
    (G : MvPolynomial (Fin 2) E) : Prop :=
  IntermediateField.adjoin E (Set.range z) = ⊤ ∧ G ≠ 0 ∧ aeval z G = 0 ∧ G.totalDegree ≤ n

def supportLogHeight {E : Type} [Field E] [NumberField E] (G : MvPolynomial (Fin 2) E) : ℝ :=
  ∑ m ∈ G.support, logHeight₁ (G.coeff m)

def NumberFieldSmoothCurveCondition (g : ℕ) : Prop := ∀ d : ℕ, ∃ (n : ℕ) (A : ℝ), ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F)
  S, finrank ℚ F ≤ d → C.genus = g → C.PrimeIsDedekindDomainCondition S → ∃ z : Fin 2 → C.field, ∃ G : MvPolynomial (Fin 2) F,
    CoeffConditionCondition n z G ∧ supportLogHeight G ≤ bound S A A A

def FunctionFieldCondition_3 : Prop := ∀ g : ℕ, (∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ B, CanonicalHeightWith g 0 d (1 + ε) (1 + ε) B) →
  NumberFieldSmoothCurveCondition g → FunctionFieldCondition_7 g

end Arithmetic.SmoothCurve
