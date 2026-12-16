import P.PointedCurveHeights.FunctionFieldModels.SlopeOrder
import P.PointedCurveHeights.SharpnessExamples.ArithmeticCondition

noncomputable section
open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
namespace Arithmetic.MilnorWood.SharpnessExamples
open Arithmetic.MilnorWood.Field Arithmetic.MilnorWood.GenusImpl

section
variable {k K Λ : Type} [Field k] [Field K] [Algebra k K] [CommRing Λ]

def IsSmoothIsSaturatedCondition (g : ℕ) (G : k[X]) : Prop := (2 : k) ≠ 0 ∧ G.Separable ∧ G.natDegree = 2 * g + 2 ∧ IsSquare G.leadingCoeff

def AlgebraicNumbersFixedClassesPadic (g : ℕ) (G : ℤ[X]) (N : ℤ) : Prop :=
  ∀ (κ : Type) [Field κ], (N : κ) ≠ 0 → IsSmoothIsSaturatedCondition g (G.map (Int.castRingHom κ))

def TranscendentalAevalCondition_2 (G : k[X]) (x y : K) : Prop := Transcendental k x ∧ y ^ 2 = aeval x G ∧ adjoin k {x, y} = ⊤

def AlgebraMapHahnSeriesCondition (j : K →ₐ[k] k⸨X⸩) (x y : K) (a b : k) : Prop :=
  j x = algebraMap k _ a + HahnSeries.single 1 1 ∧ (j y).order = 0 ∧ (j y).coeff 0 = b ∧ b ≠ 0

def UnivSupCondition_2 (R : Λ) (G : Λ[X]) : Prop := C R ∈ Ideal.span {G, derivative G}

def ValuationSubringAlgebraMapCondition_2 (O : ValuationSubring K) (D : Derivation ℤ K K) (x y η : K) : Prop :=
  ∃ u ∈ Subfield.closure {x, y}, O.valuation η ≤ O.valuation (D u / u)

def eNNRealLeMetric (p G : ℂ[X]) : ℝ≥0∞ := ∫⁻ z : ℂ, ‖p.eval z‖ₑ ^ 2 / ‖G.eval z‖ₑ

def finsuppMembership (t : Λ) : Λ[X] :=
  (4 * X ^ 2 - 4 * X + 3) * (C t * (X - 1) ^ 2 + X * (X + 2)) * (C t * ((X - 1) * (X - 3)) + X ^ 2)

def expSymEqLogBound : ℤ[X] := 25 * X ^ 4 + 127 * X ^ 3 + 240 * X ^ 2 + 200 * X + 62
end

def NumberFieldSmoothCurveCondition_17 (P : ∀ {k K : Type} [Field k] [Field K] [Algebra k K], k[X] → K → K → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (G : k[X]) (x y : K), (2 : k) ≠ 0 → G.Separable →
    0 < G.natDegree → TranscendentalAevalCondition_2 G x y → P G x y

def CharZeroNatDegreeCondition_2 (P : ∀ {k K : Type} [Field k] [Field K] [Algebra k K], (K →ₐ[k] k⸨X⸩) → k[X] → k[X] → k⸨X⸩ → k → Prop) :
    Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (g : ℕ) (G p : k[X]) (x y : K) (a b : k)
  (j : K →ₐ[k] k⸨X⸩), IsSmoothIsSaturatedCondition g G → TranscendentalAevalCondition_2 G x y → AlgebraMapRangeCondition k K g → AlgebraMapHahnSeriesCondition j x y a b → p.natDegree + 1 ≤ g →
    P j G p (j (aeval x p / y)) (p.eval a / b)

def ArithmeticCondition_262 : Prop := ∀ (k : Type) [Field k] (G : k[X]),
  ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (x y : K), TranscendentalAevalCondition_2 G x y

def SubMatrixLowRelEqCases : Prop := NumberFieldSmoothCurveCondition_17 fun {k K} _ _ _ _ x y => finrank k⟮x⟯ K = 2 ∧
  (∀ p q : k[X], aeval x p + aeval x q * y = 0 → p = 0 ∧ q = 0) ∧ ∀ f : K,
    (∃ p q s : k[X], s ≠ 0 ∧ f * aeval x s = aeval x p + aeval x q * y) ∧
    (IsIntegral (Algebra.adjoin k {x}) f ↔ ∃ p q : k[X], f = aeval x p + aeval x q * y)

def EvalCondition_7 : Prop := NumberFieldSmoothCurveCondition_17 fun G x y => ∀ a b, b ≠ 0 → b ^ 2 = G.eval a → ∃ j, AlgebraMapHahnSeriesCondition j x y a b

def ReflectSeparableCondition : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (g : ℕ) (G : k[X]), IsSmoothIsSaturatedCondition g G →
  (reflect (2 * g + 2) G).Separable ∧ 0 < (reflect (2 * g + 2) G).natDegree ∧
    ∀ x y : K, TranscendentalAevalCondition_2 G x y → TranscendentalAevalCondition_2 (reflect (2 * g + 2) G) x⁻¹ (y / x ^ (g + 1))

def PerfectFieldCondition : Prop := ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K] (g : ℕ) (G : k[X])
  (x y : K), IsSmoothIsSaturatedCondition g G → TranscendentalAevalCondition_2 G x y → AlgebraMapRangeCondition k K g

def InlConditionLamCondition : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (g : ℕ) (G : ℤ[X]) (N : ℤ)
  (x y : K) (w : FinitePlace F), AlgebraicNumbersFixedClassesPadic g G N → w N = 1 → TranscendentalAevalCondition_2 (G.map (Int.castRingHom F)) x y → ValuationSubringAlgebraMapCondition_6 K g w.1

def DerivationLaurentSeriesCondition : Prop := ∀ (k : Type) [Field k], ∃ D : Derivation k k⸨X⸩ k⸨X⸩, ∀ f, D f = LaurentSeries.derivative k f

def IsAlgClosedSubringCondition : Prop := ∀ (Λ : Type) [CommRing Λ] (G : Λ[X]) (N : Λ),
  (∀ (κ : Type) [Field κ] (ρ : Λ →+* κ), ρ N ≠ 0 → (G.map ρ).Separable) → ∃ e : ℕ, UnivSupCondition_2 (N ^ e) G

def DerivationValuationSubringCondition : Prop := ∀ (Λ L M : Type) [CommRing Λ] [Field L] [Algebra Λ L] [AddCommGroup M] [Module L M]
  [Module Λ M] [IsScalarTower Λ L M] (D : Derivation Λ L M) (O : ValuationSubring L) (g : ℕ) (G p : Λ[X]) (R : Λ)
  (x y : L), (∀ c, algebraMap Λ L c ∈ O) → G.natDegree ≤ 2 * g + 2 → p.natDegree + 1 ≤ g → UnivSupCondition_2 R G →
  UnivSupCondition_2 R (reflect (2 * g + 2) G) → y ≠ 0 → y ^ 2 = aeval x G → ∃ a ∈ O, ∃ b ∈ O, ∃ u ∈ O, ∃ v ∈ O,
    u ∈ Subfield.closure {x, y} ∧ v ∈ Subfield.closure {x, y} ∧
      (algebraMap Λ L R * aeval x p / y) • D x = a • D u + b • D v

def SubalgebraCoeffCondition : Prop := CharZeroNatDegreeCondition_2 fun j _ _ η c => IsPluriform 1 (regularOff j) η ∧ η.coeff 0 = c

def MeasurableSetAnalyticAtCondition : Prop := ∀ (U : Set ℂ) (Φ : ℂ → ℂ) (h : ℂ → ℝ≥0∞), IsOpen U → DifferentiableOn ℂ Φ U → Measurable h →
  ∫⁻ T, ∑' z : {z ∈ U | Φ z = T ∧ deriv Φ z ≠ 0}, h z ≤ ∫⁻ z in U, h z * ‖deriv Φ z‖ₑ ^ 2

def SubalgebraCondition_4 : Prop := CharZeroNatDegreeCondition_2 fun j G p η _ => ∀ σ, 4 * eNNRealLeMetric (p.map σ) (G.map σ) ≤ 1 → HasUnitMass 1 (regularOff j) η σ

def SubalgebraIsFractionRingCondition_4 : Prop := ∀ (g : ℕ) (G p : ℂ[X]), IsSmoothIsSaturatedCondition g G → p.natDegree + 1 ≤ g →
  ∀ᶠ c : ℕ in Filter.atTop, 4 * eNNRealLeMetric (C (c : ℂ)⁻¹ * p) G ≤ 1

def NumberFieldFinitePlaceCondition_31 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : F) (e R : ℕ) (c : FinitePlace F → F), b ≠ 0 →
  R ≠ 0 → (∀ v, c v = R * (if v a < 1 then 1 else a ^ e) / b) → {v : FinitePlace F | v (c v) ≠ 1}.Finite ∧
    ∑ᶠ v : FinitePlace F, Real.log (v (c v)) = e * logHeight₁ a - finrank ℚ F * Real.log R +
      ∑ v : InfinitePlace F, v.mult * (Real.log (v b) - e * log⁺ (v a))

def NumberFieldFinitePlaceCondition_36 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℤ), n ≠ 0 → ∃ S : Finset (FinitePlace F),
  (∀ w ∉ S, w n = 1) ∧ 0 ≤ primeSum (S : Set (FinitePlace F)) ∧
    primeSum (S : Set (FinitePlace F)) ≤ finrank ℚ F * Real.log |(n : ℝ)|

def HeightBelowInProof : Prop := ∀ (F : Type) [Field F] [NumberField F] (e R : ℕ) (G : ℤ[X]) (N : ℤ) (a b : F)
  (p : InfinitePlace F → F[X]), N ≠ 0 → R ≠ 0 → AlgebraicNumbersFixedClassesPadic (e + 1) G N → b ≠ 0 → b ^ 2 = aeval a G →
  (∀ v, (p v).natDegree ≤ e ∧ (p v).eval a ≠ 0 ∧ ∀ σ, InfinitePlace.mk σ = v →
    4 * eNNRealLeMetric ((p v).map σ) (G.map (Int.castRingHom ℂ)) ≤ 1) →
  (∀ (L : Type) [Field L] [Algebra F L] (D : Derivation ℤ L L) (O : ValuationSubring L) (x y : L), y ≠ 0 →
    y ^ 2 = aeval x G → ValuationSubringAlgebraMapCondition_2 O D x y (R * x ^ e / y * D x) ∧
      (O.valuation (algebraMap F L a) < 1 → ValuationSubringAlgebraMapCondition_2 O D x y (R / y * D x))) →
  ∃ A : Subalgebra F F⸨X⸩, IsPointedCurve (e + 1) A ∧
    (∀ w : FinitePlace F, w N = 1 → w (small (e + 1)) = 1 → GoodReduction (e + 1) A w.1) ∧
    ∀ h, FormsLe 1 (extend A F) h → e * logHeight₁ a - finrank ℚ F * Real.log R +
      ∑ v : InfinitePlace F, v.mult * (Real.log (v ((p v).eval a)) - e * log⁺ (v a)) ≤ h

def SpecAlgebraicClosureCarrier : Prop := ∀ (L : Type) [Field L] (D : Derivation ℤ L L) (O : ValuationSubring L) (G : ℤ[X]) (x y : L),
  x ∈ O → y ≠ 0 → y ^ 2 = aeval x G → O.valuation 2 = 1 → (∃ i ≤ 2, O.valuation (aeval x (derivative^[i] G)) = 1) →
    ValuationSubringAlgebraMapCondition_2 O D x y (1 / y * D x)

def FinsuppMembershipDerivativeCondition : Prop := ∀ (κ : Type) [Field κ] (t : κ), (6 : κ) ≠ 0 →
  (t * (t + 1) * (3 * t - 1) * (t - 3) ≠ 0 → IsSmoothIsSaturatedCondition 2 (finsuppMembership t)) ∧
  (∀ x, (∀ i ≤ 2, (derivative^[i] (finsuppMembership t)).eval x = 0) → t = 0 ∧ x = 0) ∧
    ∃ i ≤ 2, (derivative^[i] (reflect 6 (finsuppMembership t))).eval 0 ≠ 0

def IsCompactIndLinearIndependentYData : Prop := ∀ (L : Type) [Field L] (D : Derivation ℤ L L) (O : ValuationSubring L) (t : ℤ) (x y : L), y ≠ 0 →
  y ^ 2 = aeval x (finsuppMembership t) → O.valuation 6 = 1 → O.valuation t < 1 → O.valuation x < 1 → ValuationSubringAlgebraMapCondition_2 O D x y (x / y * D x)

def DerivationValuationSubringCondition_5 : Prop := ∃ R : ℕ, R ≠ 0 ∧ ∀ (t : ℤ) (L : Type) [Field L] (D : Derivation ℤ L L)
  (O : ValuationSubring L) (x y : L), t % 12 = 1 → y ≠ 0 → y ^ 2 = aeval x (finsuppMembership t) →
    ValuationSubringAlgebraMapCondition_2 O D x y (R * x / y * D x) ∧ (O.valuation t = 1 → ValuationSubringAlgebraMapCondition_2 O D x y (R / y * D x))

def FinsuppMembershipCondition : Prop := ∃ c t₀ : ℕ, c ≠ 0 ∧ ∀ t : ℕ, t₀ ≤ t → 4 * eNNRealLeMetric (C (t / c : ℂ) * (X - 1)) (finsuppMembership (t : ℂ)) ≤ 1

def AevalFinsuppMembershipCondition : Prop := ∀ (t : ℕ) (a : ℚ), 13 ≤ t → a = (3 * t ^ 2 + 6 * t - 1) / (4 * (t ^ 2 - 1)) →
  (∃ b : ℚ, b ≠ 0 ∧ b ^ 2 = aeval a (finsuppMembership (t : ℤ))) ∧ |a| ≤ 1 ∧ 1 / 8 ≤ |a - 1| ∧ 2 * Real.log t - 5 ≤ logHeight₁ a

def NumberFieldFinrankCondition_249 : Prop := ∀ (e r : ℕ) (G : ℤ[X]) (N : ℤ) (α β B : ℝ), N ≠ 0 → AlgebraicNumbersFixedClassesPadic (e + 1) G N →
  NumberFieldFinrankCondition_49 (e + 1) r α β B → ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (a b : F), finrank ℚ F ≤ r →
    b ≠ 0 → b ^ 2 = aeval a G → e * logHeight₁ a ≤ β * Real.log |(NumberField.discr F : ℝ)| + c

def ElimCondition_2 : Prop := AlgebraicNumbersFixedClassesPadic 2 (X ^ 6 - 2) 6 ∧ ∀ r : ℕ, 0 < r → AlgebraicNumbersFixedClassesPadic (2 * r - 1) (expSymEqLogBound.comp (X ^ r)) (930 * r)

def IsSquareDenCondition : Prop := ∀ M : ℝ, (∃ u v : ℚ, v ≠ 0 ∧ v ^ 2 = u ^ 3 - 2 ∧ IsSquare u.den ∧ M ≤ logHeight₁ u) ∧
  ∃ z v : ℚ, v ≠ 0 ∧ v ^ 2 = aeval z expSymEqLogBound ∧ M ≤ logHeight₁ z

def NumberFieldFinrankCondition_69 : Prop := ∀ (z : ℚ) (r : ℕ), 0 < r → ∃ (F : Type) (_ : Field F) (_ : NumberField F) (θ : F),
  θ ^ r = z ∧ ℚ⟮θ⟯ = ⊤ ∧ finrank ℚ F ≤ r ∧ r * logHeight₁ θ = finrank ℚ F * logHeight₁ z

def ComputableMvPolynomialCondition : Prop := ∀ (F : Type) [Field F] [NumberField F] (θ : F), ℚ⟮θ⟯ = ⊤ →
  Real.log |(NumberField.discr F : ℝ)| ≤ (2 * finrank ℚ F - 2) * logHeight₁ θ + finrank ℚ F ^ 2

def NumberFieldIsSquareCondition : Prop := ∀ (F : Type) [Field F] [NumberField F] (θ : F) (u : ℚ), ℚ⟮θ⟯ = ⊤ → θ ^ 2 = u →
  IsSquare u.den → finrank ℚ F = 2 → Real.log |(NumberField.discr F : ℝ)| ≤ logHeight₁ u + 2

structure DegreeMvPolynomialCondition : Prop where
  closure : ValuationSubringIdealCondition_2
  haveIPrime : NumberFieldPlaceCondition
  dimensionInProof_3 : OrderCondition_3
  cardLeDistBound : IsIntegrallyClosedCondition
  placeDistinct : SchemeSettingImpl
  degreeLeGenus : LaurentSeriesOrderTheory.CastPosDefCondition

def EvalConditionSubalgebraCondition_4 : Prop := SubMatrixLowRelEqCases → EvalCondition_7
def EvalConditionSubalgebraCondition_2 : Prop := DegreeMvPolynomialCondition → SubMatrixLowRelEqCases → EvalCondition_7 → ReflectSeparableCondition → PerfectFieldCondition
def MatrixFilterConditionCondition : Prop := ArithmeticCondition_262 → SubMatrixLowRelEqCases → PerfectFieldCondition → InlConditionLamCondition
def SubalgebraConditionEvalCondition : Prop := DegreeMvPolynomialCondition → DerivationLaurentSeriesCondition → ReflectSeparableCondition → DerivationValuationSubringCondition → SubalgebraCoeffCondition
def SubalgebraConditionCondition : Prop := DegreeMvPolynomialCondition → DerivationLaurentSeriesCondition → SubMatrixLowRelEqCases → MeasurableSetAnalyticAtCondition → SubalgebraCondition_4
def EvalConditionSubalgebraCondition_3 : Prop :=
  DegreeMvPolynomialCondition → ArithmeticCondition_262 → EvalCondition_7 → PerfectFieldCondition → InlConditionLamCondition → DerivationLaurentSeriesCondition → SubalgebraCoeffCondition → SubalgebraCondition_4 → NumberFieldFinitePlaceCondition_31 → HeightBelowInProof
def HeightBelowElimConditionCondition_3 : Prop := ReflectSeparableCondition → IsAlgClosedSubringCondition → DerivationValuationSubringCondition → SpecAlgebraicClosureCarrier → FinsuppMembershipDerivativeCondition → IsCompactIndLinearIndependentYData → DerivationValuationSubringCondition_5
def HeightBelowElimConditionCondition : Prop := NumberFieldFinitePlaceCondition_36 → HeightBelowInProof → FinsuppMembershipDerivativeCondition → DerivationValuationSubringCondition_5 → FinsuppMembershipCondition → AevalFinsuppMembershipCondition → NumberFieldInjectiveCondition
def HeightBelowElimConditionCondition_2 : Prop := ReflectSeparableCondition → IsAlgClosedSubringCondition → DerivationValuationSubringCondition → SubalgebraIsFractionRingCondition_4 → NumberFieldFinitePlaceCondition_36 → HeightBelowInProof → NumberFieldFinrankCondition_249
def ElimConditionCondition_2 : Prop :=
  NumberFieldFinrankCondition_249 → ElimCondition_2 → IsSquareDenCondition → NumberFieldFinrankCondition_69 → ComputableMvPolynomialCondition → NumberFieldIsSquareCondition → ArithmeticCondition_229

theorem computableCurves (e : DegreeMvPolynomialCondition) (detIdentity_2 : ArithmeticCondition_262) (inlEqMvPolynomial : SubMatrixLowRelEqCases) (exp : EvalConditionSubalgebraCondition_4) (rev : ReflectSeparableCondition)
    (gen : EvalConditionSubalgebraCondition_2) (red : MatrixFilterConditionCondition) (powEqZero_6 : DerivationLaurentSeriesCondition) (idealMembership : IsAlgClosedSubringCondition) (res : DerivationValuationSubringCondition) (inrGt_2 : SubalgebraConditionEvalCondition)
    (pullInProof_26 : MeasurableSetAnalyticAtCondition) (matrixLoc : SubalgebraConditionCondition) (fin : SubalgebraIsFractionRingCondition_4) (sum : NumberFieldFinitePlaceCondition_31) (isAlgebraicIff_2 : NumberFieldFinitePlaceCondition_36) (low : EvalConditionSubalgebraCondition_3)
    (measureTor : SpecAlgebraicClosureCarrier) (reflectMap_2 : FinsuppMembershipDerivativeCondition) (spanBoundLeK : IsCompactIndLinearIndependentYData) (log : HeightBelowElimConditionCondition_3) (evalEqZero_3 : FinsuppMembershipCondition) (arithmeticActionDen : AevalFinsuppMembershipCondition)
    (one : HeightBelowElimConditionCondition) (fix : HeightBelowElimConditionCondition_2) (evalEqFderiv : ElimCondition_2) (fixInProof_4 : IsSquareDenCondition) (aevalIdentity_12 : NumberFieldFinrankCondition_69)
    (finSuccEquivGtScalarColumnImage : ComputableMvPolynomialCondition) (isHomogeneousEqPow_4 : NumberFieldIsSquareCondition) (two : ElimConditionCondition_2) : NumberFieldInjectiveCondition ∧ ArithmeticCondition_229 :=
  have g := gen e inlEqMvPolynomial (exp inlEqMvPolynomial) rev
  have h := low e detIdentity_2 (exp inlEqMvPolynomial) g (red detIdentity_2 inlEqMvPolynomial g) powEqZero_6 (inrGt_2 e powEqZero_6 rev res) (matrixLoc e powEqZero_6 inlEqMvPolynomial pullInProof_26) sum
  ⟨one isAlgebraicIff_2 h reflectMap_2 (log rev idealMembership res measureTor reflectMap_2 spanBoundLeK) evalEqZero_3 arithmeticActionDen, two (fix rev idealMembership res fin isAlgebraicIff_2 h) evalEqFderiv fixInProof_4 aevalIdentity_12 finSuccEquivGtScalarColumnImage isHomogeneousEqPow_4⟩

end Arithmetic.MilnorWood.SharpnessExamples
