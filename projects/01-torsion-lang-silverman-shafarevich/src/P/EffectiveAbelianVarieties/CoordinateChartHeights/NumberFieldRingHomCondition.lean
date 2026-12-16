import P.EffectiveAbelianVarieties.TraceHeightBounds.FactorialCondition
import P.EffectiveAbelianVarieties.CoordinateChartHeights.ValuationCondition
import P.EffectiveAbelianVarieties.RiemannForms.ComputableNumberFieldCondition

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K GaloisIsCommMonObjOfIsProperOfTheory AlgebraicGeometry Matrix Height Module NumberField

structure ChartOpensParameterLinearData {K : snocLast} (A : OverSpecGrpGaloisData K) (σ : K →+* ℂ) (g k N m : ℕ) where
  chartImpl : A.X.left.Opens
  parameter : Fin g → Γ(A.X.left, chartImpl)
  exp : (Fin g → ℂ) →+ Pt A σ
  Ω : Matrix (Fin g) (Fin g) ℂ
  linear : Matrix (Fin g) (Fin g) ℂ
  valuationConditionIff : MatrixLinearIndependentCondition A.X (Fin m)
  form : Fin m → V (Fin g) → ℂ
  dim_eq : dim A = g
  parameterExp : OpensSurjSurjectiveData parameter exp
  pNeEval : subringMvPolynomial Ω
  det_ne_zero : linear.det ≠ 0
  ne_zero : k ≠ 0
  kernel : ∀ v, exp (linear *ᵥ v) = 0 → v ∈ addSubgroupInProof_3 Ω
  exponent : ∀ v ∈ addSubgroupInProof_3 Ω, k • exp (linear *ᵥ v) = 0
  subalgebraBall : ∀ l, OpensDifferentiableAtToMulData Ω (N ^ 2 : ℕ) (form l)
  periodic : ∀ l x, exp (linear *ᵥ mapsToIdentity Ω x) = 0 → algebraicIndependentEqZero (N ^ 2 : ℕ) x (form l) = form l
  genInProof : ∀ b, (fun x => valuationIdentity_4 N Ω ((N : ℝ) • x) b) ∈ Submodule.span ℂ (Set.range form)
  valueIdentity : ∀ x, valuationConditionIff.AevalIdentityCondition (exp (linear *ᵥ mapsToIdentity Ω x)).xIdentity_2 (form · x)

def FilterAtTopCondition_3 {K ι : Type} [Field K] [NumberField K] (z : ℕ → ι → K) (η : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ j : ℕ in Filter.atTop, logHeight (z j) ≤ (η + ε) * j ^ 2

def NumberFieldRingHomCondition_2 (g k N d c : ℕ) (p : ℤ → Prop) : Prop := ∀ (K : snocLast) [NumberField K] (A : OverSpecGrpGaloisData K) σ m
  (X : ChartOpensParameterLinearData A σ g k N m) (P : Pt A (RingHom.id K)) (z : ℕ → Fin m → K) (η : ℝ), finrank ℚ K ≤ d →
  p (discr K) → OpensXIdentityCondition P → (∀ j, X.valuationConditionIff.AevalIdentityCondition (j • P).xIdentity_2 (z j)) → FilterAtTopCondition_3 z η →
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ) (y : _ → L),
    IdealSpanCondition i y (intermediateFieldInProof_3 N X.Ω) ∧ finrank ℚ L ≤ c ∧ 1 + logHeight y ≤ c * η

def FactorialCondition_6 (g N : ℕ) : Prop := g ≠ 0 ∧ 2 * factorialInProof g ≤ N ∧ 16 ∣ N

def ValuationFactorialConditionCondition : Prop :=
  (IsWeightedHomogeneousLogHeightTheory.valuationInProof → ∀ g k N n, FactorialCondition_6 g N → ∃ c, NumberFieldRingHomCondition_2 g k N n c (·.natAbs ≤ n)) ∧
  (IsWeightedHomogeneousLogHeightTheory.ComputableCondition → ∃ c : ℕ → ℕ, Computable c ∧ ∀ g k N n, g + k + N ≤ n → FactorialCondition_6 g N →
    NumberFieldRingHomCondition_2 g k N n (c n) (·.natAbs ≤ n)) ∧
  (IsWeightedHomogeneousLogHeightTheory.PderivCondition → ∀ g k N d, FactorialCondition_6 g N → ∃ c, NumberFieldRingHomCondition_2 g k N d c fun _ => True)

def NumberFieldAlgebraicNumbersCondition_16 : Prop := ∀ (K : snocLast) [NumberField K] (A : OverSpecGrpGaloisData K) (e : AlgebraicNumbers →+* ℂ) g (F : AlgebraicNumbersChartOpensComplex A e g) χ E
  k N, AlgebraicNumbersCondition_2 χ → MatrixAlternatingPosDefComplexData F.complex E k → k ≠ 0 → (∀ s, ComplexCondition (F.law s) (χ s) E E) → N ≠ 0 →
  16 ∣ N → ∃ m, Nonempty (ChartOpensParameterLinearData A (e.comp (algebraMap K AlgebraicNumbers)) g k N m)

def NumberFieldRingHomCondition : Prop := ∀ (K : snocLast) [NumberField K] (A : OverSpecGrpGaloisData K) σ g k N m (X : ChartOpensParameterLinearData A σ g k N m)
  (P : Pt A (RingHom.id K)), N ≠ 0 → 16 ∣ N → OpensXIdentityCondition P →
  ∃ z : ℕ → Fin m → K, (∀ j, X.valuationConditionIff.AevalIdentityCondition (j • P).xIdentity_2 (z j)) ∧ ∃ η, FilterAtTopCondition_3 z η

def NumberFieldRingHomCondition_3 : Prop := ∀ N, N ≠ 0 → 16 ∣ N → ∃ (K : snocLast) (_ : NumberField K) (A : OverSpecGrpGaloisData K) (σ : _) (m : ℕ)
  (_ : ChartOpensParameterLinearData A σ 1 1 N m) (P : Pt A (RingHom.id K)), OpensXIdentityCondition P

end ExplicitAbelianVarieties
