module
public import P.EffectiveVojtaInequality.RestrictionOfScalars.AtMostFinrankCondition
public import P.EffectiveVojtaInequality.UltrafilterFrames.TowerConstants
public import P.EffectiveVojtaInequality.RestrictionOfScalars.NumberFieldPolynomialCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.TorsionImpl
open NumberField Module AbcStatement Filter Polynomial Arithmetic.V.UltrafilterLogDerivatives Arithmetic.V.UltrafilterLogDerivatives.mvPolynomialMatrix

def UnivFilterCondition_3 {n : ℕ} {F : Type} [Field F] (π : Fin n → Fin n) (y : Fin n → F) : Prop :=
  ∀ a, ∑ b ∈ Finset.univ.filter fun b => π b = a, y b = 0

def PrimeIsIntegralCondition (m : ℕ) (x : ℂ) : Prop := ∀ (R : ℚ[X]) (q k : ℕ), q.Prime → ¬ q ∣ m →
  IsIntegral ℤ (aeval x R ^ (k + 1) / q) → IsIntegral ℤ (aeval x R / q)

structure SizeIntermediateFieldCondition {n : ℕ} (m : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (z : Fin (n + 1) → ℂ) : Prop where
  integral : IsIntegral ℤ (z 0)
  conjugate : ∀ x : ℂ, aeval x (minpoly ℚ (z 0)) = 0 ↔ ∃ b, z b = x
  fibre : UnivFilterCondition_3 π z
  ne : z 0 ≠ 0
  least : ∀ R : ℚ[X], IsIntegral ℤ (aeval (z 0) R) → (UnivFilterCondition_3 π fun b => aeval (z b) R) →
    ‖fun b => aeval (z b) R‖ < ‖z‖ → aeval (z 0) R = 0
  radical : PrimeIsIntegralCondition m (z 0)

structure FinitePlaceDistIdentityCondition {n k : ℕ} (π : Fin (n + 1) → Fin (n + 1)) (δ c J : ℝ) (m : ℕ)
    (z : Option (Fin k) → Fin (n + 1) → ℂ) : Prop where
  modulus : 0 < m ∧ (m : ℝ) ≤ Real.exp J
  minimal : ∀ j, SizeIntermediateFieldCondition m π (z j)
  size : ∀ j, ‖z j‖ ≤ Real.exp (c * J)
  close : ∀ j, ‖z (some j) - z none‖ ≤ Real.exp (-δ * J) * ‖z (some j)‖

def MvPolynomialTotalDegreeCondition_49 {k : ℕ} (ρ : ℕ → ℝ) (e : ℕ) (J : ℝ) (t : Fin k → ℂ) : Prop := ∀ P : MvPolynomial (Fin k) ℤ,
  P.totalDegree ≤ e → (∀ a, |(P.coeff a : ℝ)| ≤ Real.exp (ρ P.totalDegree * J)) → MvPolynomial.aeval t P = 0 → P = 0

def ExpCardCondition_6 : Prop := ∀ k : ℕ, ∀ δ > (0 : ℝ), ∃ ρ : ℕ → ℝ, (∀ r, 0 < ρ r) ∧ ∀ e : ℕ, ∃ J₀ : ℝ, ∀ J ≥ J₀,
  ∀ T : Finset ℂ, Real.exp (δ * J) ≤ T.card → ∃ t : Fin k → ℂ, (∀ j, t j ∈ T) ∧ MvPolynomialTotalDegreeCondition_49 ρ e J t

def TopologicalSpaceSpaceCondition_7 : Prop := ∀ (n r : ℕ) (s : ℝ), 0 < s → ∃ cell : (Fin n → ℂ) → Fin ((4 * r + 1) ^ (2 * n)),
  ∀ y y', ‖y‖ ≤ r * s → ‖y'‖ ≤ r * s → cell y = cell y' → ‖y - y'‖ < s

def CharZeroDerivationCondition_42 : Prop := ∀ (K K₁ : Type) [Field K] [CharZero K] [Field K₁] [CharZero K₁] [Algebra K K₁]
  (D : Derivation ℚ K K) (D₁ : Derivation ℚ K₁ K₁) (h : K[X]),
  (∀ f, D₁ (algebraMap K K₁ f) = algebraMap K K₁ (D f)) → Irreducible h →
    ∃ R : K[X], ∀ y : K₁, aeval y h = 0 → D₁ y = aeval y R

def CharZeroTowerConstantsCondition_2 : Prop := ∀ (K K₁ : Type) [Field K] [CharZero K] [Field K₁] [CharZero K₁] [Algebra K K₁] (s k : ℕ)
  (𝒯 : TowerConstantsImpl K K₁ s) (t : Fin k → K₁),
  (∀ P : MvPolynomial (Fin k) K, (∀ a, P.coeff a ∈ 𝒯.κ) → MvPolynomial.aeval t P = 0 → P = 0) →
    LinearIndependent K₁ fun j a => 𝒯.D a (t j)

def NumberFieldPrimeCondition_13 : Prop := ∀ (F : Type) [Field F] [NumberField F] (τ : F →+* ℂ) (m q : ℕ) (x : F) (R : ℚ[X]),
  PrimeIsIntegralCondition m (τ x) → q.Prime → ¬ q ∣ m → (∀ w : FinitePlace F, w (q : F) < 1 → w (q * aeval x R) < 1) →
    ∀ w : FinitePlace F, w (q : F) < 1 → w (aeval x R) ≤ 1

def PrimesZModCondition_2 : Prop := ∀ (Φ : Type) [Fintype Φ] (k m N : ℕ) (E : Finset Nat.Primes) (Λ : ℝ) (f : Φ → ℚ)
  (μ : Φ → Fin k → ℚ), 0 < m → 0 < N → (∀ φ, f φ ≠ 0) → (∀ q : Nat.Primes, (q : ℕ) ∣ N → q ∈ E) → ExpPrimesCondition E Λ f μ →
    ∃ cl : (Fin k → ℤ) →+ ZMod m, ∀ (F : Type) [Field F] [NumberField F] (τ : F →+* ℂ) (x : F) (R : Fin k → ℚ[X]),
      x ≠ 0 → IsIntegral ℤ x → PrimeIsIntegralCondition m (τ x) →
      (InfinitePlaceFinitePlaceCondition N x (fun r => aeval x (R r) / x) (fun φ => (f φ : F)) fun φ r => (μ φ r : F)) →
      (InfinitePlaceFinitePlaceCondition N (1 + x) (fun r => aeval x (R r) / (1 + x)) (fun φ => (f φ : F)) fun φ r => (μ φ r : F)) →
      ∀ v, cl v = 0 → IsIntegral ℤ (N * ∑ r, v r * aeval x (R r))

def MvPolynomialCondition_7 : Prop := ∀ (n k N M : ℕ) (δ : ℝ), 0 < δ → 0 < N → 3 + 3 * (n + 1) * δ ≤ k * δ → ∃ J₀ : ℝ, ∀ J ≥ J₀,
  ∀ (F Φ : Type) [Field F] [NumberField F] [Fintype Φ] (τ : F →+* ℂ) (π : Fin (n + 1) → Fin (n + 1)) (c : ℝ) (m : ℕ)
    (x : Option (Fin k) → Fin (n + 1) → F) (R : Fin k → Option (Fin k) → ℚ[X]) (E : Finset Nat.Primes) (f : Φ → ℚ)
    (μ : Φ → Fin k → ℚ), Fintype.card Φ ≤ M → (FinitePlaceDistIdentityCondition π δ c J m fun j b => τ (x j b)) → (∀ φ, f φ ≠ 0) →
    (∀ q : Nat.Primes, (q : ℕ) ∣ N → q ∈ E) → ExpPrimesCondition E (δ * J / 8) f μ →
    (∀ r j, UnivFilterCondition_3 π fun b => aeval (x j b) (R r j)) →
    (∀ j b, (InfinitePlaceFinitePlaceCondition N (x j b) (fun r => aeval (x j b) (R r j) / x j b) (fun φ => (f φ : F)) fun φ r => (μ φ r : F)) ∧
      (InfinitePlaceFinitePlaceCondition N (1 + x j b) (fun r => aeval (x j b) (R r j) / (1 + x j b)) (fun φ => (f φ : F))
        fun φ r => (μ φ r : F)) ∧
      ∃ ℓ : Fin k → F, (∀ r, aeval (x j b) (R r j) - aeval (x none b) (R r none) = (x j b - x none b) * ℓ r) ∧
        InfinitePlaceFinitePlaceCondition N (x j b - x none b) ℓ (fun φ => (f φ : F)) fun φ r => (μ φ r : F)) →
    (Matrix.of fun r j => aeval (x (some j) 0) (R r (some j))).det = 0

structure FieldNumberFieldNumberFieldData {n : ℕ} (k : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (δ c : ℝ) (ρ : ℕ → ℝ) : Type 1 where
  𝒮 : UltrafilterTendstoTendstoCharZero
  F : ℕ → Type
  [field : ∀ i, Field (F i)]
  [numberField : ∀ i, NumberField (F i)]
  d : ℕ
  degree : ∀ i, finrank ℚ (F i) = d
  𝔸 : UltrafilterNumberFieldFieldCharData 𝒮.U 𝒮.J F
  τ : ∀ i, F i →+* ℂ
  x : Option (Fin k) → Fin (n + 1) → 𝔸.L
  cluster : ∀ᶠ i in 𝒮.U, ∃ m, FinitePlaceDistIdentityCondition π δ c (𝒮.J i) m fun j b => τ i (𝔸.val i (x j b))
  hGt_8 : ∀ e, ∀ᶠ i in 𝒮.U, MvPolynomialTotalDegreeCondition_49 ρ e (𝒮.J i) fun j => τ i (𝔸.val i (x (some j) 0))

attribute [instance] FieldNumberFieldNumberFieldData.field FieldNumberFieldNumberFieldData.numberField

def MvPolynomialParCondition_2 : Prop := ∀ (n k : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (δ c : ℝ) (ρ : ℕ → ℝ)
  (Z : FieldNumberFieldNumberFieldData k π δ c ρ) (j : Z.𝒮.𝔸.L →+* Z.𝔸.L), (∀ r, 0 < ρ r) →
  (∀ y, ∀ᶠ i in Z.𝒮.U, Z.𝔸.val i (j y) = (Z.𝒮.𝔸.val i y : ℚ)) → ∀ P : MvPolynomial (Fin k) Z.𝒮.𝔸.L,
    (∀ a, Z.𝒮.𝔸.CharZeroCondition (P.coeff a)) → MvPolynomial.eval₂ j (fun r => Z.x (some r) 0) P = 0 → P = 0

def MvPolynomialParCondition : Prop := ∀ (n k : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (δ c : ℝ) (ρ : ℕ → ℝ), 0 < δ → (∀ r, 0 < ρ r) →
  3 + 3 * (n + 1) * δ ≤ k * δ → IsEmpty (FieldNumberFieldNumberFieldData k π δ c ρ)

def ArithmeticTorsionCondition_2 : Prop := ∀ (n k : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (δ c : ℝ) (ρ : ℕ → ℝ), 0 < δ →
  (∀ r, 0 < ρ r) → 3 + 3 * (n + 1) * δ ≤ k * δ → ∃ e : ℕ, ∀ J ≥ (e : ℝ), ∀ (m : ℕ)
    (z : Option (Fin k) → Fin (n + 1) → ℂ), FinitePlaceDistIdentityCondition π δ c J m z → ¬ MvPolynomialTotalDegreeCondition_49 ρ e J fun j => z (some j) 0

def ExpCardCondition_7 : Prop := ∀ (n : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (c : ℝ), ∀ ε > (0 : ℝ), ∃ J₀ : ℝ, ∀ J ≥ J₀,
  ∀ (m : ℕ) (T : Finset ℂ), 0 < m → (m : ℝ) ≤ Real.exp J →
    (∀ t ∈ T, ∃ z, SizeIntermediateFieldCondition m π z ∧ ‖z‖ ≤ Real.exp (c * J) ∧ z 0 = t) → (T.card : ℝ) ≤ Real.exp (ε * J)

def NumberFieldPrimeCondition_9 : Prop := ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (m : ℕ) (x : K),
  (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∣ m) → PrimeIsIntegralCondition m (σ x)

def NumberFieldFinrankCondition_134 : Prop := ∀ n : ℕ, ∃ c : ℝ, ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (m : ℕ),
  finrank ℚ K = n + 1 → (∀ x, PrimeIsIntegralCondition m (σ x)) → ∃ α : (Fin (n + 1) → Fin (n + 1)) → K,
    IntermediateField.adjoin ℚ (Set.range α) = ⊤ ∧ ∀ π, α π = 0 ∨
      ∃ z, SizeIntermediateFieldCondition m π z ∧ ‖z‖ ≤ Real.exp (c * (1 + Real.log |(discr K : ℝ)|)) ∧ z 0 = σ (α π)

def ArithmeticTorsionCondition : Prop := DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_5 → ContinuousDifferentiableAtCondition.CharZeroIntermediateFieldCondition_6 → CharZeroTowerConstantsCondition_2
def ArithmeticTorsionCondition_3 : Prop := NumberFieldFinitePlaceCondition_4 → NumberFieldPrimeCondition_13 → PrimesZModCondition_2
def TorsionChoiceCondition : Prop := TopologicalSpaceSpaceCondition_7 → PrimesZModCondition_2 → MvPolynomialCondition_7
def TorsionChoiceCondition_3 : Prop := ContinuousDifferentiableAtCondition.DerivationValuationCondition → MvPolynomialParCondition_2
def TorsionChoiceCondition_2 : Prop := ContinuousDifferentiableAtCondition.DerivationValuationCondition → ContinuousDifferentiableAtCondition.UltrafilterNumberFieldCondition_2 → UltrafilterNumberFieldCondition_3 → EtaleCoordinatesCharZeroCondition → CharZeroTowerConstantsCondition →
  EtaleCoordinatesPrimesCondition → CharZeroDerivationCondition_42 → CharZeroTowerConstantsCondition_2 → MvPolynomialParCondition_2 → MvPolynomialCondition_7 → MvPolynomialParCondition
def CountingFieldsCondition_9 : Prop := UltrafilterNumberFieldCondition → MvPolynomialParCondition → ArithmeticTorsionCondition_2
def CountingFieldsCondition_8 : Prop := TopologicalSpaceSpaceCondition_7 → ExpCardCondition_6 → ArithmeticTorsionCondition_2 → ExpCardCondition_7
def CountingFieldsCondition_10 : Prop := NumberFieldFinrankCondition_95 → NumberFieldFinrankCondition_134
def CountingFieldsCondition_7 : Prop := NumberFieldPrimeCondition_9 → NumberFieldFinrankCondition_134 → ExpCardCondition_7 → CountingFields.AtMostFinrankCondition_3

theorem countingFields (dual : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_5) (expansion : ContinuousDifferentiableAtCondition.CharZeroIntermediateFieldCondition_6) (values : ContinuousDifferentiableAtCondition.DerivationValuationCondition)
    (points : ContinuousDifferentiableAtCondition.UltrafilterNumberFieldCondition_2) (ambientImpl : UltrafilterNumberFieldCondition) (isAlgebraicAdjoin : UltrafilterNumberFieldCondition_3) (towerImpl : EtaleCoordinatesCharZeroCondition)
    (logBound_33 : CharZeroTowerConstantsCondition) (pole : EtaleCoordinatesPrimesCondition) (maximalIdealEqLog : NumberFieldFinitePlaceCondition_4) (theta : NumberFieldFinrankCondition_95)
    (choice : ExpCardCondition_6) (diamondInProof_12 : TopologicalSpaceSpaceCondition_7) (derivative : CharZeroDerivationCondition_42) (radical : NumberFieldPrimeCondition_13)
    (discriminant : NumberFieldPrimeCondition_9) (rank : ArithmeticTorsionCondition) (mvPolynomialInProof_103 : ArithmeticTorsionCondition_3)
    (parInProof_22 : TorsionChoiceCondition) (castNonnegDivNonneg : TorsionChoiceCondition_3) (sequence : TorsionChoiceCondition_2) (relation : CountingFieldsCondition_9)
    (count : CountingFieldsCondition_8) (generated : CountingFieldsCondition_10) (core : CountingFieldsCondition_7) : CountingFields.AtMostFinrankCondition_3 :=
  core discriminant (generated theta) (count diamondInProof_12 choice (relation ambientImpl (sequence values points isAlgebraicAdjoin towerImpl
    logBound_33 pole derivative (rank dual expansion) (castNonnegDivNonneg values) (parInProof_22 diamondInProof_12 (mvPolynomialInProof_103 maximalIdealEqLog radical)))))

end Arithmetic.V.TorsionImpl
