module
public import P.DiophantineApplications.CurveFunctionFields.Smooth
public import P.DiophantineApplications.AbcStatementSettings.Local
public import P.DiophantineApplications.ConsecutiveSquareValues.CorollariesCondition

@[expose] public section

noncomputable section
namespace Corollaries.IsSquareCosphericalTheory
open NumberField IsDedekindDomain Module Real AbcStatement IntermediateField
open Corollaries.Curves Corollaries.CharZeroTrdegCondition

def EuclideanSpaceEncardCondition_9 : Prop := ∃ N : ℕ, ∀ S : Set (EuclideanSpace ℝ (Fin 2)), IsRationalDistanceSet S → N < S.encard →
  ∃ T ⊆ S, (S \ T).encard ≤ 4 ∧ (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T)

def EuclideanSpaceEncardCondition_8 : Prop := ∃ N : ℕ, ∀ S : Set (EuclideanSpace ℝ (Fin 2)), IsRationalDistanceSet S →
  (∀ T ⊆ S, T.encard = 3 → ¬ Collinear ℝ T) → (∀ T ⊆ S, T.encard = 4 → ¬ EuclideanGeometry.Cospherical T) →
    S.encard ≤ N

def CMFieldPropertiesRangeSumCondition : Prop := IdealMvPolynomialCondition_32 encardInProof_3 → NumberFieldFinrankCondition_182 → NumberFieldFinrankCondition_33 → EuclideanSpaceEncardCondition_9 ∧ EuclideanSpaceEncardCondition_8

section Defs
variable {K : Type} [Field K] [NumberField K]

def CorollariesCondition_28 (σ : K ≃ₐ[ℚ] K) (S : Set K) : Prop := ∀ z ∈ S, ∀ w ∈ S, ∃ q : ℚ, (z - w) * σ (z - w) = (q : K) ^ 2

def EncardCondition (σ : K ≃ₐ[ℚ] K) (S : Set K) (B : ℕ) : Prop := ∀ a b c d : K, (a, b, c, d) ≠ (0, 0, 0, 0) →
  {z ∈ S | a * z * σ z + b * z + c * σ z + d = 0}.encard ≤ B

def mvPolynomialGtBit (a b c z : K) : K := (a - c) * (z - b) / ((a - b) * (z - c))

def eNNRealLeMetric {N : ℕ} (e e' : Fin N → K) (Q : HeightOneSpectrum (𝓞 K) → Prop) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : ValuationCondition_4 e v ∧ ValuationCondition_4 e' v ∧ Q v), log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ K

def integralIdentityCoeffIdentity {N : ℕ} (e e' : Fin N → K) (x : K) : ℝ := logHeightFinrank_4 (encardInProof_2 e x) -
  eNNRealLeMetric e e' fun v => 1 < v.valuation K x ∨ ∃ a, v.valuation K (x - e a) < 1

def valuationWithZero {N : ℕ} (e e' : Fin N → K) (x : K) : ℝ :=
  eNNRealLeMetric e e' fun v => ∃ a, v.valuation K (x - e a) = WithZero.exp (-1 : ℤ)
end Defs

def NumberFieldFinrankCondition_354 : Prop := ∀ B, ∃ N : ℕ, ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K),
  finrank ℚ K = 2 → σ ≠ 1 → CorollariesCondition_28 σ S → EncardCondition σ S B → S.encard ≤ N

def FrameIccCondition : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K) (a b c : K),
  a ≠ b → a ≠ c → b ≠ c → Set.InjOn (mvPolynomialGtBit a b c) {c}ᶜ ∧
    (∀ z, z ≠ c → ht z ≤ ht (mvPolynomialGtBit a b c z) + C * (1 + ht a + ht b + ht c)) ∧
    (∀ a' b' c' z, a' ≠ c → b' ≠ c → c' ≠ c → z ≠ c →
      mvPolynomialGtBit (mvPolynomialGtBit a b c a') (mvPolynomialGtBit a b c b') (mvPolynomialGtBit a b c c') (mvPolynomialGtBit a b c z) = mvPolynomialGtBit a' b' c' z) ∧
    (a ∈ S → b ∈ S → c ∈ S → CorollariesCondition_28 σ S → CorollariesCondition_28 σ (mvPolynomialGtBit a b c '' (S \ {c}))) ∧
    ∀ B, EncardCondition σ S B → EncardCondition σ (mvPolynomialGtBit a b c '' (S \ {c})) B

def NumberFieldFinrankCondition_368 : Prop := ∃ C : ℝ, ∀ (a M : ℕ), 4 * M ≤ (a + 1) ^ 2 → ∃ C' : ℝ, ∀ (K : Type) [Field K] [NumberField K]
  (σ : K ≃ₐ[ℚ] K) (e : Fin M → K) (J : ℝ), finrank ℚ K = 2 → 0 ≤ J → (∀ i, ht (e i) ≤ J) →
    ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧ (∀ i, P.degreeOf i ≤ a) ∧ (∀ i, MvPolynomial.aeval ![e i, σ (e i)] P = 0) ∧
      ∀ z : K, ht (MvPolynomial.aeval ![z, σ z] P) ≤ C * a * (ht z + J) + C'

def NumberFieldMvPolynomialCondition_85 : Prop := ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (M : ℕ) (e : Fin M → K) (z : K)
  (P : MvPolynomial (Fin 2) ℤ), (∀ i, IsSquare ((z - e i) * σ (z - e i))) →
    (∀ i, MvPolynomial.aeval ![e i, σ (e i)] P = 0) → MvPolynomial.aeval ![z, σ z] P ≠ 0 →
      valuationWithZero e (σ ∘ e) z ≤ ht (MvPolynomial.aeval ![z, σ z] P) + ht z

def NumberFieldInjectiveCondition_3 : Prop := ∀ (K : Type) [Field K] [NumberField K] (M : ℕ) (e e' : Fin M → K) (x : K), 6 ≤ M →
  InjectiveCondition_2 e → (∀ a, x ≠ e a) → ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    ht (mvPolynomialGtBit (e a) (e b) (e c) x) ≤ integralIdentityCoeffIdentity e e' x + 3 * valuationWithZero e e' x / M + log 2

def NumberFieldFinrankCondition_369 : Prop := ∀ (M d : ℕ), ∀ η > (0 : ℝ), ∃ (R : ℕ) (C : ℝ), ∀ (K : Type) [Field K] [NumberField K]
  (e e' : Fin M → K) (T : Set K), finrank ℚ K = d → InjectiveCondition_2 e → InjectiveCondition_2 e' → R < T.encard →
    ∃ x ∈ T, (∀ a, x ≠ e a) ∧
      integralIdentityCoeffIdentity e e' x ≤ η * (ht x + encardInProof e + encardInProof e' + log |(discr K : ℝ)|) + C

def NumberFieldMvPolynomialCondition_9 : Prop := ∀ B, ∃ n N : ℕ, ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K),
  finrank ℚ K = 2 → CorollariesCondition_28 σ S → EncardCondition σ S B → N < S.encard →
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧ (∀ i, P.degreeOf i ≤ n) ∧
      {z ∈ mvPolynomialGtBit a b c '' (S \ {c}) | MvPolynomial.aeval ![z, σ z] P ≠ 0}.encard ≤ N

def PolynomialEvalEvalCondition_2 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (G : Polynomial (Polynomial k)) (t y : K)
  (a b : k), IsModel G t y → G.evalEval a b = 0 → G.derivative.evalEval a b ≠ 0 →
    ∃ (φ : K →ₐ[k] LaurentSeries k) (s : PowerSeries k), PowerSeries.constantCoeff s = b ∧ φ y = (s : LaurentSeries k) ∧
      φ t = ((PowerSeries.C a + PowerSeries.X : PowerSeries k) : LaurentSeries k)

def AtTopPullCondition : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K) (A : Finset k),
  IsCurveFunctionField k K → Transcendental k t → 2 * finrank k⟮t⟯ K < A.card →
    (∀ c ∈ A, ∃ (O : ValuationSubring K) (y : K), (∀ x : k, algebraMap k K x ∈ O) ∧ O.valuation y < 1 ∧
      O.valuation (t - algebraMap k K c) < O.valuation y) → 2 ≤ functionFieldGenus k K

def CharZeroPolynomialCondition_3 : Prop := ∀ n, ∃ c : ℕ, ∀ (k K E : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Field E]
  [Algebra k E] [Algebra K E] [IsScalarTower k K E] (G φ : Polynomial (Polynomial k)) (t y : K) (r : E),
    IsModel G t y → DegreeLe G n → DegreeLe φ n → IsCurveFunctionField k E → K⟮r⟯ = ⊤ →
      r ^ 2 = algebraMap K E (φ.eval₂ (Polynomial.aeval t : Polynomial k →ₐ[k] K).toRingHom y) → functionFieldGenus k E ≤ c

def NumberFieldPolynomialCondition_33 : Prop := ∀ n d, ∃ N : ℕ, ∀ (F : Type) [Field F] [NumberField F] (G : Polynomial (Polynomial F))
  (T : Set (F × F)), finrank ℚ F = d → Irreducible G → 2 ≤ G.natDegree → DegreeLe G n →
    (∀ p ∈ T, G.evalEval p.1 p.2 = 0) → (∀ p ∈ T, ∀ q ∈ T, IsSquare ((p.1 - q.1) * (p.2 - q.2))) → T.encard ≤ N

def EuclideanSpaceEncardCondition_7 : Prop := ∃ B : ℕ, ∀ S T : Set (EuclideanSpace ℝ (Fin 2)), IsRationalDistanceSet S → T ⊆ S → B < T.encard →
  (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T) →
    ∃ T' ⊆ S, (S \ T').encard ≤ 4 ∧ (Collinear ℝ T' ∨ EuclideanGeometry.Cospherical T')

def ArithmeticCondition_686 : Prop := NumberFieldInjectiveCondition_8 → NumberFieldInjectiveCondition_3
def ArithmeticCondition_670 : Prop := IdealMvPolynomialCondition_32 encardInProof_3 → NumberFieldInjectiveCondition_15 → NumberFieldFinrankCondition_369
def CardConditionCondition_7 : Prop := FrameIccCondition → NumberFieldFinrankCondition_368 → NumberFieldMvPolynomialCondition_85 → NumberFieldInjectiveCondition_3 → NumberFieldFinrankCondition_369 →
  Arithmetic.NumberFieldProjectivizationCondition.NumberFieldFinrankCondition_15 → Arithmetic.NumberFieldProjectivizationCondition.NumberFieldFinrankCondition_21 → NumberFieldMvPolynomialCondition_9
def CorollariesCondition_230 : Prop := CharZeroTranscendentalCondition → NumberFieldIsIntegralCondition → CharZeroLinearIndependentCondition → AtTopPullCondition
def CorollariesCondition_685 : Prop := NumberFieldIsIntegralCondition → CharZeroPolynomialCondition_3
def CorollariesCondition_549 : Prop := PolynomialEvalEvalCondition_2 → AtTopPullCondition → CharZeroPolynomialCondition_3 → NumberFieldFinrankCondition_33 → NumberFieldPolynomialCondition_33
def CorollariesCondition_533 : Prop := FrameIccCondition → NumberFieldMvPolynomialCondition_9 → NumberFieldPolynomialCondition_33 → NumberFieldFinrankCondition_354
def CorollariesCondition_656 : Prop := NumberFieldFinrankCondition_182 → EuclideanSpaceEncardCondition_7
def CorollariesCondition_690 : Prop := SqrtConditionCondition → NumberFieldStarRingEndCondition_3 → NumberFieldFinrankCondition_354 → EuclideanSpaceEncardCondition_7 → EuclideanSpaceEncardCondition_9
def CorollariesCondition_689 : Prop := EuclideanSpaceEncardCondition_9 → EuclideanSpaceEncardCondition_8

end Corollaries.IsSquareCosphericalTheory
