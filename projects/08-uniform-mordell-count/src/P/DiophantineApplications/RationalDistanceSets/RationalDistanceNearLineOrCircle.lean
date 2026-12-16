module
public import P.DiophantineApplications.RationalDistanceSets.CorollariesCondition
public import P.DiophantineApplications.PowerSeriesAtPoints.CorollariesIntegralCondition

@[expose] public section

noncomputable section
namespace Corollaries.IsSquareCosphericalTheory
open NumberField Module Real AbcStatement IntermediateField Arithmetic.V.EffectiveForm
open Corollaries.Curves Corollaries.CharZeroTrdegCondition Corollaries.ModelValuationSubringFieldAdjoinData

def RationalDistanceNearLineOrCircle (N : ℕ) : Prop := ∀ S : Set (EuclideanSpace ℝ (Fin 2)), IsRationalDistanceSet S → N < S.encard →
  ∃ T ⊆ S, (S \ T).encard ≤ 4 ∧ (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T)

def RationalDistanceGeneralPosition (N : ℕ) : Prop := ∀ S : Set (EuclideanSpace ℝ (Fin 2)), IsRationalDistanceSet S →
  (∀ T ⊆ S, T.encard = 3 → ¬ Collinear ℝ T) → (∀ T ⊆ S, T.encard = 4 → ¬ EuclideanGeometry.Cospherical T) →
    S.encard ≤ N

def CorollariesIntegralCondition : Prop := ∀ G G' : ℕ → ℕ, ClosedConditionDimCondition 1 G G' → CorollariesCondition_5 G → NumberFieldGenusCondition_2 G →
  NumberFieldGenusCondition G → RationalDistanceNearLineOrCircle (G' 0) ∧ RationalDistanceGeneralPosition (G' 0)

def GenusConditionPlaceCondition : Prop := ∀ (K : Type) [Field K] [NumberField K] (a b c z : K), a ≠ b → a ≠ c → b ≠ c → z ≠ c →
  ht z ≤ ht (mvPolynomialGtBit a b c z) + 10 * (1 + ht a + ht b + ht c)

def NumberFieldFinrankCondition_305 : Prop := ∀ (a M : ℕ), 4 * M ≤ (a + 1) ^ 2 → ∀ (K : Type) [Field K] [NumberField K]
  (σ : K ≃ₐ[ℚ] K) (e : Fin M → K) (J : ℝ), finrank ℚ K = 2 → 0 ≤ J → (∀ i, ht (e i) ≤ J) →
    ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧ (∀ i, P.degreeOf i ≤ a) ∧ (∀ i, MvPolynomial.aeval ![e i, σ (e i)] P = 0) ∧
      ∀ z : K, ht (MvPolynomial.aeval ![z, σ z] P) ≤ 100 * a * (1 + ht z + J)

def NumberFieldFinrankCondition_165 (G : ℕ → ℕ) : Prop := ∀ (k M : ℕ) (K : Type) [Field K] [NumberField K] (e e' : Fin M → K)
  (T : Set K), M ≤ k → finrank ℚ K ≤ k → InjectiveCondition_2 e → InjectiveCondition_2 e' → G k < T.encard → ∃ x ∈ T, (∀ a, x ≠ e a) ∧
    integralIdentityCoeffIdentity e e' x ≤ (ht x + encardInProof e + encardInProof e' + log |(discr K : ℝ)|) / (k + 1) + G k

def NumberFieldFinrankCondition_136 (G : ℕ → ℕ) : Prop := ∀ (B : ℕ) (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K),
  finrank ℚ K = 2 → CorollariesCondition_28 σ S → EncardCondition σ S B → G B < S.encard →
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧
      (∀ i, P.degreeOf i ≤ G B) ∧ {z ∈ mvPolynomialGtBit a b c '' (S \ {c}) | MvPolynomial.aeval ![z, σ z] P ≠ 0}.encard ≤ G B

def CharZeroPolynomialCondition_4 : Prop := ∀ (n : ℕ) (k K E : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Field E]
  [Algebra k E] [Algebra K E] [IsScalarTower k K E] (G φ : Polynomial (Polynomial k)) (t y : K) (r : E),
    IsModel G t y → DegreeLe G n → DegreeLe φ n → IsCurveFunctionField k E → K⟮r⟯ = ⊤ →
      r ^ 2 = algebraMap K E (φ.eval₂ (Polynomial.aeval t : Polynomial k →ₐ[k] K).toRingHom y) →
        functionFieldGenus k E ≤ (n + 2) ^ 9

def NumberFieldPolynomialCondition_6 (G : ℕ → ℕ) : Prop := ∀ (n : ℕ) (F : Type) [Field F] [NumberField F] (P : Polynomial (Polynomial F))
  (T : Set (F × F)), Irreducible P → 2 ≤ P.natDegree → DegreeLe P n → (∀ p ∈ T, P.evalEval p.1 p.2 = 0) →
    (∀ p ∈ T, ∀ q ∈ T, IsSquare ((p.1 - q.1) * (p.2 - q.2))) → T.encard ≤ G (n + finrank ℚ F)

def NumberFieldFinrankCondition_187 (G : ℕ → ℕ) : Prop := ∀ (B : ℕ) (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K),
  finrank ℚ K = 2 → CorollariesCondition_28 σ S → EncardCondition σ S B → S.encard ≤ G B

def PolynomialNatDegreeCondition_24 : Prop := ∀ B : ℕ,
  (∀ f : Polynomial ℚ, f.natDegree = 6 → Squarefree f → (evalInProof_7 2 f).encard ≤ B) →
    ∀ S T : Set (EuclideanSpace ℝ (Fin 2)), IsRationalDistanceSet S → T ⊆ S → (B + 3 : ℕ) < T.encard →
      (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T) →
        ∃ T' ⊆ S, (S \ T').encard ≤ 4 ∧ (Collinear ℝ T' ∨ EuclideanGeometry.Cospherical T')

def LiftCondition_185 : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → CorollariesCondition_5 G → NumberFieldFinrankCondition_165 G'
def LiftCondition_199 : Prop := FrameIccCondition → GenusConditionPlaceCondition → NumberFieldFinrankCondition_305 → NumberFieldMvPolynomialCondition_85 → NumberFieldInjectiveCondition_3 →
  ∀ G G' : ℕ → ℕ, Lift G G' → NumberFieldIntermediateField G → NumberFieldFinrankCondition_165 G → NumberFieldFinrankCondition_136 G'
def LiftCondition_246 : Prop := NumberFieldIsIntegralCondition → CharZeroPolynomialCondition_4
def LiftCondition_153 : Prop := PolynomialEvalEvalCondition_2 → AtTopPullCondition → CharZeroPolynomialCondition_4 → ∀ G G' : ℕ → ℕ, Lift G G' →
  NumberFieldGenusCondition_2 G → NumberFieldPolynomialCondition_6 G'
def LiftCondition_189 : Prop := FrameIccCondition → ∀ G G' : ℕ → ℕ, Lift G G' → NumberFieldFinrankCondition_136 G → NumberFieldPolynomialCondition_6 G →
  NumberFieldFinrankCondition_187 G'
def LiftCondition_200 : Prop := SqrtConditionCondition → NumberFieldStarRingEndCondition_3 → CharZeroSquarefreeCondition → PolynomialNatDegreeCondition_24 →
  ∀ G G' : ℕ → ℕ, Lift G G' → NumberFieldGenusCondition G → NumberFieldFinrankCondition_187 G → RationalDistanceNearLineOrCircle (G' 0)
def CorollariesCondition_167 : Prop := ∀ N, 8 ≤ N → RationalDistanceNearLineOrCircle N → RationalDistanceGeneralPosition N

end Corollaries.IsSquareCosphericalTheory
