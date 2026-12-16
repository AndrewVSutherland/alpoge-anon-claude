module
public import P.DiophantineApplications.RationalDistanceSets.LiftCondition3
public import P.DiophantineApplications.RationalDistanceSets.LiftCondition5

@[expose] public section

noncomputable section

namespace Corollaries.RationalDistanceSets

open NumberField Module Polynomial
open Corollaries.Curves Corollaries.IsSquareCosphericalTheory

def SwapToEmbeddingCondition : Prop :=
  ∀ (K : Type) [Field K] (G : K[X][X]),
    (∀ n, DegreeLe G n ↔ G.natDegree ≤ n ∧ (Bivariate.swap G).natDegree ≤ n) ∧
      Bivariate.swap (Bivariate.swap G) = G ∧
      (Irreducible G → Irreducible (Bivariate.swap G)) ∧
      ∀ x y : K, (Bivariate.swap G).evalEval x y = G.evalEval y x

def CharZeroMvPolynomialCondition_59 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (P : MvPolynomial (Fin 2) ℤ) (n : ℕ), P ≠ 0 →
    (∀ i, P.degreeOf i ≤ n) → ∃ G : K[X][X], G ≠ 0 ∧ DegreeLe G n ∧
      ∀ x y : K, G.evalEval x y = MvPolynomial.aeval ![x, y] P

def IrreducibleDegreeLeCondition : Prop :=
  ∀ (K : Type) [Field K] (Z : Set (K × K)) (n N : ℕ),
    (∀ Q : K[X][X], Irreducible Q → DegreeLe Q n →
      {p ∈ Z | Q.evalEval p.1 p.2 = 0}.encard ≤ N) →
    ∀ G : K[X][X], G ≠ 0 → DegreeLe G n →
      {p ∈ Z | G.evalEval p.1 p.2 = 0}.encard ≤ (2 * n * N : ℕ)

def CorollariesCondition_395 : Prop := SwapToEmbeddingCondition → IrreducibleDegreeLeCondition

def NumberFieldFinrankCondition_187 (B N : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K), finrank ℚ K = 2 →
    CorollariesCondition_28 σ S → EncardCondition σ S B → S.encard ≤ N

def LiftCondition_189 : Prop :=
  NumberFieldInjOnCondition → SwapToEmbeddingCondition → CharZeroMvPolynomialCondition_59 → IrreducibleDegreeLeCondition → ∀ B n N N' : ℕ, NumberFieldFinrankCondition_136 B n N →
    NumberFieldPolynomialCondition_6 n 2 N' → NumberFieldFinrankCondition_187 B (N + 2 * n * (B + N') + 1)

def NatDegreeSquarefreeCondition (B : ℕ) : Prop :=
  ∀ f : ℚ[X], f.natDegree = 6 → Squarefree f → (evalInProof_7 2 f).encard ≤ B

def EncardCondition_7 (B : ℕ) : Prop :=
  ∀ S : Set ℂ, CorollariesCondition_6 S → 0 ∈ S → 1 ∈ S → B < {z ∈ S | z.im = 0}.encard →
    {z ∈ S | z.im ≠ 0}.encard ≤ 4

def EncardConditionCondition_2 : Prop := ∀ B : ℕ, NatDegreeSquarefreeCondition B → EncardCondition_7 B

def EncardCollinearCondition (B : ℕ) : Prop :=
  ∀ S T : Set ℂ, CorollariesCondition_6 S → T ⊆ S → B < T.encard → Collinear ℝ T →
    ∃ T' ⊆ S, (S \ T').encard ≤ 4 ∧ Collinear ℝ T'

def EncardConditionCondition : Prop := ∀ B : ℕ, EncardCondition_7 B → EncardCollinearCondition (B + 1)

def EncardCollinearCondition_2 (B : ℕ) : Prop :=
  ∀ S T : Set ℂ, CorollariesCondition_6 S → T ⊆ S → B < T.encard →
    (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T) →
      ∃ T' ⊆ S, (S \ T').encard ≤ 4 ∧ (Collinear ℝ T' ∨ EuclideanGeometry.Cospherical T')

def CorollariesCondition_376 : Prop := ∀ B : ℕ, EncardCollinearCondition B → EncardCollinearCondition_2 (B + 1)

def StarRingEndCollinearCondition : Prop :=
  ∀ (α β a b c d : ℂ) (T : Set ℂ), α ≠ 0 → (a, b, c, d) ≠ (0, 0, 0, 0) →
    (∀ z ∈ T, a * (α * z + β) * starRingEnd ℂ (α * z + β) + b * (α * z + β) +
      c * starRingEnd ℂ (α * z + β) + d = 0) → Collinear ℝ T ∨ EuclideanGeometry.Cospherical T

def NumberFieldFinrankCondition_251 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K), (∀ x, σ (σ x) = x) →
    (∀ x, σ x = x → ∃ q : ℚ, x = q) → (∃ x, σ x ≠ x) → finrank ℚ K = 2

def EncardCollinearCondition_3 (N : ℕ) : Prop :=
  ∀ S : Set ℂ, CorollariesCondition_6 S → N < S.encard →
    ∃ T ⊆ S, (S \ T).encard ≤ 4 ∧ (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T)

def CorollariesCondition_341 : Prop :=
  SqrtConditionCondition → NumberFieldStarRingEndCondition_3 → NumberFieldFinrankCondition_251 → StarRingEndCollinearCondition → ∀ B N : ℕ,
    NumberFieldFinrankCondition_187 B N → EncardCollinearCondition_2 B → EncardCollinearCondition_3 (B + N + 1)

def RationalDistanceNearLineOrCircle (N : ℕ) : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), IsRationalDistanceSet S → N < S.encard →
    ∃ T ⊆ S, (S \ T).encard ≤ 4 ∧ (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T)

def LiftCondition_200 : Prop := ∀ N : ℕ, EncardCollinearCondition_3 N → RationalDistanceNearLineOrCircle N

def RationalDistanceGeneralPosition (N : ℕ) : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), IsRationalDistanceSet S →
    (∀ T ⊆ S, T.encard = 3 → ¬ Collinear ℝ T) →
      (∀ T ⊆ S, T.encard = 4 → ¬ EuclideanGeometry.Cospherical T) → S.encard ≤ N

def CorollariesCondition_167 : Prop :=
  ∀ N : ℕ, RationalDistanceNearLineOrCircle N → RationalDistanceGeneralPosition (N + 7)

end Corollaries.RationalDistanceSets
