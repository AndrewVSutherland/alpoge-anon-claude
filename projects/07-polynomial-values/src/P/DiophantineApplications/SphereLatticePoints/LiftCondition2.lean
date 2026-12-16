module
public import P.DiophantineApplications.SphereLatticePoints.ArithmeticCondition2
public import P.DiophantineApplications.CurveFunctionFields.IsModel

@[expose] public section

noncomputable section
namespace Arithmetic.IntegerPointCounting.CardLeMulCardImageIsPrimitiveTheory
open MvPolynomial Arithmetic.V.EffectiveForm Corollaries.ModelValuationSubringFieldAdjoinData

def MvPolynomialIsHomogeneousCondition_107 (K : ℕ → ℕ) : Prop := ∀ n D : ℕ, D ≤ n → ∀ X ≥ (1 : ℝ), ∀ (q : MvPolynomial (Fin 2) ℤ) (h : ℤ)
  (T : Finset (Fin 2 → ℤ)), q.IsHomogeneous D → h ≠ 0 → (∀ a, |(q.coeff a : ℝ)| ≤ X) →
    (¬ ∃ c a b : ℚ, map (Int.castRingHom ℚ) q = C c * (C a * MvPolynomial.X 0 + C b * MvPolynomial.X 1) ^ D) →
    (∀ z ∈ T, (∀ i, |(z i : ℝ)| ≤ X) ∧ eval z q = h) → (T.card : ℝ) ≤ K n * X ^ (1 / (n + 1) : ℝ)

def NumDenCondition_2 (K : ℕ → ℕ) : Prop := ∀ n : ℕ, ∀ X ≥ (1 : ℝ), ∀ (a b : ℤ) (T : Finset (ℚ × ℚ)),
  4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → |(a : ℝ)| ≤ X → |(b : ℝ)| ≤ X →
    (∀ z ∈ T, |(z.1.num : ℝ)| ≤ X ∧ (z.1.den : ℝ) ≤ X ∧ z.2 ^ 2 = z.1 ^ 3 + a * z.1 + b) →
      (T.card : ℝ) ≤ K n * X ^ (1 / (n + 1) : ℝ)

def PolynomialCorollariesCondition (U : ℕ → ℕ) : Prop := ∀ (n : ℕ) (K : Type) [Field K] [Algebra ℚ K] (P : Polynomial (Polynomial ℚ))
  (t y : K), Corollaries.Curves.IsCurveFunctionField ℚ K → 2 ≤ Corollaries.Curves.functionFieldGenus ℚ K → Corollaries.Curves.IsModel P t y →
    Corollaries.Curves.DegreeLe P n → P.IsPrimitive → {p : ℚ × ℚ | P.evalEval p.1 p.2 = 0}.encard ≤ U n

section ProjectiveVarietiesMeasurableSet
variable {m : ℕ}

def CardCondition_72 (N : ℕ) (S : Finset (Fin m → ℤ)) : Prop := S.card ≤ N

def MvPolynomialIsHomogeneousCondition_102 (N g : ℕ) (X : ℝ) (S : Finset (Fin m → ℤ)) : Prop :=
  ∃ (D : ℕ) (q : MvPolynomial (Fin 2) ℤ) (H : Finset ℤ) (φ : (Fin m → ℤ) → Fin 2 → ℤ), D ≤ N ∧
    q.IsHomogeneous D ∧ (∀ a, |(q.coeff a : ℝ)| ≤ X ^ N) ∧
    (¬ ∃ c a b : ℚ, map (Int.castRingHom ℚ) q = C c * (C a * MvPolynomial.X 0 + C b * MvPolynomial.X 1) ^ D) ∧ 0 ∉ H ∧
    (H.card : ℝ) ≤ N * X ^ (1 / (2 * (g + 1)) : ℝ) ∧
    (∀ x ∈ S, (∀ i, |(φ x i : ℝ)| ≤ X ^ N) ∧ eval (φ x) q ∈ H) ∧ ∀ w, (S.filter fun x => φ x = w).card ≤ N

def NumDenCondition_3 (N : ℕ) (X : ℝ) (S : Finset (Fin m → ℤ)) : Prop :=
  ∃ (a b : ℤ) (φ : (Fin m → ℤ) → ℚ × ℚ), 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 ∧ |(a : ℝ)| ≤ X ^ N ∧ |(b : ℝ)| ≤ X ^ N ∧
    (∀ x ∈ S, |((φ x).1.num : ℝ)| ≤ X ^ N ∧ ((φ x).1.den : ℝ) ≤ X ^ N ∧
      (φ x).2 ^ 2 = (φ x).1 ^ 3 + a * (φ x).1 + b) ∧ ∀ w, (S.filter fun x => φ x = w).card ≤ N

def PolynomialCorollariesCondition_2 (N : ℕ) (S : Finset (Fin m → ℤ)) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (P : Polynomial (Polynomial ℚ)) (t y : K) (φ : (Fin m → ℤ) → ℚ × ℚ),
    Corollaries.Curves.IsCurveFunctionField ℚ K ∧ 2 ≤ Corollaries.Curves.functionFieldGenus ℚ K ∧ Corollaries.Curves.IsModel P t y ∧
    Corollaries.Curves.DegreeLe P N ∧ P.IsPrimitive ∧ (∀ x ∈ S, P.evalEval (φ x).1 (φ x).2 = 0) ∧
    ∀ w, (S.filter fun x => φ x = w).card ≤ N

end ProjectiveVarietiesMeasurableSet

def MvPolynomialTotalDegreeCondition_60 (M : ℕ → ℕ) : Prop := ∀ n m : ℕ, m ≤ n → ∀ X ≥ (1 : ℝ), ∀ (I : Set (MvPolynomial (Fin m) ℚ))
  (T : Finset (Fin m → ℤ)), (∀ F ∈ I, F.totalDegree ≤ n) →
    ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ Ideal.span I) ≤ 1 →
    (∀ x ∈ T, (∀ i, |(x i : ℝ)| ≤ X) ∧ (∀ F ∈ I, aeval (fun i => (x i : ℚ)) F = 0) ∧
      ¬ TopIntSmulSubData.NatDegreeEvalCondition I x) →
    ∃ P : Fin (M n) → Finset (Fin m → ℤ), T ⊆ Finset.univ.biUnion P ∧ ∀ j,
      CardCondition_72 (M n) (P j) ∨ MvPolynomialIsHomogeneousCondition_102 (M n) n X (P j) ∨ NumDenCondition_3 (M n) X (P j) ∨ PolynomialCorollariesCondition_2 (M n) (P j)

def allDegreesFormRange (M K₀ K₁ U : ℕ → ℕ) (n : ℕ) : ℕ :=
  M n * (M n + M n * (M n * K₀ (2 * (n + 1) * M n)) + M n * K₁ ((n + 1) * M n) + M n * U (M n))

def CardCondition_50 : Prop := ∀ (K₀ : ℕ → ℕ) (m N g : ℕ) (X : ℝ) (S : Finset (Fin m → ℤ)), MvPolynomialIsHomogeneousCondition_107 K₀ →
  1 ≤ X → MvPolynomialIsHomogeneousCondition_102 N g X S → (S.card : ℝ) ≤ N * (N * K₀ (2 * (g + 1) * N)) * X ^ (1 / (g + 1) : ℝ)

def CardCondition_48 : Prop := ∀ (K₁ : ℕ → ℕ) (m N g : ℕ) (X : ℝ) (S : Finset (Fin m → ℤ)), NumDenCondition_2 K₁ →
  1 ≤ X → NumDenCondition_3 N X S → (S.card : ℝ) ≤ N * K₁ ((g + 1) * N) * X ^ (1 / (g + 1) : ℝ)

def CardCondition_46 : Prop := ∀ (U : ℕ → ℕ) (m N : ℕ) (S : Finset (Fin m → ℤ)), PolynomialCorollariesCondition U →
  PolynomialCorollariesCondition_2 N S → S.card ≤ N * U N

def ArithmeticCondition_253 : Prop := ∀ M K₀ K₁ U : ℕ → ℕ, MvPolynomialTotalDegreeCondition_60 M → MvPolynomialIsHomogeneousCondition_107 K₀ →
  NumDenCondition_2 K₁ → PolynomialCorollariesCondition U → TopIntSmulSubData.MvPolynomialTotalDegreeCondition_16 (allDegreesFormRange M K₀ K₁ U)

def LiftCondition_247 : Prop := ∀ G G', Lift G G' → CorollariesCondition_4 G → MvPolynomialIsHomogeneousCondition_107 G'

def LiftCondition_245 : Prop := ∀ G G', Lift G G' → CorollariesCondition_4 G → NumDenCondition_2 G'

end Arithmetic.IntegerPointCounting.CardLeMulCardImageIsPrimitiveTheory
