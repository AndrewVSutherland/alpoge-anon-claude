import P.AbcPolynomialMethod.VanishingRuleSystems.NumberFieldMvPolynomialCondition

noncomputable section
namespace ExplicitBounds.CurvesImpl
open Polynomial

section
variable {K : Type} [Field K]

def ArithmeticDeductionCondition (a : ℕ) (n : ℤ) (u : K[X][X]) : Prop :=
  ∀ i, u.coeff i ≠ 0 → ((u.coeff i).natDegree + a * i : ℤ) ≤ n

def sumMonomial (u : K[X][X]) : K[X][X] := u.sum fun i c => monomial i (derivative c)

def derivativeSumMonomial (G u : K[X][X]) : K[X][X] := derivative G * sumMonomial u - sumMonomial G * derivative u

abbrev explicitBoundsCurves_10 (p : ℕ) : K[X][X] := C (X ^ (p - 1))

structure OneLeTwoLeMonicAdjoinRootData (p a N : ℕ) (G b c : K[X][X]) (Δ : K[X]) : Prop where
  one_le : 1 ≤ a
  two_le : 2 ≤ N
  monic : G.Monic
  natDegree_eq : G.natDegree = N
  adjoinRoot_6 : ArithmeticDeductionCondition a (a * N) G
  irreducible : Irreducible G
  discrEqFinrank : Δ = Algebra.norm K[X] (AdjoinRoot.mk G (derivative G))
  hNatDegreeEqMul_2 : Δ.natDegree = a * N * (N - 1)
  adjoinRoot_11 : ArithmeticDeductionCondition a (a * (N - 1) * (N - 1)) b
  hGDvdDerivative : G ∣ C Δ - b * derivative G
  adjoinRoot_8 : ArithmeticDeductionCondition a (p * a * N) c
  hDerivativeIdentity : derivative c = derivative G ^ p * X ^ (p - 1) - G ^ (p - 1) * derivative G
  hSumMonomialIdentity : sumMonomial c = sumMonomial G ^ p * explicitBoundsCurves_10 p - G ^ (p - 1) * sumMonomial G
  hHDvdFinrankBound : ∃ u v : K[X][X], ∀ h : K[X], h ∣ Δ →
    h ∣ Algebra.norm K[X] (AdjoinRoot.mk G (u * derivative G + v * sumMonomial G)) →
    h.natDegree + 2 * N < a * N * (N - 1)

def ExplicitBoundsCondition_2 (p : ℕ) (G b c : K[X][X]) (Δ : K[X]) (q qs cardLeIntermediateField R R' : K[X][X]) : Prop :=
  G ∣ C (Δ ^ p) * q - b ^ p * c * qs - R ∧ G ∣ C (Δ ^ p) * cardLeIntermediateField - b ^ p * sumMonomial G ^ p * qs - R'

def ExplicitBoundsCurvesCondition (p a N : ℕ) (k : ℤ) (R R' : K[X][X]) : Prop :=
  ArithmeticDeductionCondition a ((p * (a * N * (N - 1)) : ℕ) - k) R ∧
    ArithmeticDeductionCondition a ((p * (a * N * (N - 1)) : ℕ) - k - 2 * p) R'

def evalInProof_6 (u : K[X][X]) (t0 s0 : K) : K := (u.eval (C s0)).eval t0

end

def explicitBoundsCurves_8 (p N : ℕ) : ℕ := (p + 4 * N - 1) / (4 * N)

def explicitBoundsCurves_9 (p a N : ℕ) : ℕ := p * (a * N + 2)

def MvPolynomialCondition_3 : Prop := ∀ (K : Type) [Field K] (a : ℕ),
  (∀ (n m : ℤ) (u v : K[X][X]), ArithmeticDeductionCondition a n u → ArithmeticDeductionCondition a m v → ArithmeticDeductionCondition a (n + m) (u * v)) ∧
  (∀ (n : ℤ) (u v : K[X][X]), ArithmeticDeductionCondition a n u → ArithmeticDeductionCondition a n v →
    ArithmeticDeductionCondition a n (u + v) ∧ ArithmeticDeductionCondition a n (u - v)) ∧
  (∀ (n m : ℤ) (u : K[X][X]), n ≤ m → ArithmeticDeductionCondition a n u → ArithmeticDeductionCondition a m u) ∧
  (∀ (n : ℤ) (u : K[X][X]), ArithmeticDeductionCondition a n u → ArithmeticDeductionCondition a (n - 1) (sumMonomial u)) ∧
  (∀ (n : ℤ) (u : K[X][X]), ArithmeticDeductionCondition a n u → ArithmeticDeductionCondition a (n - a) (derivative u)) ∧
  (∀ (N : ℕ) (n : ℤ) (G u : K[X][X]), G.Monic → G.natDegree = N → ArithmeticDeductionCondition a (a * N) G →
    ArithmeticDeductionCondition a n u → ArithmeticDeductionCondition a n (u %ₘ G) ∧ ArithmeticDeductionCondition a (n - a * N) (u /ₘ G)) ∧
  (∀ (n : ℤ) (h : K[X]) (u : K[X][X]), h ≠ 0 →
    (ArithmeticDeductionCondition a (n + h.natDegree) (C h * u) ↔ ArithmeticDeductionCondition a n u)) ∧
  (∀ (j : ℕ) (e : ℕ), ArithmeticDeductionCondition a (j + a * e : ℕ) (C (X ^ j) * X ^ e : K[X][X]))

def MonicNatDegreeCondition_4 : Prop := ∀ (K : Type) [Field K] (a N : ℕ) (G G₁ G₂ : K[X][X]), G = G₁ * G₂ →
  G₁.Monic → G₂.Monic → G.natDegree = N → ArithmeticDeductionCondition a (a * N : ℕ) G →
  ArithmeticDeductionCondition a (a * G₁.natDegree : ℕ) G₁ ∧ ArithmeticDeductionCondition a (a * G₂.natDegree : ℕ) G₂

def IsAlgClosedPrimeCondition : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p]
  (a N : ℕ) (G b c : K[X][X]) (Δ : K[X]), OneLeTwoLeMonicAdjoinRootData p a N G b c Δ → 12 * a * N ^ 2 < p →
  p * (2 * N + 1) ≤ Module.finrank K (LinearMap.range (LinearMap.mulLeft K
    (Ideal.Quotient.mk (Ideal.span {AdjoinRoot.mk G (derivative G ^ p)})
      (AdjoinRoot.mk G (sumMonomial G ^ p)))))

end ExplicitBounds.CurvesImpl
