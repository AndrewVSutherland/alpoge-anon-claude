module
public import Mathlib

@[expose] public section

noncomputable section
namespace Arithmetic.Deduction.BinaryValues
open MvPolynomial
open scoped Polynomial

abbrev BinaryPolynomial : Type := MvPolynomial (Fin 2) ℚ

def ev (f : BinaryPolynomial) (z : ℚ × ℚ) : ℚ := eval ![z.1, z.2] f

def val (f : BinaryPolynomial) (z : ℤ × ℤ) : ℚ := ev f ((z.1 : ℚ), (z.2 : ℚ))

def NotOntoNat : Prop := ∀ f : BinaryPolynomial, Set.range (val f) ≠ Set.range (Nat.cast : ℕ → ℚ)

def LandauFew (f : BinaryPolynomial) : Prop := ∃ C : ℝ, ∀ N : ℝ, 2 ≤ N → ∀ T : Finset ℚ,
  (∀ r ∈ T, r ∈ Set.range (val f) ∧ |(r : ℝ)| ≤ N) → (T.card : ℝ) ≤ C * N / Real.sqrt (Real.log N)

def FewIfBelow : Prop := ∀ f : BinaryPolynomial, BddBelow (Set.range (val f)) → LandauFew f

def PairingUnique : Prop := ∀ (f : MvPolynomial (Fin 2) ℝ) (e : ℕ × ℕ ≃ ℕ),
  (∀ x y : ℕ, eval ![(x : ℝ), (y : ℝ)] f = (e (x, y) : ℝ)) →
    2 * f = (X 0 + X 1) ^ 2 + 3 * X 0 + X 1 ∨ 2 * f = (X 0 + X 1) ^ 2 + X 0 + 3 * X 1

def NoIntPairing : Prop := ∀ f : BinaryPolynomial, ¬ Set.BijOn (val f) Set.univ (Set.range (Int.cast : ℤ → ℚ))

def logHeightLeFinrank_2 (z : ℤ × ℤ) : ℝ := 1 + |(z.1 : ℝ)| + |(z.2 : ℝ)|

def matrixFderiv : Prop := ∀ (g₁ g₂ : BinaryPolynomial) (ε : ℝ), 0 < ε → ∃ (H : BinaryPolynomial) (C : ℝ), H ≠ 0 ∧ ∀ z, val H z ≠ 0 →
  |(val (pderiv 0 g₁ * pderiv 1 g₂ - pderiv 1 g₁ * pderiv 0 g₂) z : ℝ)| ≤ C * logHeightLeFinrank_2 z ^ ε * |(val (g₁ * g₂) z : ℝ)|

def ArithmeticCondition_12 : Prop := ∀ (H : BinaryPolynomial) (ε : ℝ), H ≠ 0 → 0 < ε → ∃ C : ℝ, ∀ Y : ℝ, 1 ≤ Y → ∀ T : Finset (ℤ × ℤ),
  (∀ z ∈ T, logHeightLeFinrank_2 z ≤ Y ∧ val H z = 0 ∧ ¬ ∃ p q : ℚ[X], (0 < p.natDegree ∨ 0 < q.natDegree) ∧
    p.eval 0 = z.1 ∧ q.eval 0 = z.2 ∧ aeval ![p, q] H = 0) → (T.card : ℝ) ≤ C * Y ^ ε

def IsHomogeneousEvalCondition_2 (f : BinaryPolynomial) (S : Set (ℚ × ℚ)) : Prop := ∃ (H : BinaryPolynomial) (δ C : ℝ), H ≠ 0 ∧ 0 < δ ∧ ∀ N : ℝ, 1 ≤ N →
  ∀ T : Finset (ℤ × ℤ), (∀ z ∈ T, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ∧ val H z ≠ 0 ∧ |(val f z : ℝ)| ≤ N) →
    (T.card : ℝ) ≤ C * N ^ (1 - δ)

def BelowInProof (f : BinaryPolynomial) (S : Set (ℚ × ℚ)) : Prop := ∃ (M : ℤ) (b : ℚ), 0 < M ∧ ∀ z : ℤ × ℤ,
  ((z.1 : ℚ), (z.2 : ℚ)) ∈ S → M ∣ z.1 → M ∣ z.2 → b ≤ val f z

def finsuppEqAdd (σ : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial) (z : ℚ × ℚ) : ℚ × ℚ := (ev (σ (X 0)) z, ev (σ (X 1)) z)

def PrimeNeZeroCondition (f : BinaryPolynomial) (S : Set (ℚ × ℚ)) : Prop := ∃ (σ : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial) (c₀ : ℚ), finsuppEqAdd σ 0 = 0 ∧
  (σ f).degreeOf 0 ≤ 1 ∧ ∀ c, c₀ < c → ∃ t₀ : ℚ, ∀ t, t₀ < t → finsuppEqAdd σ (t, c) ∈ S

def ValFrameCondition (f : BinaryPolynomial) : Prop := (∃ (P : ℚ[X]) (Q : BinaryPolynomial), 2 ≤ P.natDegree ∧ f = Polynomial.aeval Q P) ∨
  ∃ (u v : BinaryPolynomial) (Δ : ℤ) (c e : ℚ), ¬ IsSquare Δ ∧ f = C c * (u ^ 2 - C (Δ : ℚ) * v ^ 2) + C e

def BinaryPolynomialPolynomialCondition (f : BinaryPolynomial) : Prop := ∃ (σ : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial) (c b : ℚ) (g : ℚ[X]), finsuppEqAdd σ 0 = 0 ∧
  σ f = C c * X 1 ^ 2 + C b * X 1 + Polynomial.aeval (X 0) g

def ArithmeticActionCondition (f : BinaryPolynomial) (S : Set (ℚ × ℚ)) : Prop := PrimeNeZeroCondition f S ∨ ValFrameCondition f ∨ (BinaryPolynomialPolynomialCondition f ∧ ¬ BelowInProof f S)

def SubDegLowFlagData (lam : ℚ) (κ c : ℝ) : Set (ℚ × ℚ) :=
  {z | 0 < z.1 ∧ (z.1 : ℝ) ≤ κ * (z.2 : ℝ) ^ (lam : ℝ) ∧ c < (z.2 : ℝ)}

def TopIdentitySignIdentityCondition (lam : ℚ) (a κ c : ℝ) : Set (ℚ × ℚ) :=
  {z | |(z.1 : ℝ) - a * (z.2 : ℝ) ^ (lam : ℝ)| ≤ κ * (z.2 : ℝ) ^ (lam : ℝ) ∧ c < (z.2 : ℝ)}

def AtTopHQCondition (R : ℝ → ℝ → Set (ℚ × ℚ)) (P : Set (ℚ × ℚ) → Prop) : Prop := ∃ κ c : ℝ, 0 < κ ∧ 0 < c ∧ P (R κ c)

def SubringOrderExponentTestData (S : Set (ℚ × ℚ)) : Prop := ∀ A : ℚ, ∃ c : ℚ, ∀ z : ℚ × ℚ, |z.1| ≤ A * z.2 → c < z.2 → z ∈ S

def wt (lam : ℚ) (m : Fin 2 →₀ ℕ) : ℚ := m 0 * lam + m 1

def PosTopCardEventuallyCurryIffData (f : BinaryPolynomial) (lam μ : ℚ) : Prop := (∀ m ∈ f.support, wt lam m ≤ μ) ∧ ∃ m ∈ f.support, wt lam m = μ

def cardGt_3 (f : BinaryPolynomial) (lam μ : ℚ) : ℚ[X] :=
  ∑ m ∈ f.support.filter (fun m => wt lam m = μ), Polynomial.monomial (m 0) (f.coeff m)

def finInf (f : BinaryPolynomial) (lam μ : ℚ) (a : ℝ) : ℕ := ((cardGt_3 f lam μ).map (algebraMap ℚ ℝ)).rootMultiplicity a

def TopIdentityCondition (f : BinaryPolynomial) (lam μ : ℚ) (κ c : ℝ) : Set (ℚ × ℚ) := {z | ∃ a : ℝ, 0 < a ∧ 0 < finInf f lam μ a ∧ z ∈ TopIdentitySignIdentityCondition lam a κ c}

def PerfectFieldIdealCondition (f : BinaryPolynomial) (S : Set (ℚ × ℚ)) : Prop := ∃ c : ℚ, 0 < c ∧ ∀ z ∈ S, ∀ m ∈ f.support,
  c * (|z.1| ^ m 0 * |z.2| ^ m 1) ≤ |ev f z|

def arithmeticAbelianHeights_3 : Set (ℚ × ℚ) := {z | 0 ≤ z.1 ∧ 0 ≤ z.2}

def MvPolynomialReflMoveIntegerCases : Prop := ∀ (f : BinaryPolynomial) (ε : ℝ), 0 < ε → ∃ (H : BinaryPolynomial) (C : ℝ), H ≠ 0 ∧ 1 ≤ C ∧ ∀ z, val H z ≠ 0 → ∀ i j : ℕ,
  |(val ((pderiv 0)^[i] ((pderiv 1)^[j] f)) z : ℝ)| ≤
    (C * logHeightLeFinrank_2 z ^ ε) ^ (i + j) * (1 + |(z.2 : ℝ)|) ^ i * (1 + |(z.1 : ℝ)|) ^ j * |(val f z : ℝ)|

def ArithmeticSmoothCurveCondition : Prop := matrixFderiv → MvPolynomialReflMoveIntegerCases

def BinaryPolynomialCondition : Prop := ∀ f : BinaryPolynomial, (∀ S S', S ⊆ S' → IsHomogeneousEvalCondition_2 f S' → IsHomogeneousEvalCondition_2 f S) ∧
  (∀ S S', IsHomogeneousEvalCondition_2 f S → IsHomogeneousEvalCondition_2 f S' → IsHomogeneousEvalCondition_2 f (S ∪ S')) ∧
  ∀ A : ℚ, IsHomogeneousEvalCondition_2 f {z | |z.1| ≤ A} ∧ IsHomogeneousEvalCondition_2 f {z | |z.2| ≤ A}

def SubringClosureCondition_2 : Prop := ∀ (f H : BinaryPolynomial) (S : Set (ℚ × ℚ)) (δ C A : ℝ), H ≠ 0 → 0 < δ → (∀ z ∈ S, 1 ≤ z.2) →
  (∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S → val H z ≠ 0 → (z.2 : ℝ) ≤ C * (1 + |(val f z : ℝ)|) ^ A) →
  (∀ N B : ℝ, 1 ≤ N → 1 ≤ B → ∀ T : Finset (ℤ × ℤ), (∀ z ∈ T, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ∧ val H z ≠ 0 ∧
    |(val f z : ℝ)| ≤ N ∧ B ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ 2 * B) → (T.card : ℝ) ≤ C * N ^ (1 - δ)) → IsHomogeneousEvalCondition_2 f S

def IccPolynomialCondition : Prop := ∀ k : ℕ, 0 < k → ∃ C : ℝ, ∀ (g : ℝ[X]) (a b L N : ℝ) (T : Finset ℤ), 0 < L → 0 ≤ N →
  (∀ t ∈ Set.Icc a b, L ≤ |(Polynomial.derivative^[k] g).eval t|) →
  (∀ n ∈ T, (n : ℝ) ∈ Set.Icc a b ∧ |g.eval (n : ℝ)| ≤ N) → (T.card : ℝ) ≤ C * (1 + (N / L) ^ (1 / k : ℝ))

def BinaryPolynomialLamCondition : Prop := ∀ (g : BinaryPolynomial) (lam ν : ℚ) (A η : ℝ), (∀ m ∈ g.support, wt lam m ≤ ν) → 0 < η →
  ∃ c : ℝ, 1 ≤ c ∧ ∀ u v : ℝ, |u| ≤ A * v ^ (lam : ℝ) → c < v →
    |aeval ![u, v] g - v ^ (ν : ℝ) * Polynomial.aeval (u / v ^ (lam : ℝ)) (cardGt_3 g lam ν)| ≤ η * v ^ (ν : ℝ)

def BinaryPolynomialLamCondition_10 : Prop := ∀ (f : BinaryPolynomial) (lam μ : ℚ) (a : ℝ), PosTopCardEventuallyCurryIffData f lam μ → 0 < lam → 0 < a →
  ∃ κ c e : ℝ, 0 < κ ∧ κ < a / 2 ∧ 1 ≤ c ∧ 0 < e ∧ ∀ u v : ℝ, |u - a * v ^ (lam : ℝ)| ≤ κ * v ^ (lam : ℝ) → c < v →
    e * v ^ ((μ : ℝ) - finInf f lam μ a * lam) ≤ |aeval ![u, v] ((pderiv 0)^[finInf f lam μ a] f)| ∧
    e * v ^ ((μ : ℝ) - finInf f lam μ a) ≤ |aeval ![u, v] ((pderiv 1)^[finInf f lam μ a] f)|

def ArithmeticDeductionCondition_7 : Prop := BinaryPolynomialLamCondition → BinaryPolynomialLamCondition_10

def BinaryPolynomialLamCondition_9 : Prop := ∀ (f : BinaryPolynomial) (lam μ : ℚ) (κ A : ℝ), PosTopCardEventuallyCurryIffData f lam μ → 0 < lam → 0 < κ → ∃ c : ℝ, 0 < c ∧
  PerfectFieldIdealCondition f (SubDegLowFlagData lam A c \ (SubDegLowFlagData lam κ c ∪ TopIdentityCondition f lam μ κ c))

def ArithmeticDeductionCondition_4 : Prop := BinaryPolynomialLamCondition → BinaryPolynomialLamCondition_9

def BinaryPolynomialLamCondition_5 : Prop := ∀ (f : BinaryPolynomial) (lam μ : ℚ), PosTopCardEventuallyCurryIffData f lam μ → 0 < lam →
  (∃ A : ℚ, AtTopHQCondition (SubDegLowFlagData lam) fun S => PerfectFieldIdealCondition f (S ∩ {z | A < z.1})) ∨
  ∃ mvPolynomialInProof_1020 μ' : ℚ, 0 < mvPolynomialInProof_1020 ∧ mvPolynomialInProof_1020 < lam ∧ PosTopCardEventuallyCurryIffData f mvPolynomialInProof_1020 μ' ∧
    (cardGt_3 f mvPolynomialInProof_1020 μ').natDegree = (cardGt_3 f lam μ).natTrailingDegree ∧
    (cardGt_3 f mvPolynomialInProof_1020 μ').natTrailingDegree < (cardGt_3 f lam μ).natTrailingDegree ∧
    ∃ κ : ℝ, 0 < κ ∧ ∀ κ' : ℝ, 0 < κ' → ∃ c : ℝ, 0 < c ∧
      PerfectFieldIdealCondition f (SubDegLowFlagData lam κ c \ (SubDegLowFlagData mvPolynomialInProof_1020 κ' c ∪ TopIdentityCondition f mvPolynomialInProof_1020 μ' κ' c))

def ArithmeticDeductionCondition_17 : Prop := BinaryPolynomialLamCondition_9 → BinaryPolynomialLamCondition_5

def BinaryPolynomialTotalDegreeCondition_3 : Prop := ∀ (f : BinaryPolynomial) (S : Set (ℚ × ℚ)), PerfectFieldIdealCondition f S → (∀ z ∈ S, 0 < z.1 ∧ 0 < z.2) →
  3 ≤ f.totalDegree → 2 ≤ f.degreeOf 1 → (2 ≤ f.degreeOf 0 ∨ ∃ A : ℚ, ∀ z ∈ S, z.1 ≤ A * z.2) → IsHomogeneousEvalCondition_2 f S

def BinaryPolynomialTotalDegreeCondition_4 : Prop := ∀ (f : BinaryPolynomial) (S : Set (ℚ × ℚ)), f.totalDegree ≤ 2 → SubringOrderExponentTestData S →
  PrimeNeZeroCondition f S ∨ ValFrameCondition f ∨ f.degreeOf 0 ≤ 1

def BinaryPolynomialLamCondition_6 : Prop := ∀ (f : BinaryPolynomial) (lam μ : ℚ) (a κ c : ℝ), PosTopCardEventuallyCurryIffData f lam μ → 0 < lam → 0 < a → 0 < κ → 0 < c →
  BelowInProof f (TopIdentitySignIdentityCondition lam a κ c) → Even (finInf f lam μ a)

def ArithmeticDeductionCondition_8 : Prop := BinaryPolynomialLamCondition → BinaryPolynomialLamCondition_6

def IrrationalMinpolyCondition : Prop := ∀ (θ : ℝ) (e : ℕ), Irrational θ → (minpoly ℚ θ).natDegree = e + 1 → ∃ C : ℝ, ∀ (s t w l : ℝ)
  (T : Finset (ℤ × ℤ)), 0 ≤ w → 1 ≤ l → (∀ z ∈ T, |(z.1 : ℝ) - θ * z.2 - s| ≤ w ∧ |(z.2 : ℝ) - t| ≤ l) →
    (T.card : ℝ) ≤ C * (1 + l * (w + w ^ (1 / e : ℝ)))

def FilterCondition : Prop := ∀ (f : BinaryPolynomial) (lam μ : ℚ) (a : ℝ), PosTopCardEventuallyCurryIffData f lam μ → 0 < lam → lam ≤ 1 → 0 < a →
  1 ≤ finInf f lam μ a → lam + finInf f lam μ a * (1 + lam) < μ → AtTopHQCondition (TopIdentitySignIdentityCondition lam a) (IsHomogeneousEvalCondition_2 f)

def FilterConditionCondition_3 : Prop := MvPolynomialReflMoveIntegerCases → SubringClosureCondition_2 → IccPolynomialCondition → BinaryPolynomialLamCondition_10 → FilterCondition

def BinaryPolynomialLamCondition_2 : Prop := ∀ (f : BinaryPolynomial) (lam μ : ℚ) (a : ℝ), PosTopCardEventuallyCurryIffData f lam μ → 0 < lam → lam ≤ 1 → 0 < a →
  1 ≤ finInf f lam μ a → ¬ (lam.num = 1 ∧ ∃ r : ℚ, a ^ lam.den = r) →
  lam + finInf f lam μ a * (1 + lam) < μ ∨ (lam = 2 / 3 ∧ μ = 4 ∧ finInf f lam μ a = 2) ∨
    (lam = 1 ∧ μ = 2 * finInf f lam μ a + 1 ∧ ((minpoly ℚ a).natDegree = 2 ∨ (minpoly ℚ a).natDegree = 3)) ∨
    (lam = 1 ∧ μ = 2 * finInf f lam μ a ∧ 2 ≤ finInf f lam μ a ∧ (minpoly ℚ a).natDegree = 2) ∨
    (μ = 2 ∧ finInf f lam μ a = 1 ∧ (cardGt_3 f lam μ).natTrailingDegree = 0)

def BinaryPolynomialFinInfCondition_3 : Prop := ∀ (f : BinaryPolynomial) (a : ℝ), PosTopCardEventuallyCurryIffData f (2 / 3) 4 → 0 < a → finInf f (2 / 3) 4 a = 2 →
  AtTopHQCondition (TopIdentitySignIdentityCondition (2 / 3) a) (IsHomogeneousEvalCondition_2 f)

def BinaryPolynomialFinInfCondition_2 : Prop := ∀ (f : BinaryPolynomial) (a : ℝ), PosTopCardEventuallyCurryIffData f (2 / 3) 4 → 0 < a → finInf f (2 / 3) 4 a = 2 →
  ∃ (c r : ℚ) (g : BinaryPolynomial), c ≠ 0 ∧ 0 < r ∧ (∀ m ∈ g.support, 2 * m 0 + 3 * m 1 ≤ 8) ∧
    pderiv 1 f = C c * (X 1 * (X 0 ^ 3 - C r * X 1 ^ 2) + g)

def BinaryPolynomialSupportCondition : Prop := ∀ (g : BinaryPolynomial) (r : ℚ) (e : ℝ), 0 < r → 0 < e → (∀ m ∈ g.support, 2 * m 0 + 3 * m 1 ≤ 8) →
  ∃ c Y₀ : ℝ, 0 < c ∧ ∀ Y : ℝ, Y₀ ≤ Y → ∀ z : Fin 3 → ℤ × ℤ, (Function.Injective fun i => (z i).1) →
    (∀ i j, ((z i).1 : ℝ) - (z j).1 ≤ c * Y ^ (1 / 6 : ℝ)) →
    (∀ i, e * Y ≤ (z i).1 ∧ e * (z i).1 ≤ Y ∧ e * Y ^ (3 / 2 : ℝ) ≤ (z i).2 ∧ e * (z i).2 ≤ Y ^ (3 / 2 : ℝ)) →
    ∃ i, Y ^ (9 / 4 : ℝ) < |(val (X 1 * (X 0 ^ 3 - C r * X 1 ^ 2) + g) (z i) : ℝ)|

def ArithmeticDeductionCondition_12 : Prop := MvPolynomialReflMoveIntegerCases → SubringClosureCondition_2 → IccPolynomialCondition → BinaryPolynomialLamCondition_10 → BinaryPolynomialFinInfCondition_2 → BinaryPolynomialSupportCondition → BinaryPolynomialFinInfCondition_3

def BinaryPolynomialIrrationalCondition_2 : Prop := ∀ (f : BinaryPolynomial) (k : ℕ) (a : ℝ), PosTopCardEventuallyCurryIffData f 1 (2 * k + 1) → 0 < a → Irrational a →
  ((minpoly ℚ a).natDegree = 2 ∨ (minpoly ℚ a).natDegree = 3) → 1 ≤ k → finInf f 1 (2 * k + 1) a = k →
  AtTopHQCondition (TopIdentitySignIdentityCondition 1 a) (IsHomogeneousEvalCondition_2 f)

def ArithmeticDeductionCondition_11 : Prop := MvPolynomialReflMoveIntegerCases → SubringClosureCondition_2 → BinaryPolynomialLamCondition_10 → IrrationalMinpolyCondition → BinaryPolynomialIrrationalCondition_2

def CardFilterCondition (f : BinaryPolynomial) (k : ℕ) (a b : ℝ) : Prop := ∃ (F : MvPolynomial (Fin 2) ℝ) (a' b' : ℝ), a' ≠ a ∧
  map (algebraMap ℚ ℝ) f = aeval ![X 0 - C a * X 1 - C b, X 0 - C a' * X 1 - C b'] F ∧
  (∀ m ∈ F.support, (m 0 + m 1 < 2 * k ∨ (m 0 = k ∧ m 1 = k)) ∧ ¬ (m 0 + 1 = k ∧ m 1 = k)) ∧
  (∃ m ∈ F.support, m 0 = k ∧ m 1 = k) ∧ ∃ m ∈ F.support, m 0 < m 1

def BinaryPolynomialMinpolyCondition : Prop := ∀ (f : BinaryPolynomial) (k : ℕ) (a : ℝ), PosTopCardEventuallyCurryIffData f 1 (2 * k) → (minpoly ℚ a).natDegree = 2 → 2 ≤ k →
  finInf f 1 (2 * k) a = k → ValFrameCondition f ∨ ∃ b, CardFilterCondition f k a b

def BinaryPolynomialCondition_5 : Prop := ∀ (f : BinaryPolynomial) (k : ℕ) (a b ε : ℝ), 2 ≤ k → 0 < ε → CardFilterCondition f k a b → ∃ (H : BinaryPolynomial) (C : ℝ), H ≠ 0 ∧
  AtTopHQCondition (TopIdentitySignIdentityCondition 1 a) fun S => ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S → val H z ≠ 0 →
    (z.2 : ℝ) ≤ C * (1 + |(val f z : ℝ)|) ^ (4 * k + 2) ∧
    |(z.1 : ℝ) - a * z.2 - b| * z.2 ≤ C * (1 + |(val f z : ℝ)|) ^ (1 + ε)

def ArithmeticDeductionCondition_16 : Prop := MvPolynomialReflMoveIntegerCases → BinaryPolynomialCondition_5

def BinaryPolynomialIrrationalCondition : Prop := ∀ (f : BinaryPolynomial) (k : ℕ) (a b : ℝ), Irrational a → (minpoly ℚ a).natDegree = 2 → 2 ≤ k →
  CardFilterCondition f k a b → AtTopHQCondition (TopIdentitySignIdentityCondition 1 a) (IsHomogeneousEvalCondition_2 f)

def MvPolynomialSupportCondition_2 : Prop := ∀ (F : MvPolynomial (Fin 2) ℝ) (k : ℕ) (e : ℝ), 2 ≤ k → 0 < e →
  (∀ m ∈ F.support, (m 0 + m 1 < 2 * k ∨ (m 0 = k ∧ m 1 = k)) ∧ ¬ (m 0 + 1 = k ∧ m 1 = k)) →
  (∃ m ∈ F.support, m 0 = k ∧ m 1 = k) → ∃ C : ℝ, 1 ≤ C ∧ ∀ (B σ G : ℝ) (s t : Fin 2 → ℝ), C ≤ B → C ≤ σ * B → σ ≤ B →
    G ≤ σ ^ 2 * B ^ k → 0 < s 0 * s 1 → 0 < t 0 * t 1 → (∀ i, σ ≤ |s i| ∧ |s i| ≤ 2 * σ ∧ e * B ≤ |t i| ∧
      e * |t i| ≤ B ∧ |eval ![s i, t i] ((pderiv 0)^[k - 2] F)| ≤ G) →
    |s 0 - s 1| ≤ C * (G / (σ * B ^ k) + |t 0 - t 1| * σ / B)

def ArithmeticDeductionCondition_18 : Prop := MvPolynomialReflMoveIntegerCases → SubringClosureCondition_2 → IrrationalMinpolyCondition → BinaryPolynomialCondition_5 → MvPolynomialSupportCondition_2 → BinaryPolynomialIrrationalCondition

def BinaryPolynomialLamCondition_4 : Prop := ∀ (f : BinaryPolynomial) (lam : ℚ), PosTopCardEventuallyCurryIffData f lam 2 → 0 < lam → (cardGt_3 f lam 2).natTrailingDegree = 0 →
  BinaryPolynomialPolynomialCondition f

def BinaryPolynomialLamCondition_3 : Prop := ∀ (f : BinaryPolynomial) (lam μ : ℚ) (a : ℝ), PosTopCardEventuallyCurryIffData f lam μ → 0 < lam → 0 < a →
  PosTopCardEventuallyCurryIffData (rename (Equiv.swap 0 1) f) (1 / lam) (μ / lam) ∧
  finInf (rename (Equiv.swap 0 1) f) (1 / lam) (μ / lam) (a ^ (-(1 / lam : ℝ))) = finInf f lam μ a

def LamSwapCondition : Prop := ∀ (lam : ℚ) (a κ c : ℝ), 0 < lam → 0 < a → 0 < κ →
  AtTopHQCondition (TopIdentitySignIdentityCondition lam a) (· ⊆ Prod.swap ⁻¹' TopIdentitySignIdentityCondition (1 / lam) (a ^ (-(1 / lam : ℝ))) κ c)

def MatrixCondition_5 : Prop := ∀ (σ : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial) (f : BinaryPolynomial) (S : Set (ℚ × ℚ)), finsuppEqAdd σ 0 = 0 →
  (∀ z, ev (σ f) z = ev f (finsuppEqAdd σ z)) ∧ Function.Bijective (finsuppEqAdd σ) ∧
  (∀ M : ℤ, 0 < M → ∃ M' : ℤ, 0 < M' ∧ ∀ z : ℤ × ℤ, M' ∣ z.1 → M' ∣ z.2 → ∃ w : ℤ × ℤ, M ∣ w.1 ∧ M ∣ w.2 ∧
    finsuppEqAdd σ ((z.1 : ℚ), (z.2 : ℚ)) = ((w.1 : ℚ), (w.2 : ℚ))) ∧
  (ValFrameCondition (σ f) → ValFrameCondition f) ∧ (BinaryPolynomialPolynomialCondition (σ f) → BinaryPolynomialPolynomialCondition f) ∧ (ArithmeticActionCondition (σ f) (finsuppEqAdd σ ⁻¹' S) → ArithmeticActionCondition f S) ∧
  ((∀ z : ℤ × ℤ, ∃ w : ℤ × ℤ, finsuppEqAdd σ ((w.1 : ℚ), (w.2 : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ))) →
    IsHomogeneousEvalCondition_2 (σ f) S → IsHomogeneousEvalCondition_2 f (finsuppEqAdd σ '' S))

def BinaryPolynomialLamCondition_8 : Prop := ∀ (f : BinaryPolynomial) (lam μ : ℚ) (a : ℝ), PosTopCardEventuallyCurryIffData f lam μ → 0 < lam → 0 < a → 1 ≤ finInf f lam μ a →
  ¬ (lam.den = 1 ∧ ∃ r : ℚ, a = r) → ¬ (lam.num = 1 ∧ ∃ r : ℚ, a ^ lam.den = r) →
  AtTopHQCondition (TopIdentitySignIdentityCondition lam a) (IsHomogeneousEvalCondition_2 f) ∨ ValFrameCondition f ∨ (BinaryPolynomialPolynomialCondition f ∧ finInf f lam μ a = 1)

def MatrixConditionFilterCondition : Prop := BinaryPolynomialCondition → MatrixCondition_5 → BinaryPolynomialLamCondition_3 → LamSwapCondition → BinaryPolynomialLamCondition_2 → FilterCondition → BinaryPolynomialFinInfCondition_3 → BinaryPolynomialIrrationalCondition_2 →
  BinaryPolynomialMinpolyCondition → BinaryPolynomialIrrationalCondition → BinaryPolynomialLamCondition_4 → BinaryPolynomialLamCondition_8

def BinaryPolynomialCardGtCondition : Prop := ∀ (f : BinaryPolynomial) (n : ℕ) (μ a s : ℚ), PosTopCardEventuallyCurryIffData f n μ → 1 ≤ n → s ≠ 0 → ∃ σ : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial,
  (∀ z, finsuppEqAdd σ z = (s * z.1 + a * z.2 ^ n, z.2)) ∧ PosTopCardEventuallyCurryIffData (σ f) n μ ∧
  (cardGt_3 (σ f) n μ).natTrailingDegree = finInf f n μ a ∧ (σ f).degreeOf 0 = f.degreeOf 0 ∧
  (n = 1 → (σ f).totalDegree = f.totalDegree)

def BinaryPolynomialFinInfCondition : Prop := ∀ (f : BinaryPolynomial) (q : ℕ) (μ : ℚ) (a : ℝ), PosTopCardEventuallyCurryIffData f (1 / q) μ → 1 ≤ q → 0 < a →
  q * finInf f (1 / q) μ a ≤ (cardGt_3 f (1 / q) μ).natDegree

def LamTotalDegreeCondition (f : BinaryPolynomial) (lam : ℚ) : Prop := ∀ S : Set (ℚ × ℚ), AtTopHQCondition (SubDegLowFlagData lam) (· ⊆ S) →
  ((3 ≤ f.totalDegree ∧ lam ≤ 1) ∨ SubringOrderExponentTestData S) → AtTopHQCondition (SubDegLowFlagData lam) (IsHomogeneousEvalCondition_2 f) ∨ ArithmeticActionCondition f S ∨
    (¬ (3 ≤ f.totalDegree ∧ lam ≤ 1) ∧ f.degreeOf 0 ≤ 1)

def BinaryPolynomialTotalDegreeCondition_7 : Prop := ∀ (f : BinaryPolynomial) (n : ℕ) (μ a : ℚ) (S : Set (ℚ × ℚ)), PosTopCardEventuallyCurryIffData f n μ → 1 ≤ n → AtTopHQCondition (TopIdentitySignIdentityCondition n a) (· ⊆ S) →
  3 ≤ f.totalDegree → (n = 1 ∨ 2 ≤ f.degreeOf 0) →
  (∀ g : BinaryPolynomial, PosTopCardEventuallyCurryIffData g n μ → (cardGt_3 g n μ).natTrailingDegree = finInf f n μ a → LamTotalDegreeCondition g n) →
  AtTopHQCondition (TopIdentitySignIdentityCondition n a) (IsHomogeneousEvalCondition_2 f) ∨ ArithmeticActionCondition f S

def MatrixConditionCondition_18 : Prop := BinaryPolynomialCondition → MatrixCondition_5 → BinaryPolynomialCardGtCondition → BinaryPolynomialTotalDegreeCondition_7

def BinaryPolynomialLamCondition_7 : Prop := ∀ (f : BinaryPolynomial) (lam μ : ℚ) (a : ℝ) (S : Set (ℚ × ℚ)), PosTopCardEventuallyCurryIffData f lam μ → 0 < lam → 0 < a →
  1 ≤ finInf f lam μ a → AtTopHQCondition (TopIdentitySignIdentityCondition lam a) (· ⊆ S) → 3 ≤ f.totalDegree → 2 ≤ f.degreeOf 1 → (lam ≤ 1 ∨ 2 ≤ f.degreeOf 0) →
  (∀ (g : BinaryPolynomial) (n : ℕ) (ν : ℚ), PosTopCardEventuallyCurryIffData g n ν → 1 ≤ n → (cardGt_3 g n ν).natTrailingDegree = finInf f lam μ a →
    ((n : ℚ) = lam ∨ finInf f lam μ a < (cardGt_3 f lam μ).natDegree) → LamTotalDegreeCondition g n) →
  AtTopHQCondition (TopIdentitySignIdentityCondition lam a) (IsHomogeneousEvalCondition_2 f) ∨ ArithmeticActionCondition f S

def MatrixConditionCondition_19 : Prop := BinaryPolynomialCondition → MatrixCondition_5 → BinaryPolynomialLamCondition_6 → BinaryPolynomialLamCondition_8 → BinaryPolynomialTotalDegreeCondition_7 → BinaryPolynomialLamCondition_3 → LamSwapCondition → BinaryPolynomialFinInfCondition →
  BinaryPolynomialLamCondition_7

def MvPolynomialSmallAevalIsLeftData : Prop := ∀ (f : BinaryPolynomial) (lam : ℚ), f ≠ 0 → 0 < lam → LamTotalDegreeCondition f lam

def ArithmeticDeductionCondition_5 : Prop := BinaryPolynomialCondition → BinaryPolynomialLamCondition_5 → BinaryPolynomialTotalDegreeCondition_3 → BinaryPolynomialTotalDegreeCondition_4 → BinaryPolynomialLamCondition_7 → MvPolynomialSmallAevalIsLeftData

def QuantitativeImpl : Prop := ∀ f : BinaryPolynomial, 3 ≤ f.totalDegree → IsHomogeneousEvalCondition_2 f arithmeticAbelianHeights_3 ∨ ArithmeticActionCondition f arithmeticAbelianHeights_3

def FamQuantitativeCondition_3 : Prop := BinaryPolynomialCondition → BinaryPolynomialLamCondition_9 → BinaryPolynomialTotalDegreeCondition_3 → MatrixCondition_5 → BinaryPolynomialLamCondition_7 → MvPolynomialSmallAevalIsLeftData → QuantitativeImpl

def sumsTailGt : Prop := ∀ f : BinaryPolynomial, IsHomogeneousEvalCondition_2 f Set.univ ∨ ArithmeticActionCondition f Set.univ

def MatrixConditionQuantitativeCondition : Prop := BinaryPolynomialCondition → MatrixCondition_5 → BinaryPolynomialTotalDegreeCondition_4 → QuantitativeImpl → sumsTailGt

def IsIntegralAdjoinCondition : Prop := ∀ (G : BinaryPolynomial) (p q : ℚ[X]), Irreducible G → (0 < p.natDegree ∨ 0 < q.natDegree) →
  aeval ![p, q] G = 0 → ∃ (p₀ q₀ : ℚ[X]) (E : Finset (ℤ × ℤ)), ∀ z : ℤ × ℤ, val G z = 0 → z ∉ E →
    ∃ t : ℤ, (p₀.eval (t : ℚ), q₀.eval (t : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ))

def BinaryPolynomialIrreducibleCondition : Prop := ∀ f G : BinaryPolynomial, Irreducible G → ∃ (E : Finset ℚ) (C : ℝ) (A : ℕ), ∀ z : ℤ × ℤ, val G z = 0 →
  val f z ∉ E → logHeightLeFinrank_2 z ≤ C * (1 + |(val f z : ℝ)|) ^ A

def BinaryPolynomialAevalCondition : Prop := ∀ f H : BinaryPolynomial, H ≠ 0 → ∃ (L : Finset (ℚ[X] × ℚ[X])) (C : ℝ),
  (∀ l ∈ L, aeval ![l.1, l.2] f = Polynomial.X) ∧ ∀ N : ℝ, 1 ≤ N → ∀ T : Finset ℚ,
    (∀ r ∈ T, |(r : ℝ)| ≤ N ∧ ∃ z : ℤ × ℤ, val H z = 0 ∧ val f z = r ∧
      ∀ l ∈ L, (l.1.eval r, l.2.eval r) ≠ ((z.1 : ℚ), (z.2 : ℚ))) → (T.card : ℝ) ≤ C * N ^ (1 / 2 : ℝ)

def ArithmeticConditionCondition_72 : Prop := ArithmeticCondition_12 → IccPolynomialCondition → IsIntegralAdjoinCondition → BinaryPolynomialIrreducibleCondition → BinaryPolynomialAevalCondition

def BinaryPolynomialInjOnCondition : Prop := ∀ (f : BinaryPolynomial) (S : Set (ℚ × ℚ)), PrimeNeZeroCondition f S →
  ¬ Set.InjOn (val f) {z | ((z.1 : ℚ), (z.2 : ℚ)) ∈ S}

def BinaryPolynomialBddBelowCondition : Prop := ∀ (f : BinaryPolynomial) (S : Set (ℚ × ℚ)), PrimeNeZeroCondition f S → BddBelow (Set.range (val f)) → ValFrameCondition f

def BinaryPolynomialInjectiveCondition : Prop := ∀ f : BinaryPolynomial, BinaryPolynomialPolynomialCondition f → ¬ Function.Injective (val f)

def MatrixConditionCondition_23 : Prop := MatrixCondition_5 → BinaryPolynomialInjOnCondition ∧ BinaryPolynomialBddBelowCondition ∧ BinaryPolynomialInjectiveCondition

def PrimeZModCondition_27 {q : ℕ} (χ : DirichletCharacter ℤ q) (m : ℕ) : Prop :=
  0 < m ∧ ∀ l : ℕ, l.Prime → χ (l : ZMod q) = -1 → Even (m.factorization l)

def ValuationCondition_2 : Prop := ∀ Δ : ℤ, ¬ IsSquare Δ → ∃ (q : ℕ) (χ : DirichletCharacter ℤ q), 0 < q ∧ χ ≠ 1 ∧
  ∀ x y : ℤ, x ^ 2 - Δ * y ^ 2 ≠ 0 → PrimeZModCondition_27 χ (x ^ 2 - Δ * y ^ 2).natAbs

def DirichletCharacterSqrtCondition : Prop := ∀ (q : ℕ) (χ : DirichletCharacter ℤ q), 0 < q → χ ≠ 1 → ∃ C : ℝ, ∀ Y : ℝ, 2 ≤ Y →
  ∀ T : Finset ℕ, (∀ m ∈ T, PrimeZModCondition_27 χ m ∧ (m : ℝ) ≤ Y) → ∑ m ∈ T, (1 / m : ℝ) ≤ C * Real.sqrt (Real.log Y)

def DirichletCharacterCardCondition : Prop := ∀ (q : ℕ) (χ : DirichletCharacter ℤ q), 0 < q → χ ≠ 1 → ∃ C : ℝ, ∀ Y : ℝ, 2 ≤ Y →
  ∀ T : Finset ℕ, (∀ m ∈ T, PrimeZModCondition_27 χ m ∧ (m : ℝ) ≤ Y) → (T.card : ℝ) ≤ C * Y / Real.sqrt (Real.log Y)

def ArithmeticDeductionCondition_6 : Prop := DirichletCharacterSqrtCondition → DirichletCharacterCardCondition

def BinaryPolynomialLandauFewCondition_2 : Prop := ∀ f : BinaryPolynomial, ValFrameCondition f → LandauFew f

def ValuationConditionCondition_43 : Prop := IccPolynomialCondition → ValuationCondition_2 → DirichletCharacterCardCondition → BinaryPolynomialLandauFewCondition_2

def BinaryPolynomialLandauFewCondition : Prop := ∀ f : BinaryPolynomial, LandauFew f → ∃ n : ℕ, (n : ℚ) ∉ Set.range (val f)

def FewIfBelowCondition : Prop := BinaryPolynomialBddBelowCondition → sumsTailGt → BinaryPolynomialAevalCondition → BinaryPolynomialLandauFewCondition_2 → FewIfBelow

def FewIfBelowNotOntoNatCondition : Prop := FewIfBelow → BinaryPolynomialLandauFewCondition → NotOntoNat

def BinaryPolynomialUnivCondition : Prop := ∀ (f : BinaryPolynomial) (S : Set (ℚ × ℚ)), S = arithmeticAbelianHeights_3 ∨ S = Set.univ → IsHomogeneousEvalCondition_2 f S →
  (∀ n : ℕ, ∃ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ∧ val f z = n) → ∃ (L : Finset (ℚ[X] × ℚ[X])) (n₀ : ℕ),
    ∀ n : ℕ, n₀ ≤ n → ∃ l ∈ L, ∃ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ∧ val f z = n ∧
      (l.1.eval (n : ℚ), l.2.eval (n : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ))

def ArithmeticDeductionCondition_13 : Prop := BinaryPolynomialAevalCondition → BinaryPolynomialUnivCondition

def EvalCondition_3 : Prop := ∀ L : Finset (ℚ[X] × ℚ[X]), ∃ x y : ℕ, ∀ l ∈ L, ∀ r : ℚ,
  (l.1.eval r, l.2.eval r) ≠ ((x : ℚ), (y : ℚ))

def EvalConditionNoIntPairingCondition : Prop := sumsTailGt → BinaryPolynomialUnivCondition → EvalCondition_3 → BinaryPolynomialInjOnCondition → BinaryPolynomialInjectiveCondition → BinaryPolynomialLandauFewCondition_2 → BinaryPolynomialLandauFewCondition →
  NoIntPairing

def FrameDerivationCondition (f : BinaryPolynomial) : Prop := ∃ e : ℕ × ℕ ≃ ℕ, ∀ x y : ℕ, val f ((x : ℤ), (y : ℤ)) = (e (x, y) : ℚ)

def BinaryPolynomialTotalDegreeCondition_9 : Prop := ∀ f : BinaryPolynomial, FrameDerivationCondition f → f.totalDegree ≤ 2

def QuantitativeEvalConditionCondition : Prop := QuantitativeImpl → BinaryPolynomialUnivCondition → EvalCondition_3 → BinaryPolynomialInjOnCondition → BinaryPolynomialLandauFewCondition_2 → BinaryPolynomialLandauFewCondition → BinaryPolynomialTotalDegreeCondition_9

def BinaryPolynomialTotalDegreeCondition_11 : Prop := ∀ f : BinaryPolynomial, FrameDerivationCondition f → f.totalDegree ≤ 2 →
  ∃ d e g : ℚ, 2 * f = (X 0 + X 1) ^ 2 + C d * X 0 + C e * X 1 + C g

def ArithmeticDeductionCondition_21 : Prop := BinaryPolynomialInjOnCondition → BinaryPolynomialLandauFewCondition_2 → BinaryPolynomialLandauFewCondition → BinaryPolynomialTotalDegreeCondition_11

def BinaryPolynomialCondition_3 : Prop := ∀ (f : BinaryPolynomial) (d e g : ℚ), FrameDerivationCondition f → 2 * f = (X 0 + X 1) ^ 2 + C d * X 0 + C e * X 1 + C g →
  g = 0 ∧ ((d = 3 ∧ e = 1) ∨ (d = 1 ∧ e = 3))

def PairingUniqueCondition : Prop := BinaryPolynomialTotalDegreeCondition_9 → BinaryPolynomialTotalDegreeCondition_11 → BinaryPolynomialCondition_3 → PairingUnique

structure BirationalData : Prop where
  addIdentity_54 : ArithmeticSmoothCurveCondition
  monoHs : BinaryPolynomialCondition
  matrixInl : SubringClosureCondition_2
  divNonnegRpowNonneg : IccPolynomialCondition
  lamSupport : BinaryPolynomialLamCondition
  lamFinInf : ArithmeticDeductionCondition_7
  lamPolynomialBound : ArithmeticDeductionCondition_4
  lamHtop : ArithmeticDeductionCondition_17
  hcaseExistsSupport : BinaryPolynomialTotalDegreeCondition_3
  addSubgroupLaurentPolynomial : BinaryPolynomialTotalDegreeCondition_4
  lamOdd : ArithmeticDeductionCondition_8
  rpowNonneg : IrrationalMinpolyCondition
  hEvenHdense : FilterConditionCondition_3
  corollariesInProof_5 : BinaryPolynomialLamCondition_2
  finInfCoeff : BinaryPolynomialFinInfCondition_2
  notExistsNotLt : BinaryPolynomialSupportCondition
  cardCondition_11 : ArithmeticDeductionCondition_12
  hmultMulOne : ArithmeticDeductionCondition_11
  hprodAlgebraMap : BinaryPolynomialMinpolyCondition
  hsuppPoly : ArithmeticDeductionCondition_16
  pderivFinsupp : MvPolynomialSupportCondition_2
  hcentSumBound : ArithmeticDeductionCondition_18
  lamInProof_29 : BinaryPolynomialLamCondition_4
  lamNe : BinaryPolynomialLamCondition_3
  lamHc : LamSwapCondition
  transport : MatrixCondition_5
  lamLeOrGt : MatrixConditionFilterCondition
  dIdentityMvPolynomial : BinaryPolynomialCardGtCondition
  keyCardGt : BinaryPolynomialFinInfCondition
  hcaseDen : MatrixConditionCondition_18
  hEvenLam : MatrixConditionCondition_19
  lamLogBound : ArithmeticDeductionCondition_5
  inrDegreeOf : FamQuantitativeCondition_3
  keyUniv : MatrixConditionQuantitativeCondition
  parameter : IsIntegralAdjoinCondition
  maxInProof_16 : BinaryPolynomialIrreducibleCondition
  submoduleBinaryPolynomial_2 : ArithmeticConditionCondition_72
  arithmeticDeduction_2 : MatrixConditionCondition_23
  valuationLtOne_11 : ValuationCondition_2
  hgoodIocNonneg : DirichletCharacterSqrtCondition
  addNonnegLogNonneg : ArithmeticDeductionCondition_6
  landauFew : ValuationConditionCondition_43
  pushNotInProof_3 : BinaryPolynomialLandauFewCondition
  hlowerEqLandauFew : FewIfBelowCondition
  bddBelowRange : FewIfBelowNotOntoNatCondition
  hmissEvalCondition : ArithmeticDeductionCondition_13
  imageEval : EvalCondition_3
  hmapsHsurj : EvalConditionNoIntPairingCondition
  totalDegreeInjOn_2 : QuantitativeEvalConditionCondition
  exfalsoInProof : ArithmeticDeductionCondition_21
  ltTrichotomyEquiv : BinaryPolynomialCondition_3
  projectiveExistsDualEqOne : PairingUniqueCondition

theorem BirationalData.pairingAndFewValues (h : BirationalData) (J : matrixFderiv) (K : ArithmeticCondition_12) :
    NotOntoNat ∧ FewIfBelow ∧ PairingUnique ∧ NoIntPairing := by
  have c := h.addIdentity_54 J
  have d := h.lamFinInf h.lamSupport
  have a := h.lamPolynomialBound h.lamSupport
  have t := h.lamLeOrGt h.monoHs h.transport h.lamNe h.lamHc h.corollariesInProof_5
    (h.hEvenHdense c h.matrixInl h.divNonnegRpowNonneg d) (h.cardCondition_11 c h.matrixInl h.divNonnegRpowNonneg d h.finInfCoeff h.notExistsNotLt)
    (h.hmultMulOne c h.matrixInl d h.rpowNonneg) h.hprodAlgebraMap
    (h.hcentSumBound c h.matrixInl h.rpowNonneg (h.hsuppPoly c) h.pderivFinsupp) h.lamInProof_29
  have s := h.hEvenLam h.monoHs h.transport (h.lamOdd h.lamSupport) t
    (h.hcaseDen h.monoHs h.transport h.dIdentityMvPolynomial) h.lamNe h.lamHc h.keyCardGt
  have m := h.inrDegreeOf h.monoHs a h.hcaseExistsSupport h.transport s
    (h.lamLogBound h.monoHs (h.lamHtop a) h.hcaseExistsSupport h.addSubgroupLaurentPolynomial s)
  have w := h.keyUniv h.monoHs h.transport h.addSubgroupLaurentPolynomial m
  have v := h.submoduleBinaryPolynomial_2 K h.divNonnegRpowNonneg h.parameter h.maxInProof_16
  obtain ⟨o₁, o₂, curInProof⟩ := h.arithmeticDeduction_2 h.transport
  have l := h.landauFew h.divNonnegRpowNonneg h.valuationLtOne_11 (h.addNonnegLogNonneg h.hgoodIocNonneg)
  have b := h.hlowerEqLandauFew o₂ w v l
  exact ⟨h.bddBelowRange b h.pushNotInProof_3, b,
    h.projectiveExistsDualEqOne (h.totalDegreeInjOn_2 m (h.hmissEvalCondition v) h.imageEval o₁ l h.pushNotInProof_3)
      (h.exfalsoInProof o₁ l h.pushNotInProof_3) h.ltTrichotomyEquiv,
    h.hmapsHsurj w (h.hmissEvalCondition v) h.imageEval o₁ curInProof l h.pushNotInProof_3⟩

end Arithmetic.Deduction.BinaryValues
