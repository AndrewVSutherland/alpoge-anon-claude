import P.ResidueGeometry.PrimeErrorTerms.PowBoundAddBoundLamSqLeData
import P.ResidueGeometry.PrimeErrorTerms.LamSubmoduleCondition

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.Ultralimits.BoundedDegreeCondition RadialMetricAction

def MaxCondition_10 : Prop := ∀ (Q x : ℝ) (w w' : ℤ), 1 ≤ Q → Bd Q x w → w ≤ w' → Bd Q x w'
def MaxCondition_15 : Prop := ∀ (Q x y : ℝ) (w w' : ℤ) [Fact (1 ≤ Q)] [Bd Q x w] [Bd Q y w'],
    Bd Q (x * y) (w + w')
def MaxCondition_14 : Prop := ∀ (Q x y : ℝ) (w w' : ℤ) [Fact (2 ≤ Q)] [Bd Q x w] [Bd Q y w'],
    Bd Q (x + y) (max w w' + 1)
def CardConditionCondition_17 : Prop := ∀ (Q x : ℝ) (w : ℤ) (k : ℕ) [Fact (1 ≤ Q)] [Bd Q x w], Bd Q (x ^ k) (k * w)
def CardCondition_41 : Prop := ∀ (Q x : ℝ) (w : ℤ) [Fact (1 ≤ Q)] [Bd Q x w], Bd Q (√x) ((w + 1) / 2)
def CardCondition_34 : Prop := ∀ (Q : ℝ) (k : ℕ) [Fact (2 ≤ Q)], Bd Q (k : ℝ) k
def CardCondition_32 : Prop := ∀ {ι : Type} (Q : ℝ) (s : Finset ι) (f : ι → ℝ) (w : ℤ) (k : ℕ), 1 ≤ Q →
    (s.card : ℝ) ≤ Q ^ k →
  (∀ i ∈ s, Bd Q (f i) w) → Bd Q (∑ i ∈ s, f i) (k + w)

def PrimesCondition : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) (m m' : ℝ)
    (q q' : Nat.Primes → Prop),
  S.EvalGtNcardCondition m q → m ≤ m' → (∀ P ∈ S.W, q P → q' P) → S.EvalGtNcardCondition m' q'
def PrimesCondition_2 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) (m m' : ℝ)
    (q q' : Nat.Primes → Prop),
  S.EvalGtNcardCondition m q → S.EvalGtNcardCondition m' q' → S.EvalGtNcardCondition (m + m') fun P => q P ∧ q' P
def PrimesCardCondition_5 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) {ι : Type}
    (s : Finset ι) (m : ℝ)
  (r : ι → Nat.Primes → Prop), (∀ i ∈ s, S.EvalGtNcardCondition m (r i)) → S.EvalGtNcardCondition (s.card * m) fun P =>
      ∀ i ∈ s, r i P
def PrimesCardCondition_6 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) (m : ℝ)
    (q : Nat.Primes → Prop),
  S.EvalGtNcardCondition m q → m < S.W.card → ∃ P ∈ S.W, q P
def PrimesLogCondition_6 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n)
    (q : Nat.Primes → Prop),
  (∀ P ∈ S.W, q P) → S.EvalGtNcardCondition 0 q
def PrimesLogCondition_7 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) (f : Nat.Primes → ℝ)
    (T ε : ℝ),
  (∀ P, 0 ≤ f P) → 0 < ε → (∀ s : Finset Nat.Primes, ∑ P ∈ s, f P * Real.log (P : ℕ) ≤ T) →
  S.EvalGtNcardCondition (2 * T / ε) fun P => f P ≤ ε
def ExpIsUnitCondition : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) (u : ℤ) (T : ℝ), u ≠ 0 →
    (|u| : ℝ) ≤ Real.exp T →
  S.EvalGtNcardCondition (2 * T) fun P => ¬ ((P : ℕ) : ℤ) ∣ u ∧ IsUnit (u : ZMod ((P : ℕ) ^ n))

def maxInProof_2 (M n : ℕ) : ℕ := max (max n 10) M
def rootsInProof_2 (M n : ℕ) : ℕ := 17 * 1755 ^ n + maxInProof_2 M n + 5
def cW (n : ℕ) : ℕ := 1729 * 2 ^ n
def maxInProof_13 (M n : ℕ) : ℕ := max (rootsInProof_2 M n * cW n) (10 * ((n + 4) * 10 + 21))
def maxSubmodule (M n : ℕ) : ℕ := maxInProof_13 M n + 10 * (rootsInProof_2 M n + 30) + rootsInProof_2 M n * cW n

def PrimeNeZeroCondition_40 : Prop := ∀ {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}, α ≠ γ →
    ∀ (a : σ × Fin n → ℝ≥0),
  SubMembershipCondition (fun j => a (α, j)) (fun j => a (γ, j)) →
      ∀ (k p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGeometry.ResidueGaussianGeometry p)
  (η : ℝ) (Λ : Finset ℝ) (𝒥 : ResidueGeometry.ExpSymSubmoduleValuationSubringData W n η Λ) (l : ℝ),
  𝒥.SubmoduleZModCondition_2 → 0 < η → η < 1 / 4 → (∀ x ∈ Λ, 0 < x ∧ ResidueGeometry.hiEnd η x ≤ l) → 2 * k + 8 ≤ p →
  ArithmeticCondition_5 (tendstoGtElimDistinct 𝒥) (∑ x ∈ Λ, ResidueGeometry.lo η x ^ 2 * ResidueGeometry.windowMass η) α γ a k
    (η * (n * ∑ x ∈ Λ, ResidueGeometry.lo η x ^ 2 * ResidueGeometry.windowMass η) +
      2 * n * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (Λ.card + 1) ^ 2 * l ^ 2 / p)

def PrimesCondition_4 : Prop := ∀ J : ℝ, (361 : ℝ) ^ 2 ≤ J → J ^ 9 ≤ (idealNeZero J : ℝ)

def primesInProof (J : ℝ) : Finset Nat.Primes := ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter
    Nat.Prime).subtype Nat.Prime

namespace PairMemDomUpperData
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (W : PairMemDomUpperData d n)
def subringMembership_7 : ℕ := ⌊W.t ^ (W.b + 5)⌋₊
def subringMembership_2 : ℝ := 3 / √W.t
def subringMembershipCard_2 : ℝ := 2 * W.t ^ 2 * (W.t ^ (W.b + W.C) + 2 * W.c₀ * W.t ^ (2 * W.b + 10))
def subringMembershipCard : ℝ := 2 * W.t ^ 2 * (3 + 2 * W.t ^ (W.b - 5))
def subringMembershipCard_3 : ℝ := √(2 * n) * subringMembership W.J * (leCeilPrimes W.b W.J : ℝ)
def subringMembershipCard_4 (k : ℕ) (s : ℝ) : ℝ := subringMembership W.J * (n * zilberPinkHeightsIdentity W.J W.Λ) +
  2 * n * k * (2 + 2 * n + n * s) * (W.Λ.card + 1) ^ 2 * (leCeilPrimes W.b W.J : ℝ) ^ 2 / ⌈W.J ^ 10⌉₊
end PairMemDomUpperData

def PrimesCardCondition_4 : Prop := ∀ J : ℝ, (361 : ℝ) ^ 2 ≤ J → ∀ B : Finset Nat.Primes,
  (B.card : ℝ) ≤ (idealNeZero J : ℝ) / 50 + J ^ 5 → J ^ 9 / 2 ≤ ((primesInProof J) \ B).card ∧
    ∀ P ∈ primesInProof J, J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 ∧ ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧
        Real.log (P : ℕ) ≤ 11 * Real.log J
def PrimesConditionCondition_3 : Prop := PrimesCondition_4 → PrimesCardCondition_4

def ContainsSpecialLinearLamCondition : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) (b C : ℕ) (J t : ℝ),
    PowBoundAddBoundLamSqLeData S b J t →
  ContainsSpecialLinearImpl n b C S.c₀ J t → S.lamBinEntropy_2 ≤ 5 * J ^ 5 ∧ S.algebraicIndependentEqZero ≤ 3 * J ^ (-7 / 8 : ℝ) ∧
    ∀ p : ℝ, 0 ≤ p → p ≤ 2 * J ^ (-1 / 3 : ℝ) → S.binEntropyBound p ≤ S.lam / t ^ 6

def MaxConditionCardConditionCondition : Prop :=
  MaxCondition_10 ∧ MaxCondition_15 ∧ MaxCondition_14 ∧ CardConditionCondition_17 ∧ CardCondition_41 ∧ CardCondition_34 ∧ CardCondition_32 ∧
  PrimesCondition ∧ PrimesCondition_2 ∧ PrimesCardCondition_5 ∧ PrimesCardCondition_6 ∧ PrimesLogCondition_6 ∧ PrimesLogCondition_7 ∧ ExpIsUnitCondition ∧
  ContainsSpecialLinearLamCondition

end Arithmetic.E
