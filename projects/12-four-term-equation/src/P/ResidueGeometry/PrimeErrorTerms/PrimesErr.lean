import P.ResidueGeometry.PrimeErrorTerms.PowBoundAddBoundLamSqLeData
import P.ResidueGeometry.PrimeErrorTerms.LamSubmoduleCondition

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.Ultralimits.BoundedDegreeCondition RadialMetricAction

def MaxCondition_10 : Prop := ∀ (Q x : ℝ) (w w' : ℤ), 1 ≤ Q → Bd Q x w → w ≤ w' → Bd Q x w'
def MaxCondition_15 : Prop := ∀ (Q x y : ℝ) (w w' : ℤ) [Fact (1 ≤ Q)] [Bd Q x w] [Bd Q y w'], Bd Q (x * y) (w + w')
def MaxCondition_14 : Prop := ∀ (Q x y : ℝ) (w w' : ℤ) [Fact (2 ≤ Q)] [Bd Q x w] [Bd Q y w'], Bd Q (x + y) (max w w' + 1)
def CardConditionCondition_17 : Prop := ∀ (Q x : ℝ) (w : ℤ) (k : ℕ) [Fact (1 ≤ Q)] [Bd Q x w], Bd Q (x ^ k) (k * w)
def CardCondition_41 : Prop := ∀ (Q x : ℝ) (w : ℤ) [Fact (1 ≤ Q)] [Bd Q x w], Bd Q (√x) ((w + 1) / 2)
def CardCondition_34 : Prop := ∀ (Q : ℝ) (k : ℕ) [Fact (2 ≤ Q)], Bd Q (k : ℝ) k
def CardCondition_32 : Prop := ∀ {ι : Type} (Q : ℝ) (s : Finset ι) (f : ι → ℝ) (w : ℤ) (k : ℕ), 1 ≤ Q → (s.card : ℝ) ≤ Q ^ k →
  (∀ i ∈ s, Bd Q (f i) w) → Bd Q (∑ i ∈ s, f i) (k + w)

def PrimesCondition : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) (m m' : ℝ) (q q' : Nat.Primes → Prop),
  S.EvalGtNcardCondition m q → m ≤ m' → (∀ P ∈ S.W, q P → q' P) → S.EvalGtNcardCondition m' q'
def PrimesCondition_2 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) (m m' : ℝ) (q q' : Nat.Primes → Prop),
  S.EvalGtNcardCondition m q → S.EvalGtNcardCondition m' q' → S.EvalGtNcardCondition (m + m') fun P => q P ∧ q' P
def PrimesCardCondition_5 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) {ι : Type} (s : Finset ι) (m : ℝ)
  (r : ι → Nat.Primes → Prop), (∀ i ∈ s, S.EvalGtNcardCondition m (r i)) → S.EvalGtNcardCondition (s.card * m) fun P => ∀ i ∈ s, r i P
def PrimesCardCondition_6 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) (m : ℝ) (q : Nat.Primes → Prop),
  S.EvalGtNcardCondition m q → m < S.W.card → ∃ P ∈ S.W, q P
def PrimesLogCondition_6 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) (q : Nat.Primes → Prop),
  (∀ P ∈ S.W, q P) → S.EvalGtNcardCondition 0 q
def PrimesLogCondition_7 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) (f : Nat.Primes → ℝ) (T ε : ℝ),
  (∀ P, 0 ≤ f P) → 0 < ε → (∀ s : Finset Nat.Primes, ∑ P ∈ s, f P * Real.log (P : ℕ) ≤ T) →
  S.EvalGtNcardCondition (2 * T / ε) fun P => f P ≤ ε
def ExpIsUnitCondition : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) (u : ℤ) (T : ℝ), u ≠ 0 → (|u| : ℝ) ≤ Real.exp T →
  S.EvalGtNcardCondition (2 * T) fun P => ¬ ((P : ℕ) : ℤ) ∣ u ∧ IsUnit (u : ZMod ((P : ℕ) ^ n))

open Classical in
def resLog_2 {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A)
    (Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), ResidueGeometry.ExpSymSubmoduleValuationSubringData (p := p) (A.res p) n η Λ → Prop)
    (n C₀ : ℕ) (C₁ : ℝ) (b C : ℕ) (J : ℝ) : Prop :=
    ∀ Λ : Finset ℝ, (∀ l ∈ Λ, Real.log J ^ b / 2 ≤ l ∧ l ≤ Real.log J ^ b) →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → ResidueGeometry.hiEnd ((Real.log J)⁻¹ ^ 2) l ≤ ResidueGeometry.lo ((Real.log J)⁻¹ ^ 2) l') →
    ∃ 𝒥 : ∀ p : Nat.Primes, J ^ C₀ ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ C₀ →
        ResidueGeometry.ExpSymSubmoduleValuationSubringData (p := p) (A.res p) n ((Real.log J)⁻¹ ^ 2) Λ,
      (∀ p h h', (𝒥 p h h').SubmoduleZModCondition_2 ∧ Q p _ _ _ (𝒥 p h h')) ∧
      ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : MixedSampleSpace → ℤ), C * Real.log J ≤ z → z ≤ C₁ * J → ResidueGeometry.MeasureUniformOnCondition J z L →
        ∃ (y : A.M.F) (supportLeLog : Finset ℕ), A.IsFiniteStepGenerated y ∧ y.firstMoment = 0 ∧
          y.step (Real.log J + 2) = ⊥ ∧ y.step (-(Real.log J + 2)) = ⊤ ∧
          d.D y ≤ (1 + 3 / √(Real.log J)) * (j + 1) * ResidueGeometry.lo ((Real.log J)⁻¹ ^ 2) l *
            ResidueGeometry.windowMass ((Real.log J)⁻¹ ^ 2) * z + Real.log J ^ C ∧
          (supportLeLog.card : ℝ) ≤ (Real.log J)⁻¹ ^ 5 *
            ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card ∧
          ∀ (p : Nat.Primes) h h', p.1 ∉ supportLeLog → ∀ (E : MixedSampleSpace → ZMod ((p : ℕ) ^ n)) (I : Finset MixedAlphabetIndex), IsUniformLocal E →
            SamplePartition.IsSupportedOn (Setoid.ker E) I → SamplePartition.IsSupportedOn (Setoid.ker L) I →
            ResidueGeometry.sizeInProof_3 I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
            dist (A.reduceFiltration p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤
              2 * (Real.log J)⁻¹ ^ 5

def LogResLogCondition : Prop := ∀ {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) (c₀ : ℝ), d.NumberFieldAlgebraMapCondition c₀ → ∀ (n C₀ m b c : ℕ) (C₁ J : ℝ),
  10 ≤ C₀ → n ≤ m → C₀ ≤ m → C₁ ≤ m → c₀ ≤ m → 17 * 1755 ^ n + m + 5 ≤ b → 1729 * 2 ^ n ≤ c →
  10 ^ 6 * ((m : ℝ) + 1) ^ 3 ≤ Real.log J → Real.log J ^ (b * c) ≤ J →
  resLog_2 d (fun p _ _ _ 𝒥 => PrimePowerModules.LamSubmoduleCondition (p := p) 𝒥) n C₀ C₁ b (max (b * c) (10 * ((n + 4) * C₀ + 21))) J

def ContainsSpecialLinearLogCondition : Prop := ∀ {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) (c₀ : ℝ) (n b C : ℕ) (J : ℝ), d.NumberFieldAlgebraMapCondition c₀ → ContainsSpecialLinearImpl n b C c₀ J (Real.log J) →
  resLog_2 d (fun p _ _ _ 𝒥 => PrimePowerModules.LamSubmoduleCondition (p := p) 𝒥) n 10 2 b C J →
  ∃ W : PairMemDomUpperData d n, W.J = J ∧ W.b = b ∧ W.C = C ∧ W.c₀ = c₀

def maxInProof_2 (M n : ℕ) : ℕ := max (max n 10) M
def rootsInProof_2 (M n : ℕ) : ℕ := 17 * 1755 ^ n + maxInProof_2 M n + 5
def cW (n : ℕ) : ℕ := 1729 * 2 ^ n
def maxInProof_13 (M n : ℕ) : ℕ := max (rootsInProof_2 M n * cW n) (10 * ((n + 4) * 10 + 21))

def maxSubmodule (M n : ℕ) : ℕ := maxInProof_13 M n + 10 * (rootsInProof_2 M n + 30) + rootsInProof_2 M n * cW n
def SubmoduleCondition_16 (M n : ℕ) : ℕ := maxSubmodule M n ^ 2 + 10 ^ 6 * (maxInProof_2 M n + 1) ^ 3 + maxInProof_13 M n + 11 * n + 20 + 10 ^ 30
def submoduleInProof_72 (M n : ℕ) : ℕ := 3 ^ SubmoduleCondition_16 M n

def SubmodulePowerSeriesCondition : Prop := ∀ (M n : ℕ) (J : ℝ), (submoduleInProof_72 M n : ℝ) ≤ J → powerSeries ≤ Real.log J ∧
  10 ^ 6 * ((maxInProof_2 M n : ℝ) + 1) ^ 3 ≤ Real.log J ∧ Real.log J ^ (rootsInProof_2 M n * cW n) ≤ J ∧
  ∀ c₀ : ℝ, c₀ ≤ M → ContainsSpecialLinearImpl n (rootsInProof_2 M n) (maxInProof_13 M n) c₀ J (Real.log J)

def SubmoduleMaxCondition : Prop := ∀ {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) (c₀ : ℝ) (M : ℕ), d.NumberFieldAlgebraMapCondition c₀ → c₀ ≤ M →
  ∀ (n : ℕ) (J : ℝ), (submoduleInProof_72 M n : ℝ) ≤ J →
    ∃ W : PairMemDomUpperData d n, W.J = J ∧ W.c₀ = c₀ ∧ W.b = rootsInProof_2 M n ∧ W.C = maxInProof_13 M n ∧ W ∈ {W : PairMemDomUpperData d n | powerSeries ≤ W.t}

def ErrPrimesCondition : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (W : PairMemDomUpperData d n) (j : Fin n) (z : ℝ),
  W.t ^ 2 ≤ z → z ≤ 2 * W.J → ∃ (y : A.M.F) (supportLeLog : Finset ℕ) (err : Nat.Primes → ℝ),
    (A.IsFiniteStepGenerated y ∧ BinaryForms.IsIntegerStepWithin y ⌊W.t ^ (W.b + 5)⌋₊) ∧ PrimesResSubmoduleErrData d W.c₀ W.b W.C W.J (zilberPinkHeightsIdentity W.J W.Λ) W.ζ j z (ResidueGeometry.submoduleInProof_60 z 0) y supportLeLog err

def PrimeNeZeroCondition_40 : Prop := ∀ {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}, α ≠ γ → ∀ (a : σ × Fin n → ℝ≥0),
  SubMembershipCondition (fun j => a (α, j)) (fun j => a (γ, j)) → ∀ (k p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGeometry.ResidueGaussianGeometry p)
  (η : ℝ) (Λ : Finset ℝ) (𝒥 : ResidueGeometry.ExpSymSubmoduleValuationSubringData W n η Λ) (l : ℝ),
  𝒥.SubmoduleZModCondition_2 → 0 < η → η < 1 / 4 → (∀ x ∈ Λ, 0 < x ∧ ResidueGeometry.hiEnd η x ≤ l) → 2 * k + 8 ≤ p →
  ArithmeticCondition_5 (tendstoGtElimDistinct 𝒥) (∑ x ∈ Λ, ResidueGeometry.lo η x ^ 2 * ResidueGeometry.windowMass η) α γ a k
    (η * (n * ∑ x ∈ Λ, ResidueGeometry.lo η x ^ 2 * ResidueGeometry.windowMass η) +
      2 * n * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (Λ.card + 1) ^ 2 * l ^ 2 / p)

def PrimesCondition_4 : Prop := ∀ J : ℝ, (361 : ℝ) ^ 2 ≤ J → J ^ 9 ≤ (idealNeZero J : ℝ)

def SubringMembershipCondition : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (W : PairMemDomUpperData d n),
  ((leCeilPrimes W.b W.J : ℕ) : ℝ) ^ 2 / 3 ≤ zilberPinkHeightsIdentity W.J W.Λ ∧ zilberPinkHeightsIdentity W.J W.Λ ≤ PrimePowerModules.zetaInProof (subringMembership W.J) W.Λ ∧
  PrimePowerModules.zetaInProof (subringMembership W.J) W.Λ ≤ (1 + 3 / W.t ^ 2) * zilberPinkHeightsIdentity W.J W.Λ ∧
  PrimePowerModules.zetaInProof (subringMembership W.J) W.Λ ≤ 2 / 5 * ((leCeilPrimes W.b W.J : ℕ) : ℝ) ^ 2

def primesInProof (J : ℝ) : Finset Nat.Primes := ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime).subtype Nat.Prime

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
    ∀ P ∈ primesInProof J, J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 ∧ ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧ Real.log (P : ℕ) ≤ 11 * Real.log J
def PrimesConditionCondition_3 : Prop := PrimesCondition_4 → PrimesCardCondition_4

def PrimesSupportMonomialCondition_6 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (W : PairMemDomUpperData d n) (j : Fin n) (z : ℝ),
  W.t ^ 2 ≤ z → z ≤ 2 * W.J → ∃ (y : A.M.F) (B : Finset Nat.Primes),
    A.IsFiniteStepGenerated y ∧ BinaryForms.IsIntegerStepWithin y W.subringMembership_7 ∧ d.D y ≤ (1 + W.subringMembership_2) * ((j : ℕ) + 1) * zilberPinkHeightsIdentity W.J W.Λ * z + W.subringMembershipCard_2 ∧
    (B.card : ℝ) ≤ 2 * W.t⁻¹ ^ 3 * idealNeZero W.J + 2 * W.J ^ 4 ∧
    ∀ P ∈ primesInProof W.J, P ∉ B → ∃ E, ZModCondition ((P : ℕ) ^ n) (fun _ : Unit => ResidueGeometry.submoduleInProof_60 z 0) E (W.J⁻¹ ^ 4) ∧
      dist (A.reduceFiltration P y) (W.ζ P E (Pi.single ((), j) 1)) ≤ W.subringMembershipCard
def ErrCondition : Prop := ErrPrimesCondition → PrimesSupportMonomialCondition_6

def PrimesCondition_3 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (W : PairMemDomUpperData d n),
  (∀ P ∈ primesInProof W.J, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) (k : ℕ), α ≠ γ →
    SubMembershipCondition (fun j => a (α, j)) (fun j => a (γ, j)) → 2 * k + 8 ≤ ⌈W.J ^ 10⌉₊ →
    ArithmeticCondition_5 (W.ζ P) (zilberPinkHeightsIdentity W.J W.Λ) α γ a k (W.subringMembershipCard_4 k (∑ q, (a q : ℝ)))) ∧
  ∀ (k : ℕ) (s : ℝ), (k : ℝ) ≤ W.J → 0 ≤ s → s ≤ W.J →
    0 ≤ W.subringMembershipCard_4 k s ∧ W.subringMembershipCard_4 k s ≤ n * ((leCeilPrimes W.b W.J : ℕ) : ℝ) ^ 2 / (2 * W.t ^ 2)
def PrimesConditionCondition : Prop := PrimeNeZeroCondition_40 → PrimesCondition_3

def SubringMembershipSubmoduleCondition : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (W : PairMemDomUpperData d n), ∀ P ∈ primesInProof W.J,
  SubmoduleZModSmulOnePointData (W.ζ P) (zilberPinkHeightsIdentity W.J W.Λ) (subringMembership_3 W.J W.Λ) (leCeilPrimes W.b W.J) ∧
  PrimePowerModules.ValuationSubringMvPolynomial (W.ζ' P) (PrimePowerModules.zetaInProof (subringMembership W.J) W.Λ) ∧
  (∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) (a : σ × Fin n → ℝ≥0),
    IsUniformLocal (fun ω α => E α ω) → dist (W.ζ' P E a) (W.ζ P E a) ≤ W.subringMembershipCard_3 * ∑ q, (a q : ℝ)) ∧
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) a (β : σ → (ZMod ((P : ℕ) ^ n))ˣ),
    IsUniformLocal (fun ω α => E α ω) → W.ζ P (fun α ω => β α * E α ω) a = W.ζ P E a

def CardSizesCondition : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (W : PairMemDomUpperData d n) (𝔖 : Finset ℝ),
  (∀ z ∈ 𝔖, W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J) → 100 * (n : ℝ) * 𝔖.card ≤ W.t ^ 3 →
  ∃ S : PrimesPminLogPminData d n, PowBoundAddBoundLamSqLeData S W.b W.J W.t ∧ S.sizes = 𝔖 ∧ S.c₀ = W.c₀ ∧ S.ζ = W.ζ ∧ S.ζ' = W.ζ'

def PrimesConditionCondition_2 : Prop := PrimesCardCondition_4 → PrimesSupportMonomialCondition_6 → PrimesCondition_3 → SubringMembershipSubmoduleCondition → SubringMembershipCondition → CardSizesCondition

def ContainsSpecialLinearLamCondition : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) (b C : ℕ) (J t : ℝ), PowBoundAddBoundLamSqLeData S b J t →
  ContainsSpecialLinearImpl n b C S.c₀ J t → S.lamBinEntropy_2 ≤ 5 * J ^ 5 ∧ S.algebraicIndependentEqZero ≤ 3 * J ^ (-7 / 8 : ℝ) ∧
    ∀ p : ℝ, 0 ≤ p → p ≤ 2 * J ^ (-1 / 3 : ℝ) → S.binEntropyBound p ≤ S.lam / t ^ 6

def MaxConditionCardConditionCondition : Prop :=
  MaxCondition_10 ∧ MaxCondition_15 ∧ MaxCondition_14 ∧ CardConditionCondition_17 ∧ CardCondition_41 ∧ CardCondition_34 ∧ CardCondition_32 ∧
  PrimesCondition ∧ PrimesCondition_2 ∧ PrimesCardCondition_5 ∧ PrimesCardCondition_6 ∧ PrimesLogCondition_6 ∧ PrimesLogCondition_7 ∧ ExpIsUnitCondition ∧
  SubmoduleMaxCondition ∧ CardSizesCondition ∧ ContainsSpecialLinearLamCondition

end Arithmetic.E
