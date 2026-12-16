import P.ResidueGeometry.PrimeErrorTerms.PowBoundAddBoundLamSqLeData
import P.GaussianGeometryMethod.UltralimitSequences.SubgroupEquivBoxPminData
import P.LocalDegreesAtPrimes.PrimeWeightedDegrees.SubgroupEquivBoxPminData
import P.AbcPolynomialMethod.GeneralPosition.TightDep

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.RuleSystemTransfer
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E.InlCondition Arithmetic.E.ValuationSubringMvPolynomial

structure RealDepData {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) (n : ℕ) where
  S : PrimesPminLogPminData d n
  J : ℝ
  Q : ℕ
  π : ℝ
  μ : ℝ
  D₀ : ℝ
  D₁ : ℝ
  realInProof_2 : ℝ
  realInProof_5 : ℝ
  ρ : ℕ
  ρ₀ : ℕ
  k : ℕ

def eNNRealIdentity {σ τ : Type} (φ : (σ → ℤ) → τ → ℤ) (Z : σ → submoduleInProof_16) : τ → submoduleInProof_16 := fun β ω => φ (fun α => Z α ω) β
def topBot {B σ : Type} [Fintype B] [DecidableEq σ] (top bot : B → σ) (c : B → ℤ) (v : σ → ℤ) : σ → ℤ :=
  fun α => v α + ∑ β, if top β = α then c β * v (bot β) else 0
def SubmoduleLiftCondition {B σ : Type} (top bot : B → σ) : Prop := Function.Injective top ∧ ∀ β β', top β ≠ bot β'
def SubgroupEquivSubmoduleCondition {A : ArithmeticGaussianGeometry} {q : Nat.Primes} {σ : Type} [Fintype σ] (Z : σ → submoduleInProof_16) (pt : A.X q) (φ : (σ → ℤ) → σ → ℤ) (p δ : ℝ) : Prop :=
  ∃ g : subgroupEquiv, subalgebraMvPolynomial (submoduleInProof_21 g Z) (eNNRealIdentity φ Z) p ∧ dist (g • pt) pt ≤ δ

namespace RealDepData
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (K : RealDepData d n)
def lam : ℝ := K.S.lam
def erImpl (i : ℕ) : ℝ := K.S.lam / (K.Q : ℝ) ^ i
def L : ℝ := K.J / (K.Q : ℝ) ^ 13
def sig : ℝ := √K.S.κ'
def SubmoduleCondition_8 (c : ℕ) (y : A.M.F) : Prop := A.IsFiniteStepGenerated y ∧ BinaryForms.IsIntegerStepWithin y (c * K.ρ) ∧ d.D y ≤ c * K.D₀
def SubmoduleSubmoduleConditionCondition_2 (y : A.M.F) : Prop := BinaryForms.IsIntegerStepWithin y K.ρ₀ ∧ d.D y ≤ K.D₁
def SubmoduleSubmoduleConditionCondition (y : A.M.F) : Prop := A.IsFiniteStepGenerated y ∧ BinaryForms.IsIntegerStepWithin y (K.Q ^ 10 * K.ρ) ∧ d.D y ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀
def subsemiringMvPolynomial {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → submoduleInProof_16) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e : ℝ) (i c : ℕ) : Prop :=
  K.SubmoduleCondition_8 c y ∧ SubmoduleFinrankBoundCondition K.S Z a y e (i * K.π) (c * K.μ)
def affineHeightImpl {σ : Type} [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) : ℝ := ∑ α, Ultralimits.eNNRealLeMetric n K.S.κ (fun j => a (α, j)) * z α

structure LamLowDepData : Prop where
  hLe_4 : 100 ≤ K.Q
  nStrictBound : 0 < n
  addBound_6 : n ≤ K.Q
  powBoundInProof_9 : (K.Q : ℝ) ^ 60 ≤ K.J
  powBoundInProof_15 : (K.Q : ℝ) ^ 60 ≤ K.lam
  zilberPinkHeightsIdentity : K.lam ^ 2 / 3 ≤ K.S.κ ∧ K.S.κ ≤ K.S.κ' ∧ K.S.κ' ≤ 2 / 5 * K.lam ^ 2
  eXImpl : 0 ≤ K.S.eXImpl ∧ K.S.eXImpl * (K.Q : ℝ) ^ 2 ≤ K.erImpl 60
  tr : K.S.algebraicIndependentEqZero ≤ 1 / (K.Q : ℝ) ^ 60 ∧ K.S.η ≤ 1 / (K.Q : ℝ) ^ 60
  lamBinEntropy : 2 * K.S.c₀ * (K.S.ratFuncSubmodule : ℝ) ^ 2 ≤ K.J / (K.Q : ℝ) ^ 60
  low : K.Q ^ 60 * K.ρ ≤ K.S.ratFuncSubmodule ∧ (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ ≤ K.S.TrdegOverCondition ∧ K.J ≤ K.D₀ ∧ K.lam ≤ K.ρ
  lamBinEntropy_2 : 0 ≤ K.S.lamBinEntropy_2 ∧ K.S.lamBinEntropy_2 ≤ K.μ ∧ (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.S.η * K.μ
  logBound : (K.Q : ℝ) ^ 60 * K.μ < K.S.W.card
  arithmeticOrder : 0 < K.π ∧ (K.Q : ℝ) ^ 60 * Real.exp (-K.realInProof_2) ≤ K.π ∧ (K.Q : ℝ) ^ 60 * Real.exp (n * K.S.memOfValuationLeOne - K.realInProof_2) ≤ K.π
  logDetEqMax : 0 ≤ K.realInProof_2 ∧ 0 ≤ K.S.memOfValuationLeOne ∧ K.realInProof_2 + K.S.memOfValuationLeOne ≤ K.J / (K.Q : ℝ) ^ 60 ∧
    K.J / (K.Q : ℝ) ^ 12 + 2 * K.realInProof_2 ≤ K.realInProof_5 ∧ K.realInProof_5 ≤ 2 * (K.J / (K.Q : ℝ) ^ 12)
  sizes : K.realInProof_2 ∈ K.S.sizes ∧ ∀ i : ℕ, i ≤ K.Q ^ 13 + 1 → K.realInProof_5 + i * K.L ∈ K.S.sizes
  subInProof : ∀ P ∈ K.S.W, K.lam ^ 3 ≤ (P : ℕ) ∧ ((P : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  nodes : 2 ≤ K.k ∧ K.k * K.ρ₀ ≤ K.ρ ∧ K.k * K.D₁ ≤ K.D₀

def StdSubmoduleCondition : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → submoduleInProof_16) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0),
  (∀ α, z α ∈ K.S.sizes ∧ SizedImpl (Z α) (z α) 0) → Fintype.card σ ≤ K.Q ^ 15 → ∑ x, (a x : ℝ) ≤ (K.Q : ℝ) ^ 28 →
  ∃ y, K.SubmoduleSubmoduleConditionCondition_2 y ∧ K.subsemiringMvPolynomial Z a y (K.erImpl 60) 100 1 ∧ d.D y ≤ K.affineHeightImpl z a + K.erImpl 60 * K.lam * K.J
structure SubmoduleFactorialBoundCardSizesData {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → submoduleInProof_16) (z : σ → ℝ) (α γ : σ) (a : σ × Fin n → ℝ≥0)
    (y : A.M.F) : Prop where
  hElimGt : LocMeasureCondition Z z 0
  factorialBound : ∀ δ, K.realInProof_2 ≤ z δ
  card : Fintype.card σ ≤ K.Q ^ 15
  ne : α ≠ γ
  completionIdentity : z γ + K.realInProof_2 ≤ z α
  cardGt_2 : K.SubmoduleSubmoduleConditionCondition_2 y
  residueEqZero : K.subsemiringMvPolynomial Z a y (K.erImpl 60) 100 1
  ilImpl : SubMembershipCondition (fun j => a (α, j)) fun j => a (γ, j)
  sum : ∑ x, (a x : ℝ) ≤ (K.Q : ℝ) ^ 28
def SubmoduleExpCondition_7 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → submoduleInProof_16) (z : σ → ℝ) (α γ : σ) (a : σ × Fin n → ℝ≥0)
  (y : A.M.F), K.SubmoduleFactorialBoundCardSizesData Z z α γ a y → ∃ h : ℕ → A.M.F,
    (∀ u : ℕ, (u : ℝ) ≤ Real.exp K.J → K.subsemiringMvPolynomial (submoduleInProof_42 Z α γ 1 u) ((K.k : ℝ≥0) • a) (h u) (K.k * (2 * K.erImpl 60)) 98 2) ∧
    K.S.EvalGtNcardCondition K.μ fun q => ∀ m : ℕ, dist ((A.pl q).isUnitIffEval ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • h 0))
      ((A.pl q).isUnitIffEval ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • h ((q : ℕ) ^ m))) ≤ m * K.erImpl 60
def SubmoduleExpCondition_12 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → submoduleInProof_16) (z : σ → ℝ) (α γ : σ) (a : σ × Fin n → ℝ≥0)
  (y : A.M.F), K.SubmoduleFactorialBoundCardSizesData Z z α γ a y → ∃ h : ℕ → A.M.F,
    (∀ s : ℕ, (s : ℝ) ≤ Real.exp (3 * K.J) →
      K.subsemiringMvPolynomial (submoduleInProof_42 Z α γ 1 (-(s : ℤ))) ((K.k : ℝ≥0) • a) (h s) (K.k * (2 * K.erImpl 60)) 98 2) ∧
    ∀ (s u G L : ℕ) (a₀ : ℤ), 0 < s → u ∣ s → 0 < L → ∃ c : ℤ, a₀ < c ∧ c ≤ a₀ + L ∧
      L * BoundCondition.logRel A u G ((h 0).step c) ((h s).step ((c : ℝ) - G * K.k)) ≤ K.k * d.D y - d.D (h 0) + K.J
structure Std : Prop where
  num : K.LamLowDepData
  gMemPow : K.StdSubmoduleCondition
  step : K.SubmoduleExpCondition_7
  con : K.SubmoduleExpCondition_12
end RealDepData

def insertRange_3 (J t : ℝ) (Q : ℕ) : ℝ := J / (Q : ℝ) ^ 12 + 2 * t ^ 2
open Classical in
def insertRange_5 (J t : ℝ) (Q : ℕ) : Finset ℝ :=
  insert (t ^ 2) ((Finset.range (Q ^ 13 + 2)).image fun i : ℕ => insertRange_3 J t Q + i * (J / (Q : ℝ) ^ 13))
def insertRangeSubmodule {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) (b : ℕ) (J t : ℝ) (Q : ℕ) : RealDepData d n where
  S := S
  J := J
  Q := Q
  π := J ^ (-1 / 2 : ℝ)
  μ := J ^ 6
  D₀ := J ^ 2
  D₁ := J ^ (5 / 4 : ℝ)
  realInProof_2 := t ^ 2
  realInProof_5 := insertRange_3 J t Q
  ρ := ⌊J ^ (1 / 10 : ℝ)⌋₊
  ρ₀ := ⌊t ^ (b + 16)⌋₊
  k := Q ^ 122
structure submoduleInProof_22 {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) (b C : ℕ) (J t : ℝ) (Q : ℕ) : Prop where
  num : PowBoundAddBoundLamSqLeData S b J t
  factorialBound : ContainsSpecialLinearImpl n b C S.c₀ J t
  hLe_4 : 100 ≤ Q
  nStrictBound : 0 < n
  addBound_6 : n ≤ Q
  hLe_6 : (Q : ℝ) ^ 200 ≤ t
  sizes : S.sizes = insertRange_5 J t Q

end Arithmetic.E.RuleSystemTransfer
