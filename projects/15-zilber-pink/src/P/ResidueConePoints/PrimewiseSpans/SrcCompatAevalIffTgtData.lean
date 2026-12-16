module
public import P.GaloisReductionEstimates.PrimeDigitCones.DigitsCore

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

def toFunToLex (τ h : ℝ) : ℝ := Real.sqrt (3 * τ ^ ((3 : ℝ) / 4) + τ * h)

def rankLeMinpoly (S : ℝ) : ℝ := S⁻¹ ^ 20

def UltrafilterFilterAtTopUniformOnData (ω : TotalDegreeRegularCondition) (S G : ℝ) : Prop :=
  100 ≤ S ∧ S ^ 50 ≤ G ∧ Real.log G ≤ S ∧ G ^ 1000 ≤ ω.Λ

section Family
variable {σ : Type} [Fintype σ] [DecidableEq σ]

def SubmoduleCondition_2 {m : ℕ} [NeZero m] (τ : ℝ) (E : σ → MixedSampleSpace → ZMod m) (V : σ → MixedSampleSpace → ℤ) : Prop :=
  IsUniformLocal (fun o α => E α o) ∧ ∀ α, eventProbability (fun o => E α o ≠ submoduleInProof_2 m (V α) o) ≤ τ

def lamInProof (ω : TotalDegreeRegularCondition) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (V : σ → MixedSampleSpace → ℤ) : Prop :=
  (∀ α, Loc (V α)) ∧ (Fintype.card σ : ℝ) ≤ S ∧
    ∀ P ∈ ω.S, (∀ α, MeasurableCondition n (a P α)) ∧ (∀ α m μ, (a P α m μ : ℝ) ≤ S) ∧ (n : ℝ) * Real.log P ≤ S ∧
      ∃ E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n), SubmoduleCondition_2 (rankLeMinpoly S) E V

def MatrixPosCardBitsData (ω : TotalDegreeRegularCondition) (S : ℝ) (n : ℕ) (q : σ → ℕ) : Prop :=
  ∀ α, Real.log (q α) ≤ S ∧ ∀ P ∈ ω.S, 4 * (P : ℝ) ^ n * S ^ 20 ≤ q α

namespace PairMemDomUpperData
variable (w : PairMemDomUpperData)

def lNeCard (P : Nat.Primes) (n : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) :
    (w.A.res P).M.F :=
  boxSum Finset.univ fun α => w.coneImpl P n (a α) (E α)

def PrimesIsRatCondition (ω : TotalDegreeRegularCondition) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (V : σ → MixedSampleSpace → ℤ) (R B e : ℝ) : Prop :=
  ∃ (y : w.A.M.F) (f : Nat.Primes → ℝ), IsRat w.d y R B ∧ (∀ P, 0 ≤ f P) ∧
    ∑ P ∈ ω.S, ω.w P * f P ≤ e ∧
      ∀ P ∈ ω.S, ∀ E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n), SubmoduleCondition_2 (rankLeMinpoly S) E V →
        dist (w.A.reduceFiltration P y) (w.lNeCard P n (a P) E) ≤ f P

def FamilyCondition (ω : TotalDegreeRegularCondition) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (V : σ → MixedSampleSpace → ℤ) (B e : ℝ) : Prop :=
  w.PrimesIsRatCondition ω S n a V (S ^ 3) B e

def SrcCompatAevalIffTgtData (ω : TotalDegreeRegularCondition) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (q : σ → ℕ) [∀ α, NeZero (q α)] (B e : ℝ) :
    Prop :=
  ∀ X : (α : σ) → MixedSampleSpace → ZMod (q α), IsUniformLocal (fun o α => X α o) → w.FamilyCondition ω S n a (fun α => lieLeNorm (X α)) B e

end PairMemDomUpperData
end Family

end ZeroFreeHalfPlane
