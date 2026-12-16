module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SubmoduleZModCondition
public import P.ResidueConePoints.PrimewiseSpans.SrcCompatAevalIffTgtData

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

namespace PairMemDomUpperData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

def UltrafilterFilterAtTopUniformOnData (ω : TotalDegreeRegularCondition) (S G : ℝ) : Prop := ZeroFreeHalfPlane.UltrafilterFilterAtTopUniformOnData ω S G ∧ w.subalgebraInProof ω ∧ w.algebraMapInProof ^ 10 ≤ S

section Family
variable {σ : Type} [Fintype σ] [DecidableEq σ]

def MatrixPosCardBitsData (ω : TotalDegreeRegularCondition) (S : ℝ) (n : ℕ) (q : σ → ℕ) : Prop :=
  ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ S ∧ ∀ P ∈ ω.S, 4 * (P : ℝ) ^ n * S ^ 20 ≤ q α

def SubmoduleCondition_2 (P : Nat.Primes) (n : ℕ) (τ : ℝ) (E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) (V : σ → MixedSampleSpace → 𝓞 L) : Prop :=
  IsUniformLocal (fun o α => E α o) ∧ ∀ α, eventProbability (fun o => E α o ≠ w.fractionRingAlgebraMap P n (V α o)) ≤ τ

def lamInProof (ω : TotalDegreeRegularCondition) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (V : σ → MixedSampleSpace → 𝓞 L) : Prop :=
  (∀ α, Loc (V α)) ∧ (Fintype.card σ : ℝ) ≤ S ∧
    ∀ P ∈ ω.S, (∀ α, MeasurableCondition n (a P α)) ∧ (∀ α m μ, (a P α m μ : ℝ) ≤ S) ∧ (n : ℝ) * Real.log P ≤ S ∧
      ∃ E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n), w.SubmoduleCondition_2 P n (rankLeMinpoly S) E V

def PrimesIsRatCondition (ω : TotalDegreeRegularCondition) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (V : σ → MixedSampleSpace → 𝓞 L)
    (R B e : ℝ) : Prop :=
  ∃ (y : w.W.M.F) (f : Nat.Primes → ℝ), w.IsRat y R B ∧ (∀ P, 0 ≤ f P) ∧
    ∑ P ∈ ω.S, ω.w P * f P ≤ e ∧
      ∀ P ∈ ω.S, ∀ E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n), w.SubmoduleCondition_2 P n (rankLeMinpoly S) E V →
        dist (w.polynomialIdentity P y) (w.derivationInProof.lNeCard P n (a P) E) ≤ f P

def FamilyCondition (ω : TotalDegreeRegularCondition) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (V : σ → MixedSampleSpace → 𝓞 L) (B e : ℝ) :
    Prop :=
  w.PrimesIsRatCondition ω S n a V (S ^ 3) B e

def SrcCompatAevalIffTgtData (ω : TotalDegreeRegularCondition) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (β : L ≃ₐ[ℚ] L) (q : σ → ℕ)
    [∀ α, NeZero (q α)] (B e : ℝ) : Prop :=
  ∀ X : (α : σ) → MixedSampleSpace → expIdentity w.D (q α), IsUniformLocal (fun o α => X α o) →
    w.FamilyCondition ω S n a (fun α o => lieLeNorm (w.linearIndependentMemSubmodule β) (X α o)) B e

end Family

end PairMemDomUpperData

end ZeroFreeHalfPlane.Field.QuantitativeImpl
