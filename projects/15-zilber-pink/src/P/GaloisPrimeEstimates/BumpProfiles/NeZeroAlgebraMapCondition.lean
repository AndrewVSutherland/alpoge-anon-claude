module
public import P.GaloisReductionEstimates.PrimeDigitCones.DigitsCore
public import P.ResidueConePoints.PrimewiseSpans.SrcCompatAevalIffTgtData

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

namespace PairMemDomUpperData
variable (w : PairMemDomUpperData)

def resInProof_8 (P : Nat.Primes) (γ : ℝ → ℝ≥0) (e : MixedSampleSpace → ZMod (P : ℕ)) : (w.A.res P).M.F :=
  (w.core P).evalEqZero_2 ((w.digits P).weightedFiltration γ e)

def SubmoduleZModCondition_32 (ω : TotalDegreeRegularCondition) (f : ℝ → ℝ≥0) {q : ℕ} (X : MixedSampleSpace → ZMod q) (y : w.A.M.F) (δ τ ε : ℝ) : Prop :=
  ω.EvalGtNcardCondition ε fun P => ∀ e : MixedSampleSpace → ZMod (P : ℕ), ZModCondition_2 τ e (lieLeNorm X) → dist (w.A.reduceFiltration P y) (w.resInProof_8 P f e) ≤ δ

def HasFDerivAtFderivCondition (ω : TotalDegreeRegularCondition) (f : ℝ → ℝ≥0) (q : ℕ) [NeZero q] (R B δ τ ε : ℝ) : Prop :=
  ∀ X : MixedSampleSpace → ZMod q, IsUniformLocal X → ∃ y, IsRat w.d y R B ∧ w.SubmoduleZModCondition_32 ω f X y δ τ ε

end PairMemDomUpperData

def DigitsCondition_2 (k : ℕ) (f : ℝ → ℝ≥0) : Prop := ∀ μ : ℝ, f μ = 0 ∨ (2 * μ / k ≤ (f μ : ℝ) ∧ (f μ : ℝ) ≤ μ)

def mvPowerSeries_5 (k : ℕ) (f : ℝ → ℝ≥0) : ℝ → ℝ≥0 := fun μ => if f μ = 0 then 0 else Real.toNNReal μ / k


def measurableNNReal (k : ℕ) (f : ℝ → ℝ≥0) : ℝ → ℝ≥0 := fun μ => max (f μ - Real.toNNReal μ / k) (f μ / 2)

def NeZeroAlgebraMapCondition : Prop :=
  ∃ c : ℕ, ∀ (w : PairMemDomUpperData) (ω : TotalDegreeRegularCondition) (S G L l : ℝ) (Y q : ℕ) [NeZero q],
    UltrafilterFilterAtTopUniformOnData ω S G → 2 ≤ L → Real.log S ≤ L → Real.log G ≤ L → ω.LowStepFtopData (l ^ c) (Real.exp L) →
    ω.ValFrameCondition Y (S ^ c)⁻¹ → 100 * L ≤ Real.sqrt S → S ^ c ≤ l → l ^ 2 ≤ G → l ^ 3 ≤ G → l ^ 4 ≤ G → l ^ c ≤ Y →
    MatrixPosCardBitsData ω S 1 (fun _ : Unit => q) → Real.log q ≤ L →
    ∃ U : ℝ → ℝ≥0, Measurable U ∧ (∀ μ, U μ ≤ 1) ∧ (∀ μ ∈ Set.Icc (l / 2) (2 * l), U μ = 1) ∧
      w.SrcCompatAevalIffTgtData ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => digitsInProof U) (fun _ => q) (l * L ^ c) (200 / S)

end ZeroFreeHalfPlane
