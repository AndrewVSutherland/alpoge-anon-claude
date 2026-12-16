module

public import P.ResidueBoxFamilies.GaloisShiftParameters.AntitoneIco
public import P.GaloisReductionEstimates.EquivariantFamilies.SubmoduleExpIdentityCondition
public import P.GaloisPrimeEstimates.ProfileRealization.SrcCompatAevalIffTgtData
public import P.GaloisReductionEstimates.UniformModularVariables.ToExtLeMatrix
public import P.ResidueConePoints.PrimewiseSpans.OnePointEqSpan

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

section PairMemDomUpperData

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L)

def eqvInProof_8 {σ : Type} {q : σ → ℕ} (X : ∀ α, MixedSampleSpace → expIdentity w.D (q α)) :
    σ × (L ≃ₐ[ℚ] L) → MixedSampleSpace → 𝓞 L :=
  fun i o => i.2 • w.submoduleInProof_5 1 (X i.1) o

open Classical in
def SubmoduleExpIdentityCondition (ω : TotalDegreeRegularCondition) (S : ℝ) (n : ℕ) {σ : Type} [Fintype σ]
    (a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (q : σ → ℕ) [∀ α, NeZero (q α)] (B e : ℝ) : Prop :=
  ∀ X : ∀ α, MixedSampleSpace → expIdentity w.D (q α), IsUniformLocal (fun o α => X α o) → w.FamilyCondition ω S n a (eqvInProof_8 w X) B e

def PrimeAlgebraicNumbersPadicAlgClMul (ω : TotalDegreeRegularCondition) (y : w.W.M.F) (x : ∀ P : Nat.Primes, (w.A.res P).M.F) (e δ : ℝ) : Prop :=
  ∃ g : Nat.Primes → ℝ, (∀ P, 0 ≤ g P) ∧ ∑ P ∈ ω.S, ω.w P * g P ≤ e ∧
    ω.EvalGtNcardCondition δ fun P => dist (w.polynomialIdentity P y) (x P) ≤ g P + δ

end PairMemDomUpperData

section Data

variable {N n M : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ)

def matrixOfApply (β : Fin N × Fin n × Fin M) : ℕ → ℝ → ℝ≥0 :=
  MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 fun k => f β.1 k - β.2.1) h η

def matrixOfApply_2 (t : Fin N) : ℕ → ℝ → ℝ≥0 :=
  ∑ k' : Fin n, MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 fun k => f t k - k') h η

def artinLSeries (r : ℕ) (β : Fin N × Fin n × Fin M) : ProjectiveLineCones.FinSignTypeAttributeData r :=
  artinLSeries_2 r (matrixOfApply f h η β) (matrixOfApply_2 (n := n) f h η β.1)

def artinLSeries_7 (r : ℕ) (ℏ : ℝ) (β : Fin N × Fin n × Fin M) : ProjectiveLineCones.FinSignTypeAttributeData r :=
  matrixZModToNNReal r ℏ (matrixOfApply f h η β) (matrixOfApply_2 (n := n) f h η β.1)

end Data

end ArtinLSeries.GaloisConjugateShifts
