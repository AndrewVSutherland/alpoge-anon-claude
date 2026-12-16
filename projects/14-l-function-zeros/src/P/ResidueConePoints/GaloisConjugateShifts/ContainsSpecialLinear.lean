module

public import P.GaloisPrimeEstimates.GaloisConjugateShifts.ArtinLSeries
public import P.WittLinearExtension.TeichmullerWords.EvalEqZero
public import P.ResidueBoxFamilies.GaloisShiftParameters.QuantitativeLogCondition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def resInProof_7 (w : PairMemDomUpperData L) (P : Nat.Primes) (n : ℕ) {κ : Type} [Fintype κ] {r : ℕ}
    (A : κ → Fin (r + 1) → ℕ → ℝ → ℝ≥0) (s : (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n))
    (E : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) : (w.A.res P).M.F :=
  w.derivationInProof.lNeCard P n (fun (ν : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) => A ν.1.1 ν.1.2)
    fun (ν : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) o => ProjectiveLineCones.aevalIdentity_6 (s ν.2) (fun i => E ((ν.1.1, i), ν.2) o) ν.1.2

open Classical in
def CondSuccCondition (w : PairMemDomUpperData L) (ω : TotalDegreeRegularCondition) (S : ℝ) (n : ℕ) {κ : Type} [Fintype κ] {r : ℕ} (q : ℕ) [NeZero q]
    (A : κ → Fin (r + 1) → ℕ → ℝ → ℝ≥0) (s : ∀ P : Nat.Primes, (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n))
    (R B e δ : ℝ) : Prop :=
  ∀ Z : κ × Fin (r + 1) → MixedSampleSpace → expIdentity w.D q, IsUniformLocal (fun o (ν : κ × Fin (r + 1)) => Z ν o) →
    ∃ y : w.W.M.F, w.IsRat y R B ∧
      ∀ E : (P : Nat.Primes) → (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n),
        (∀ P ∈ ω.S, w.ScCondition P n (rankLeMinpoly S) (E P) fun ν => w.submoduleInProof_5 1 (Z ν)) →
          PrimeAlgebraicNumbersPadicAlgClMul w ω y (fun P => resInProof_7 w P n A (s P) (E P)) e δ

def ContainsSpecialLinearImpl (ω : TotalDegreeRegularCondition) (S : ℝ) (n q : ℕ) : Prop := ∀ P ∈ ω.S, ((P : ℕ) : ℝ) ^ n * S ^ 80 ≤ q

def AddMonoidAlgebraCondition (ω : TotalDegreeRegularCondition) (n k : ℕ) {N : ℕ} (f : Fin N → ℤ → ℕ) (β₀ h η : ℝ) : Prop :=
  0 < h ∧ 0 < η ∧ 1 ≤ n ∧ k ≤ n ∧ (∀ t, ArtinLSeriesCondition_3 β₀ η k (f t)) ∧ β₀ ≤ 1 / 100 ∧ 1 ≤ h ∧
    ∀ P ∈ ω.S, 2 * h ≤ ((P : ℕ) : ℝ)

end ArtinLSeries.GaloisConjugateShifts
