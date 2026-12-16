module
public import P.GaloisPrimeEstimates.ScaleParameters.ValCastOfLtReal
public import P.GaloisPrimeEstimates.ScaleParameters.NameSpanChartKindDataMono
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.NormLeBoundedContinuousFunction
public import P.ResidueConePoints.ProfileSpans.SpanRangeIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction

variable (w : PairMemDomUpperData)

theorem PairMemDomUpperData.distLeMul_7 (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a)
    (ha1Impl : ∀ m μ, a m μ ≤ 1) {E E' : MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal E) (hEImpl : IsUniformLocal E') {τ₀ T : ℝ}
    (hτ : eventProbability (fun ω => E ω ≠ E' ω) ≤ τ₀) (isSymmInProof_32 : τ₀ ≤ 1 / 2) (hT : n * Real.log P ≤ T) :
    dist (w.coneImpl P n a E) (w.coneImpl P n a E') ≤ 4 * binEntropyBound τ₀ T := by
  unfold PairMemDomUpperData.coneImpl
  split_ifs with h7
  · rw [(w.core P).isometryInProof.dist_eq]
    have hm := Cone.distLeMul_5 (w.sys P h7) ha (ϱ := 1) (fun μ _ => ha1Impl 0 μ) hE hEImpl
    have hLoc : Loc fun ω => E ω - E' ω := by
      obtain ⟨I, hI⟩ := hE.1
      obtain ⟨I', hI'⟩ := hEImpl.1
      refine ⟨I ∪ I', fun x y hxy => ?_⟩
      have h1 := hI fun i hi => hxy i (by simp [hi])
      have h2 := hI' fun i hi => hxy i (by simp [hi])
      show E x - E' x = E y - E' y
      rw [h1, h2]
    have hpr : (eventProbability fun ω => E ω - E' ω ≠ 0) = eventProbability fun ω => E ω ≠ E' ω := by
      congr 1
      funext ω
      exact propext sub_ne_zero
    have hF := binEntropyBound_2 hLoc (0 : ZMod ((P : ℕ) ^ n))
    rw [hpr, ZMod.card, Nat.cast_pow, Real.log_pow] at hF
    have hValueNeZero : 0 ≤ eventProbability fun ω => E ω ≠ E' ω := measureReal_nonneg
    have hb : Real.binEntropy (eventProbability fun ω => E ω ≠ E' ω) ≤ Real.binEntropy τ₀ :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨hValueNeZero, by linarith⟩ ⟨hValueNeZero.trans hτ, by linarith⟩ hτ
    have differentiableOnEqExp : 0 ≤ (n : ℝ) * Real.log P :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
    have hmul : (eventProbability fun ω => E ω ≠ E' ω) * (n * Real.log P) ≤ τ₀ * T :=
      mul_le_mul hτ hT differentiableOnEqExp (hValueNeZero.trans hτ)
    calc dist (spanRange (w.sys P h7) n a E) (spanRange (w.sys P h7) n a E')
        ≤ 4 * ((1 : ℝ≥0) : ℝ) * √(H fun ω => E ω - E' ω) := hm
      _ ≤ 4 * binEntropyBound τ₀ T := by
        rw [NNReal.coe_one, mul_one, binEntropyBound]
        gcongr
        linarith
  · rw [dist_self]
    exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)

theorem PairMemDomUpperData.NameSpanChartKindData.negLeNegTransLt {ω : TotalDegreeRegularCondition} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (ha1Impl : ∀ m μ, a m μ ≤ 1)
    {q : ℕ} [NeZero q] {X : MixedSampleSpace → ZMod q} {x : w.A.M.F} {e τ τ' ε T : ℝ} (h : w.NameSpanChartKindData ω n a X x e τ ε)
    (hex : ∀ P ∈ ω.S, ∃ E : MixedSampleSpace → ZMod ((P : ℕ) ^ n), ZModCondition_2 τ E (lieLeNorm X))
    (hT : ∀ P ∈ ω.S, n * Real.log P ≤ T) (hτ : τ + τ' ≤ 1 / 2) :
    w.NameSpanChartKindData ω n a X x (e + 4 * binEntropyBound (τ + τ') T) τ' ε := by
  unfold PairMemDomUpperData.NameSpanChartKindData at h ⊢
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω h le_rfl fun P hP hQ E' hEImpl => ?_
  obtain ⟨E, hE⟩ := hex P hP
  have hd := w.distLeMul_7 P ha ha1Impl hE.valuationIdentity_2 hEImpl.valuationIdentity_2 (hE.integralBoundEqZero hEImpl) hτ (hT P hP)
  calc dist (w.A.reduceFiltration P x) (w.coneImpl P n a E')
      ≤ dist (w.A.reduceFiltration P x) (w.coneImpl P n a E) + dist (w.coneImpl P n a E) (w.coneImpl P n a E') := dist_triangle _ _ _
    _ ≤ e + 4 * binEntropyBound (τ + τ') T := add_le_add (hQ E hE) hd

end ZeroFreeHalfPlane
