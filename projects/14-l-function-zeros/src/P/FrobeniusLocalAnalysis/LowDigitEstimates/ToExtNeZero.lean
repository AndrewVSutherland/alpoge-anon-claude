module

public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.DisjointUnion
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.ExistsLocalResolutionDataNeZero
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.ValuationPrimesBound
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.DistLeSum
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.ToExtLeMatrix
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.FinrankBoundBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem existsLocalResolutionDataNeZero : ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ (m q : ℕ) [NeZero q] (a : MeasurableBddAboveCarrier L) (X : MixedSampleSpace → expIdentity E.w.D q), E.MatrixPosCardBitsData m a q → IsUniformLocal X →
      subringPadicAlgCl E.w.toExt (Real.sqrt E.sc.T) (E.sc.T ^ 3)⁻¹ (E.ℛ.fractionRingAlgebraMap a q X) :=
  ArtinLSeries.ToExtSuffixConsTheory.existsLocalResolutionDataNeZero

theorem valuationPrimesBound : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ν μ : Type} [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ] (m : ℕ) (a : ν → MeasurableBddAboveCarrier L)
      (q : ν → ℕ) [∀ i, NeZero (q i)] (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)) (Γ : μ → Type) [∀ j, Fintype (Γ j)]
      (Y : ∀ j, MixedSampleSpace → Γ j) (s : ν → ℝ≥0) (t : μ → ℝ≥0), (Fintype.card ν : ℝ) ≤ E.Z ^ κ →
      (Fintype.card μ : ℝ) ≤ E.Z ^ κ → (∀ i, E.MatrixPosCardBitsData m (a i) (q i)) → (∀ i, IsUniformLocal (X i)) → (∀ j, IsUniformLocal (Y j)) →
      (∀ j, Real.log (Fintype.card (Γ j)) ≤ E.Z ^ κ) → (∀ i, s i ≤ 1) → (∀ j, t j ≤ 1) →
      E.valuationPrimes ((boxSum Finset.univ fun i => s i • E.ℛ.fractionRingAlgebraMap (a i) (q i) (X i)) ⊞₂
        boxSum Finset.univ fun j => t j • entropyFiltration E.w.W (Y j)) :=
  ArtinLSeries.ToExtSuffixConsTheory.valuationPrimesBound

theorem distLePow_13 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → MeasurableBddAboveCarrier L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.MatrixPosCardBitsData m (a i) (q i)) →
      E.LocalResolutionDataCondition X →
      dist (E.S.polynomialIdentity (E.spanUniv a q X)) (boxSum Finset.univ fun i => E.rangeInclusion (a i) (q i) (X i)) ≤ (E.Z ^ k)⁻¹ :=
  ArtinLSeries.ToExtSuffixConsTheory.distLePow_13

theorem distLeSum_3 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → MeasurableBddAboveCarrier L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.MatrixPosCardBitsData m (a i) (q i)) →
      E.LocalResolutionDataCondition X → ∀ n : E.S.X, E.S.integralIdentity n = 0 → dist n L2Point.o ≤ E.A * E.sc.T →
        ∑ i, E.S.b (E.ℛ.fractionRingAlgebraMap (a i) (q i) (X i)) n - E.A * (E.Z ^ k)⁻¹ ≤ E.S.b (E.spanUniv a q X) n :=
  ArtinLSeries.ToExtSuffixConsTheory.distLeSum_3

theorem toExtLeMatrix : ∀ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ (m q : ℕ) [NeZero q] (a : MeasurableBddAboveCarrier L) (X : MixedSampleSpace → expIdentity E.w.D q) {Γ : Type} [Fintype Γ] (T' : MixedSampleSpace → Γ)
      (z v : E.w.W.M.F), E.MatrixPosCardBitsData m a q → IsUniformLocal (fun ω => (X ω, T' ω)) → IsFixedByStabilizer T' z → IsFixedByStabilizer T' v → E.valuationPrimes z →
      E.valuationPrimes v → conePairing (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap a q X ⊞₂ z)) (E.S.polynomialIdentity v) ≤ conePairing (E.S.polynomialIdentity z) (E.S.polynomialIdentity v) + (E.Z ^ k)⁻¹ :=
  ArtinLSeries.ToExtSuffixConsTheory.toExtLeMatrix

theorem toExtLeMatrix_2 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ (m q : ℕ) [NeZero q] (a : MeasurableBddAboveCarrier L) (X : MixedSampleSpace → expIdentity E.w.D q) {Γ : Type} [Fintype Γ] (T' : MixedSampleSpace → Γ)
      (z : E.w.W.M.F) (v : E.S.R.F), E.MatrixPosCardBitsData m a q → IsUniformLocal (fun ω => (X ω, T' ω)) → IsFixedByStabilizer T' z → IsFixedByStabilizer T' v →
      z.firstMoment = 0 → radius z ≤ E.Z ^ κ → subringPadicAlgCl E.w.toExt (E.Z ^ κ * Real.sqrt E.sc.T) (E.sc.T ^ 2)⁻¹ z →
      conePairing (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap a q X ⊞₂ z)) v ≤ conePairing (E.S.polynomialIdentity z) v + radius v * (E.Z ^ k)⁻¹ :=
  ArtinLSeries.ToExtSuffixConsTheory.toExtLeMatrix_2

theorem finrankBoundBound : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m r : ℕ) (a : ν → MeasurableBddAboveCarrier L) (q q' : ν → ℕ)
      [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i))
      (X' : ∀ i, MixedSampleSpace → expIdentity E.w.D (q' i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ →
      (∀ i, E.MatrixPosCardBitsData m (a i) (q i)) → (∀ i, E.MatrixPosCardBitsData m (a i) (q' i)) → (∀ i, E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ (a i)) →
      (∀ i, E.NumberFieldCloseLogHeightSetupData m r (q i)) → (∀ i, E.NumberFieldCloseLogHeightSetupData m r (q' i)) → E.LocalResolutionDataCondition X → E.LocalResolutionDataCondition X' →
      (∀ i, eventProbability (fun o => E.finrankBound r (X i) o ≠ E.finrankBound r (X' i) o) ≤ E.sc.τ / 8) →
      dist (E.S.polynomialIdentity (E.spanUniv a q X)) (E.S.polynomialIdentity (E.spanUniv a q' X')) ≤ (E.Z ^ k)⁻¹ :=
  ArtinLSeries.ToExtSuffixConsTheory.finrankBoundBound

theorem NeZeroSubmoduleCondition.mono {E : LocalResolutionData L} {m m' r r' : ℕ} {δ δ' : ℝ} {a : MeasurableBddAboveCarrier L} (hm : m ≤ m') (hr : r ≤ r')
    (hδ : δ ≤ δ') (h : E.NeZeroSubmoduleCondition m r δ a) : E.NeZeroSubmoduleCondition m' r' δ' a := by
  have hY : (1 : ℝ) ≤ E.sc.Y := by
    have hNeInProof : E.sc.ω.S.Nonempty := by
      by_contra hS
      rw [Finset.not_nonempty_iff_eq_empty] at hS
      have h1 := E.sc.ω.expLeAdd
      rw [hS, Finset.sum_empty] at h1
      exact zero_ne_one h1
    obtain ⟨P, hP⟩ := hNeInProof
    have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast E.sc.ω.naturalInProof P hP
    linarith [(E.sc.existsComputableEffectiveCase P hP).2]
  have hP1 : 1 ≤ E.P := E.p.1.P.prop.one_lt.le
  have hCardBound_12 : ∀ q, E.NumberFieldCloseLogHeightSetupData m' r' q → E.NumberFieldCloseLogHeightSetupData m r q := by
    rintro q ⟨h1, h2, h3⟩
    refine ⟨le_trans ?_ h1, le_trans ?_ h2, h3⟩
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hY hm) (by positivity)
    · exact Nat.mul_le_mul (Nat.pow_le_pow_right hP1 hr) le_rfl
  have hres : ∀ {q : ℕ} (X : MixedSampleSpace → expIdentity E.w.D q) (o : MixedSampleSpace),
      E.finrankBound r X o = fun j => ZMod.castHom (pow_dvd_pow E.P hr) (ZMod (E.P ^ r)) (E.finrankBound r' X o j) := by
    intro q X o
    funext j
    simp [LocalResolutionData.finrankBound, expIdentity_2]
  intro q q' _ _ X X' hq hq' hX hX' hpr
  refine le_trans ?_ hδ
  refine h q q' X X' (hCardBound_12 q hq) (hCardBound_12 q' hq') hX hX' (le_trans ?_ hpr)
  unfold eventProbability
  refine measureReal_mono (fun o ho => ?_) (measure_ne_top _ _)
  simp only [Set.mem_setOf_eq] at ho ⊢
  intro heq
  apply ho
  rw [hres X o, hres X' o, heq]

end ArtinLSeries.LocalResolutionData

end
