module

public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.DisjointUnion
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.DistLeSum
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.ToExtSuffixConsTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.LocalResolutionData

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem distBound_270 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (boxSum s u) (boxSum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold boxSum
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (distBound _ _ _ _).trans (add_le_add le_rfl ih)

theorem finrankBoundBound : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m r : ℕ) (a : ν → MeasurableBddAboveCarrier L) (q q' : ν → ℕ)
      [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i))
      (X' : ∀ i, MixedSampleSpace → expIdentity E.w.D (q' i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ →
      (∀ i, E.MatrixPosCardBitsData m (a i) (q i)) → (∀ i, E.MatrixPosCardBitsData m (a i) (q' i)) → (∀ i, E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ (a i)) →
      (∀ i, E.NumberFieldCloseLogHeightSetupData m r (q i)) → (∀ i, E.NumberFieldCloseLogHeightSetupData m r (q' i)) → E.LocalResolutionDataCondition X → E.LocalResolutionDataCondition X' →
      (∀ i, eventProbability (fun o => E.finrankBound r (X i) o ≠ E.finrankBound r (X' i) o) ≤ E.sc.τ / 8) →
      dist (E.S.polynomialIdentity (E.spanUniv a q X)) (E.S.polynomialIdentity (E.spanUniv a q' X')) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₀, hc₀⟩ := distLePow_13 (L := L) κ (k + 2)
  refine ⟨κ + k + 2, c₀, ?_⟩
  intro E hE ν _ _ m r a q q' _ _ X X' hν elimSym_2 hScEqHn flagInProof hCardBound_12 hByIdentity_75 hJImpl hJ' hpr
  have hAlgebraMapEqBy_3 : 0 < E.Z := lt_of_lt_of_le (by norm_num) E.hZBound
  have h1 := hc₀ E hE m a q X hν elimSym_2 hJImpl
  have h2 := hc₀ E hE m a q' X' hν hScEqHn hJ'
  have hU : ∀ i, IsUniformLocal (X i) := ((ArithmeticProofFramework.ResidueGeometry.iffCardSubmoduleIndep (E := X)).mp hJImpl).1
  have hU' : ∀ i, IsUniformLocal (X' i) := ((ArithmeticProofFramework.ResidueGeometry.iffCardSubmoduleIndep (E := X')).mp hJ').1
  have hmid : dist (boxSum Finset.univ fun i => E.rangeInclusion (a i) (q i) (X i))
      (boxSum Finset.univ fun i => E.rangeInclusion (a i) (q' i) (X' i)) ≤
        (Fintype.card ν : ℝ) * (E.Z ^ (κ + k + 2))⁻¹ := by
    refine (distBound_270 _ _ _).trans ?_
    calc ∑ i, dist (E.rangeInclusion (a i) (q i) (X i)) (E.rangeInclusion (a i) (q' i) (X' i))
        ≤ ∑ _i : ν, (E.Z ^ (κ + k + 2))⁻¹ :=
          Finset.sum_le_sum fun i _ =>
            flagInProof i (q i) (q' i) (X i) (X' i) (hCardBound_12 i) (hByIdentity_75 i) (hU i) (hU' i) (hpr i)
      _ = (Fintype.card ν : ℝ) * (E.Z ^ (κ + k + 2))⁻¹ := by simp
  set t : ℝ := (E.Z ^ k)⁻¹ with ht
  have ht0Impl : 0 ≤ t := by positivity
  have hk2Impl : (E.Z ^ (k + 2))⁻¹ = t * (E.Z ^ 2)⁻¹ := by rw [ht, pow_add, mul_inv]
  have hkkImpl : (E.Z ^ (κ + k + 2))⁻¹ = (E.Z ^ κ)⁻¹ * (E.Z ^ (k + 2))⁻¹ := by
    rw [show κ + k + 2 = κ + (k + 2) by ring, pow_add, mul_inv]
  have hcard : (Fintype.card ν : ℝ) * (E.Z ^ κ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]
    exact (div_le_one (pow_pos hAlgebraMapEqBy_3 κ)).mpr hν
  have hDistGt : (Fintype.card ν : ℝ) * (E.Z ^ (κ + k + 2))⁻¹ ≤ (E.Z ^ (k + 2))⁻¹ := by
    rw [hkkImpl, ← mul_assoc]
    calc (Fintype.card ν : ℝ) * (E.Z ^ κ)⁻¹ * (E.Z ^ (k + 2))⁻¹ ≤ 1 * (E.Z ^ (k + 2))⁻¹ :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (E.Z ^ (k + 2))⁻¹ := one_mul _
  have hZ2 : 3 * (E.Z ^ 2)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    nlinarith [E.hZBound]
  have key : 3 * (E.Z ^ (k + 2))⁻¹ ≤ t := by
    rw [hk2Impl]
    calc 3 * (t * (E.Z ^ 2)⁻¹) = t * (3 * (E.Z ^ 2)⁻¹) := by ring
      _ ≤ t * 1 := mul_le_mul_of_nonneg_left hZ2 ht0Impl
      _ = t := mul_one t
  rw [dist_comm] at h2
  calc dist (E.S.polynomialIdentity (E.spanUniv a q X)) (E.S.polynomialIdentity (E.spanUniv a q' X'))
      ≤ dist (E.S.polynomialIdentity (E.spanUniv a q X)) (boxSum Finset.univ fun i => E.rangeInclusion (a i) (q i) (X i)) +
          dist (boxSum Finset.univ fun i => E.rangeInclusion (a i) (q i) (X i))
            (boxSum Finset.univ fun i => E.rangeInclusion (a i) (q' i) (X' i)) +
          dist (boxSum Finset.univ fun i => E.rangeInclusion (a i) (q' i) (X' i)) (E.S.polynomialIdentity (E.spanUniv a q' X')) :=
        dist_triangle4 _ _ _ _
    _ ≤ (E.Z ^ (k + 2))⁻¹ + (E.Z ^ (k + 2))⁻¹ + (E.Z ^ (k + 2))⁻¹ := by
        gcongr
        exact hmid.trans hDistGt
    _ = 3 * (E.Z ^ (k + 2))⁻¹ := by ring
    _ ≤ t := key

end ArtinLSeries.ToExtSuffixConsTheory

end
