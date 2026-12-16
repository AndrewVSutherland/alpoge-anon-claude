module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.LogCondition
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.LogPowPowPos
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.PowBound2
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.LocalResolutionDataMatrix2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem supportIdentity (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (f f' : MvPolynomialSubringCondition L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      (∀ τ j, f τ j ≤ m) → (∀ τ j, f' τ j ≤ m) → E.LogCondition_4 f f' →
      ((E.disjointUnionImpl f + E.disjointUnionImpl f' : ℕ) : ℝ) ≤ E.Z ^ 3 → (∀ i, IntegralIdentityLogCondition E.w E.sc m (q i)) →
      (∀ i, E.NumberFieldCloseLogHeightSetupData m (E.disjointUnionImpl f + E.disjointUnionImpl f') (q i)) → E.LocalResolutionDataCondition X →
      conePairing (E.S.polynomialIdentity (E.spanUniv (fun _ => E.idealInclusion f) q X)) (E.S.polynomialIdentity (E.spanUniv (fun _ => E.idealInclusion f') q X)) ≤
        (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨countablePolynomial, hP⟩ := IsGaloisNeZeroTheory_5.powBoundInProof_763 hH (κ + 4) (k + κ + 11)
  obtain ⟨continuousGtFderiv, hD⟩ := IsGaloisNeZeroTheory_5.zModIdentity_15 hH κ (k + κ + 11)
  obtain ⟨countableAlgebraicNumbers, hQ⟩ := IsGaloisNeZeroTheory_5.existsLocalResolutionData_2 (L := L)
  obtain ⟨isAdicCompleteIdeal_2, gam_3⟩ := IsGaloisNeZeroTheory_5.tEq_2 (L := L)
  refine ⟨max (max countablePolynomial continuousGtFderiv) (max countableAlgebraicNumbers isAdicCompleteIdeal_2), fun E hE => ?_⟩
  have numInProof_6 : E.SubringLamCondition countablePolynomial := SubringLamCondition.mono (le_trans (le_max_left countablePolynomial continuousGtFderiv) (le_max_left _ _)) hE
  have hWittVectorGt : E.SubringLamCondition continuousGtFderiv := SubringLamCondition.mono (le_trans (le_max_right countablePolynomial continuousGtFderiv) (le_max_left _ _)) hE
  have hGt_9 : E.SubringLamCondition countableAlgebraicNumbers := SubringLamCondition.mono (le_trans (le_max_left countableAlgebraicNumbers isAdicCompleteIdeal_2) (le_max_right _ _)) hE
  have hEAImpl : E.SubringLamCondition isAdicCompleteIdeal_2 := SubringLamCondition.mono (le_trans (le_max_right countableAlgebraicNumbers isAdicCompleteIdeal_2) (le_max_right _ _)) hE
  intro ι _ _ m f f' q _ X hcard hm1 realInProof_34 hmn hf hf' sumCondition_5 hr3Impl hAdm hPosIdentity hX
  obtain ⟨F, hF, hSubIdentity_3⟩ := IsGaloisNeZeroTheory_5.evalEqTotalDegree E m f hf
  obtain ⟨F', hF', hHFHf⟩ := IsGaloisNeZeroTheory_5.evalEqTotalDegree E m f' hf'
  have hSet : IsGaloisNeZeroTheory_5.UltrafilterTendstoTendstoCharZero E m (E.disjointUnionImpl f) (E.disjointUnionImpl f') F F' :=
    ⟨hm1, realInProof_34, hmn, hr3Impl, hF, hF', IsGaloisNeZeroTheory_5.logCondition_17 E (fun τ j hj => (hSubIdentity_3 τ j hj).symm)
      (fun τ j hj => (hHFHf τ j hj).symm) sumCondition_5⟩
  obtain ⟨e, hs1, hs2Impl, hSBound_4⟩ := hQ E hGt_9 m (E.disjointUnionImpl f + E.disjointUnionImpl f') hm1 realInProof_34 hmn (by exact_mod_cast hr3Impl)
  haveI : NeZero (E.P ^ e) := ⟨pow_ne_zero _ (Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le (by norm_num) E.mBound))⟩
  have hA1 := gam_3 E hEAImpl m _ _ hm1 realInProof_34 hmn (by exact_mod_cast hr3Impl) hs1
  have hA2 := gam_3 E hEAImpl m _ _ hm1 realInProof_34 hmn (by exact_mod_cast hr3Impl) hs2Impl
  have hp : E.matrixPolynomialIdentity F F' (fun _ => (E.disjointUnionImpl f, E.disjointUnionImpl f')) q X =
      conePairing (E.S.polynomialIdentity (E.spanUniv (fun _ => E.idealInclusion f) q X)) (E.S.polynomialIdentity (E.spanUniv (fun _ => E.idealInclusion f') q X)) := by
    show conePairing (E.S.polynomialIdentity (E.spanUniv (fun _ => E.idealInclusion (F (E.disjointUnionImpl f))) q X))
      (E.S.polynomialIdentity (E.spanUniv (fun _ => E.idealInclusion (F' (E.disjointUnionImpl f'))) q X)) = _
    rw [IsGaloisNeZeroTheory_5.clsIdentity E hSubIdentity_3, IsGaloisNeZeroTheory_5.clsIdentity E hHFHf]
  rw [← hp]
  have realInProof_31 : IsGaloisNeZeroTheory_5.primeAlgebraicNumbers E m (E.disjointUnionImpl f) (E.disjointUnionImpl f') (fun _ : ι => (E.disjointUnionImpl f, E.disjointUnionImpl f')) q :=
    ⟨fun _ => ⟨le_rfl, le_rfl⟩, hPosIdentity, hAdm⟩
  have hPQ : IsGaloisNeZeroTheory_5.primeAlgebraicNumbers E m (E.disjointUnionImpl f) (E.disjointUnionImpl f') (fun _ : ι => (E.disjointUnionImpl f, E.disjointUnionImpl f'))
      (fun _ => E.P ^ e) := ⟨fun _ => ⟨le_rfl, le_rfl⟩, fun _ => hs1, fun _ => hA1⟩
  obtain ⟨X', hX', h1⟩ := hD E hWittVectorGt m _ _ F F' _ q (fun _ => E.P ^ e) X hcard hSet realInProof_31 hPQ hX
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hu : 1 ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
  have hw : 1 ≤ E.Z ^ 3 := one_le_pow₀ (by linarith)
  have hMulEqBy_36 : (E.disjointUnionImpl f : ℝ) + E.disjointUnionImpl f' ≤ E.Z ^ 3 := by exact_mod_cast hr3Impl
  have hb0Impl : (0 : ℝ) ≤ E.disjointUnionImpl f := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ E.disjointUnionImpl f' := Nat.cast_nonneg _
  have hK : ((Fintype.card ι + E.disjointUnionImpl f' + 1 : ℕ) : ℝ) ≤ E.Z ^ (κ + 4) := by
    have huw : E.Z ^ κ * E.Z ^ 3 * 100 ≤ E.Z ^ (κ + 4) := by
      rw [pow_add, show E.Z ^ 4 = E.Z ^ 3 * E.Z by ring]
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ E.Z ^ κ) (by linarith : (0:ℝ) ≤ E.Z ^ 3))
        (sub_nonneg.mpr hZImpl)]
    have h1Impl : E.Z ^ κ ≤ E.Z ^ κ * E.Z ^ 3 := le_mul_of_one_le_right (by linarith) hw
    have h2' : E.Z ^ 3 ≤ E.Z ^ κ * E.Z ^ 3 := le_mul_of_one_le_left (by linarith) hu
    have h3Impl : 1 ≤ E.Z ^ κ * E.Z ^ 3 := one_le_mul_of_one_le_of_one_le hu hw
    push_cast
    linarith
  have h2 := hP E numInProof_6 m _ _ F F' (Fintype.card ι) (E.P ^ e) hSet ⟨e, rfl⟩ hs1 hs2Impl hSBound_4 hA1 hA2 hK X' rfl hX'
  have hValueNonneg : 0 ≤ (E.Z ^ (k + κ + 11))⁻¹ := inv_nonneg.mpr (pow_nonneg (by linarith) _)
  have t1 : ((E.disjointUnionImpl f : ℝ) + 1) * ((E.disjointUnionImpl f' : ℝ) + 1) ^ 2 ≤ (2 * E.Z ^ 3) * (2 * E.Z ^ 3) ^ 2 := by
    gcongr <;> linarith
  have t2 : (Fintype.card ι : ℝ) * (((E.disjointUnionImpl f : ℝ) + 1) * ((E.disjointUnionImpl f' : ℝ) + 1) ^ 2) ≤
      E.Z ^ κ * ((2 * E.Z ^ 3) * (2 * E.Z ^ 3) ^ 2) := mul_le_mul hcard t1 (by positivity) (by positivity)
  have t3Impl : 12 * ((Fintype.card ι : ℝ) * (((E.disjointUnionImpl f : ℝ) + 1) * ((E.disjointUnionImpl f' : ℝ) + 1) ^ 2)) + 1 ≤
      E.Z ^ (κ + 11) := by
    have intermediateFieldIndepConditionMap : E.Z ^ κ * ((2 * E.Z ^ 3) * (2 * E.Z ^ 3) ^ 2) = 8 * E.Z ^ (κ + 9) := by ring
    have e11 : E.Z ^ (κ + 11) = E.Z ^ (κ + 9) * E.Z ^ 2 := by ring
    have h9Impl : 1 ≤ E.Z ^ (κ + 9) := one_le_pow₀ (by linarith)
    have hZ2 : (10000 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    rw [e11]
    nlinarith
  have hfin : E.Z ^ (κ + 11) * (E.Z ^ (k + κ + 11))⁻¹ = (E.Z ^ k)⁻¹ := by
    have hZ0 : E.Z ≠ 0 := by linarith
    rw [show k + κ + 11 = (κ + 11) + k by ring, pow_add E.Z (κ + 11) k, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hZ0), one_mul]
  calc E.matrixPolynomialIdentity F F' (fun _ => (E.disjointUnionImpl f, E.disjointUnionImpl f')) q X
      ≤ E.matrixPolynomialIdentity F F' (fun _ => (E.disjointUnionImpl f, E.disjointUnionImpl f')) (fun _ => E.P ^ e) X' + (E.Z ^ (k + κ + 11))⁻¹ := h1
    _ ≤ 4 * (Fintype.card ι : ℝ) * ((E.disjointUnionImpl f : ℝ) + 1) * ((E.disjointUnionImpl f' : ℝ) + 1) ^ 2 *
          (3 * (E.Z ^ (k + κ + 11))⁻¹) + (E.Z ^ (k + κ + 11))⁻¹ := by linarith [h2]
    _ = (12 * ((Fintype.card ι : ℝ) * (((E.disjointUnionImpl f : ℝ) + 1) * ((E.disjointUnionImpl f' : ℝ) + 1) ^ 2)) + 1) *
          (E.Z ^ (k + κ + 11))⁻¹ := by ring
    _ ≤ E.Z ^ (κ + 11) * (E.Z ^ (k + κ + 11))⁻¹ := mul_le_mul_of_nonneg_right t3Impl hValueNonneg
    _ = (E.Z ^ k)⁻¹ := hfin

theorem localResolutionDataMatrix_2 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {μ : Type} [Fintype μ] [DecidableEq μ] (m : ℕ) (f f' : MvPolynomialSubringCondition L) (a c : Option μ → MeasurableBddAboveCarrier L)
      (G : Matrix (Option μ) (Option μ) ℤ) (q q' : Option μ → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)]
      (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)) (W : ∀ i, MixedSampleSpace → expIdentity E.w.D (q' i)), G = 1 ∨ G = matrixInProof_183 μ →
      (Fintype.card (Option μ) : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      (∀ τ j, f τ j ≤ m) → (∀ τ j, f' τ j ≤ m) → E.LogCondition_4 f f' →
      ((E.disjointUnionImpl f + E.disjointUnionImpl f' : ℕ) : ℝ) ≤ E.Z ^ 3 → (∀ i, E.MatrixPosCardBitsData m (a i) (q i)) → (∀ i, E.MatrixPosCardBitsData m (c i) (q' i)) →
      (∀ i τ j μ', a i τ j μ' ≤ E.idealInclusion f τ j μ') → (∀ i τ j μ', c i τ j μ' ≤ E.idealInclusion f' τ j μ') →
      (∀ i, E.NumberFieldCloseLogHeightSetupData m (E.disjointUnionImpl f + E.disjointUnionImpl f') (q i)) → (∀ i, E.NumberFieldCloseLogHeightSetupData m (E.disjointUnionImpl f + E.disjointUnionImpl f') (q' i)) →
      E.LocalResolutionDataCondition X → E.LocalResolutionDataCondition W →
      (∀ i, eventProbability (fun ω => E.finrankBound (E.disjointUnionImpl f + E.disjointUnionImpl f') (W i) ω ≠
        E.submoduleExpIdentity_6 G (E.disjointUnionImpl f + E.disjointUnionImpl f') X i ω) ≤ E.sc.τ / 16) →
      conePairing (E.S.polynomialIdentity (E.spanUniv a q X)) (E.S.polynomialIdentity (E.spanUniv c q' W)) ≤ (E.Z ^ k)⁻¹ :=
  IsGaloisNeZeroTheory_5.localResolutionDataMatrix_5 hH (supportIdentity hH)

end ArtinLSeries.LocalResolutionData

end
