module
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.SubmoduleExpIdentity
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.RingHomSurjectiveCastHom

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace IsGaloisNeZeroTheory_3

theorem transfer : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (c : ι → MeasurableBddAboveCarrier L) (s : MeasurableBddAboveCarrier L) (G : Matrix ι ι ℤ)
      (q q' naturalInProof_52 : ι → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] [∀ i, NeZero (naturalInProof_52 i)]
      (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)) (W : ∀ i, MixedSampleSpace → expIdentity E.w.D (q' i)) (D : ∀ i, MixedSampleSpace → expIdentity E.w.D (naturalInProof_52 i))
      (H : ι → MixedSampleSpace → expIdentity E.w.D (E.localResolutionData r)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i j, G i j = 0 ∨ G i j = 1) → G.det = 1 →
      (∀ i, E.MatrixPosCardBitsData m s (q i)) → (∀ i, E.MatrixPosCardBitsData m s (naturalInProof_52 i)) → (∀ i, E.MatrixPosCardBitsData m (c i) (q' i)) →
      (∀ i, E.MatrixPosCardBitsData m (c i) E.top) → E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ s → (∀ i, E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ (c i)) →
      (∀ i, E.NumberFieldCloseLogHeightSetupData m r (q i)) → (∀ i, E.NumberFieldCloseLogHeightSetupData m r (q' i)) → (∀ i, E.NumberFieldCloseLogHeightSetupData m r (naturalInProof_52 i)) → (∀ i, E.P ^ r ∣ naturalInProof_52 i) →
      E.LocalResolutionDataCondition X → E.LocalResolutionDataCondition W → IsUniformLocal (fun ω => ((fun i => D i ω), (fun i => H i ω))) →
      (∀ i, eventProbability (fun ω => E.finrankBound r (W i) ω ≠ E.submoduleExpIdentity_6 G r X i ω) ≤ E.sc.τ / 16) →
      conePairing (E.S.polynomialIdentity (E.spanUniv (fun _ => s) naturalInProof_52 D)) (E.S.polynomialIdentity (E.spanUniv c (fun _ => E.top) (submoduleExpIdentity_7 E G r D H))) ≤
        conePairing (E.S.polynomialIdentity (E.spanUniv (fun _ => s) q X)) (E.S.polynomialIdentity (E.spanUniv c q' W)) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₁, primeCondition_23⟩ := finrankBoundBound (L := L) κ (k + κ + 2)
  obtain ⟨c₂, argumentInProof_20⟩ := SurjectiveEvalRingHomSurjectiveTheory.localResolutionDataNeZero_2 (L := L) κ
  obtain ⟨c₃, hN⟩ := SurjectiveEvalRingHomSurjectiveTheory.polynomialIdentityLePow_2 (L := L) κ
  obtain ⟨c₄, fieldRangeInProof_4⟩ := SurjectiveEvalRingHomSurjectiveTheory.powGtMatrix (L := L)
  refine ⟨k', max c₁ (max c₂ (max c₃ c₄)), ?_⟩
  intro E hE ι _ _ m r c s G q q' naturalInProof_52 _ _ _ X W D H hcard hr hEqInProof_59 hdetImpl hFs hcardInProof_17 hFc hcardInProof_20 hRs houseCoeff hSqImpl hcardHf hcardInProof_13
    hdivImpl hX hW realInProof_52 hres
  have hCoeffMemExpBound : E.SubringLamCondition c₁ := hE.mono (le_max_left _ _)
  have monicInProof_35 : E.SubringLamCondition c₂ := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have hMonoIdentity : E.SubringLamCondition c₃ := hE.mono (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
  have hMonoIdentity_4 : E.SubringLamCondition c₄ := hE.mono (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hZ0 : (0 : ℝ) < E.Z := by linarith
  have hRLePow : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have h3 : E.Z ^ 3 ≤ E.Z ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    exact_mod_cast (le_trans hr h3).trans (Nat.le_ceil _)
  obtain ⟨Dt, matrixInProof_38, hMatrixHagree, hagreeImpl⟩ := argumentInProof_20 E monicInProof_35 r q naturalInProof_52 X D H hcard hr (fun i => (hSqImpl i).2.1) hdivImpl hX realInProof_52
  rw [fieldRangeInProof_4 E hMonoIdentity_4 m r G s c naturalInProof_52 D Dt H matrixInProof_38 hcardInProof_17 hcardInProof_20 hdetImpl hRLePow hdivImpl realInProof_52 hMatrixHagree]
  have hComputableGtIdentity_3 : E.LocalResolutionDataCondition Dt := ArithmeticProofFramework.ResidueGeometry.IsUniformLocal.computableGt hMatrixHagree
  have hMulEqLeMulOfOneLeRight_2 : E.LocalResolutionDataCondition (submoduleExpIdentity_7 E G r Dt matrixInProof_38) := SurjectiveEvalRingHomSurjectiveTheory.neZeroPowNeZero_3 E G r Dt matrixInProof_38 hRLePow hdivImpl hdetImpl hMatrixHagree
  have hOneStrictBound_3 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
  have h1 : dist (E.S.polynomialIdentity (E.spanUniv (fun _ => s) q X)) (E.S.polynomialIdentity (E.spanUniv (fun _ => s) naturalInProof_52 Dt)) ≤
      (E.Z ^ (k + κ + 2))⁻¹ := by
    refine primeCondition_23 E hCoeffMemExpBound m r (fun _ => s) q naturalInProof_52 X Dt hcard hFs hcardInProof_17 (fun _ => hRs) hSqImpl hcardInProof_13 hX hComputableGtIdentity_3 ?_
    intro i
    have hp := hagreeImpl i
    have hτ : 0 ≤ E.sc.τ := by
      by_contra hFderivEqBy
      have hneg := lt_of_not_ge hFderivEqBy
      have : E.sc.τ / (32 * E.Z ^ κ) < 0 := div_neg_of_neg_of_pos hneg (by positivity)
      linarith [ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.valueNonneg_6 (fun ω => E.finrankBound r (Dt i) ω ≠ E.finrankBound r (X i) ω)]
    calc eventProbability (fun o => E.finrankBound r (X i) o ≠ E.finrankBound r (Dt i) o)
        = eventProbability (fun ω => E.finrankBound r (Dt i) ω ≠ E.finrankBound r (X i) ω) := ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.propextSubmoduleEq (fun ω => ne_comm)
      _ ≤ E.sc.τ / (32 * E.Z ^ κ) := hp
      _ ≤ E.sc.τ / 8 := div_le_div_of_nonneg_left hτ (by norm_num) (by nlinarith)
  have h2 : dist (E.S.polynomialIdentity (E.spanUniv c q' W)) (E.S.polynomialIdentity (E.spanUniv c (fun _ => E.top) (submoduleExpIdentity_7 E G r Dt matrixInProof_38))) ≤
      (E.Z ^ (k + κ + 2))⁻¹ := by
    refine primeCondition_23 E hCoeffMemExpBound m r c q' (fun _ => E.top) W (submoduleExpIdentity_7 E G r Dt matrixInProof_38) hcard hFc hcardInProof_20 houseCoeff hcardHf
      (fun i => SurjectiveEvalRingHomSurjectiveTheory.topInProof_18 E (hcardInProof_13 i)) hW hMulEqLeMulOfOneLeRight_2 ?_
    intro i
    rw [SurjectiveEvalRingHomSurjectiveTheory.finrankBoundIdentity_26 E G r Dt matrixInProof_38 hRLePow hdivImpl i]
    exact SurjectiveEvalRingHomSurjectiveTheory.finrankBoundBound_5 E κ G r X W Dt hcard hres hagreeImpl i
  have hn1 : radius (E.S.polynomialIdentity (E.spanUniv (fun _ => s) q X)) ≤ E.Z ^ (κ + 1) := hN E hMonoIdentity m (fun _ => s) q X hcard hFs hX
  have hn2 : radius (E.S.polynomialIdentity (E.spanUniv c (fun _ => E.top) (submoduleExpIdentity_7 E G r Dt matrixInProof_38))) ≤ E.Z ^ (κ + 1) :=
    hN E hMonoIdentity m c (fun _ => E.top) (submoduleExpIdentity_7 E G r Dt matrixInProof_38) hcard hcardInProof_20 hMulEqLeMulOfOneLeRight_2
  have algebraMapInProof_147 := SurjectiveEvalRingHomSurjectiveTheory.matrixBound_153 (E.S.polynomialIdentity (E.spanUniv (fun _ => s) naturalInProof_52 Dt))
    (E.S.polynomialIdentity (E.spanUniv (fun _ => s) q X)) (E.S.polynomialIdentity (E.spanUniv c (fun _ => E.top) (submoduleExpIdentity_7 E G r Dt matrixInProof_38)))
    (E.S.polynomialIdentity (E.spanUniv c q' W))
  rw [dist_comm] at h1
  rw [dist_comm] at h2
  have hd1Impl := dist_nonneg (x := E.S.polynomialIdentity (E.spanUniv (fun _ => s) naturalInProof_52 Dt)) (y := E.S.polynomialIdentity (E.spanUniv (fun _ => s) q X))
  have hd2Impl := dist_nonneg (x := E.S.polynomialIdentity (E.spanUniv c (fun _ => E.top) (submoduleExpIdentity_7 E G r Dt matrixInProof_38)))
    (y := E.S.polynomialIdentity (E.spanUniv c q' W))
  have hPolynomialIdentityEqDistNonneg : 0 ≤ radius (E.S.polynomialIdentity (E.spanUniv (fun _ => s) q X)) := dist_nonneg
  have hNonnegativeEqPowLtPowLeft : 0 ≤ radius (E.S.polynomialIdentity (E.spanUniv c (fun _ => E.top) (submoduleExpIdentity_7 E G r Dt matrixInProof_38))) := dist_nonneg
  have hkeyImpl : (E.Z ^ (k + κ + 2))⁻¹ * E.Z ^ (κ + 1) * 2 ≤ (E.Z ^ k)⁻¹ := by
    have hpowImpl : E.Z ^ (k + κ + 2) = E.Z ^ k * E.Z ^ (κ + 1) * E.Z := by ring
    rw [hpowImpl]
    have hk0Impl : 0 < E.Z ^ k := pow_pos hZ0 _
    have hValueNonneg_22 : 0 < E.Z ^ (κ + 1) := pow_pos hZ0 _
    field_simp
    nlinarith
  have e1 := mul_le_mul h1 hn2 hNonnegativeEqPowLtPowLeft (by positivity)
  have e2 := mul_le_mul hn1 h2 hd2Impl (by positivity)
  nlinarith [algebraMapInProof_147, e1, e2, hkeyImpl]

end IsGaloisNeZeroTheory_3

end ArtinLSeries.LocalResolutionData

end
