module

public import P.FrobeniusLocalAnalysis.IteratedBoxSums.MulPosCoeZero
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.LocalResolutionData
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.ExpIdentityBound
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.ValuationPrimesLeSubmoduleMatrix
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.LocalResolutionDataNeZero2
public import P.GaloisReductionEstimates.LocalResidueTowers.FinrankBoundGt
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.LogPos

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.REqIsGaloisTheory_2.REqRLeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem isLtREq {E : LocalResolutionData L} (F : E.LocalLogConditionRLeTopLeData) (j : Fin F.S.r) : E.NumberFieldCloseLogHeightSetupData F.m' F.r (F.S.N j) := by
  have hj := j.isLt
  have hr := F.r_eq
  have hP0 : 0 < E.P := Nat.pos_of_ne_zero E.p.1.P.prop.ne_zero
  have hOneLeIffNeZeroIdentity : 1 ≤ E.Υ := Nat.one_le_pow _ _ hP0
  have hHahnSeriesIdentity : (1 : ℝ) ≤ E.sc.Y := by
    obtain ⟨P, hP⟩ : E.sc.ω.S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have := E.sc.ω.expLeAdd
      rw [h, Finset.sum_empty] at this
      norm_num at this
    have h7 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast E.sc.ω.naturalInProof P hP
    linarith [(E.sc.existsComputableEffectiveCase P hP).2]
  have hLogBound : F.S.N F.r ≤ F.S.N j := by
    unfold LocalImpl.ZeroEmodSubEmodTheory.LogCondition_3.N
    refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by rw [F.intermediateFieldIdentity_5]; exact hP0) ?_)
    have : F.S.r - F.r ≤ F.S.r - (j : ℕ) := by omega
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ this) _
  have hU := F.monotoneLe
  have hHQQ := F.arithmeticAllDegreesFormLe
  have primeInProof_32 : (1 : ℝ) ≤ (E.P : ℝ) ^ F.r := one_le_pow₀ (by exact_mod_cast hP0)
  have hSubgroupZModEqSubmodule : (1 : ℝ) ≤ E.sc.Y ^ F.m' := one_le_pow₀ hHahnSeriesIdentity
  have hPowEqPowLePowRight_11 : (0 : ℝ) ≤ (E.Υ : ℝ) ^ 2 := by positivity
  have hNUImpl : (F.S.ForAllDataFrameCondition : ℝ) ≤ F.S.N j := by
    have h1 : F.S.ForAllDataFrameCondition ≤ E.Υ * F.S.ForAllDataFrameCondition := Nat.le_mul_of_pos_left _ hOneLeIffNeZeroIdentity
    exact_mod_cast h1.trans (hU.trans hLogBound)
  have hbig : E.sc.Y ^ F.m' * (E.P : ℝ) ^ F.r * (E.Υ : ℝ) ^ 2 ≤ F.S.N j := hHQQ.trans hNUImpl
  refine ⟨?_, ?_, (F.side j (by omega)).2.2⟩
  · calc E.sc.Y ^ F.m' * (E.Υ : ℝ) ^ 2 = E.sc.Y ^ F.m' * 1 * (E.Υ : ℝ) ^ 2 := by ring
      _ ≤ E.sc.Y ^ F.m' * (E.P : ℝ) ^ F.r * (E.Υ : ℝ) ^ 2 := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left primeInProof_32 (by linarith)) hPowEqPowLePowRight_11
      _ ≤ F.S.N j := hbig
  · have : ((E.P ^ F.r * E.Υ ^ 2 : ℕ) : ℝ) ≤ F.S.N j := by
      push_cast
      calc (E.P : ℝ) ^ F.r * (E.Υ : ℝ) ^ 2 = 1 * (E.P : ℝ) ^ F.r * (E.Υ : ℝ) ^ 2 := by ring
        _ ≤ E.sc.Y ^ F.m' * (E.P : ℝ) ^ F.r * (E.Υ : ℝ) ^ 2 := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hSubgroupZModEqSubmodule (by positivity)) hPowEqPowLePowRight_11
        _ ≤ F.S.N j := hbig
    exact_mod_cast this

theorem supportIdentity (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.LocalLogConditionRLeTopLeData,
    E.NeZeroSubmoduleCondition F.m F.r (E.Z ^ k')⁻¹ (E.coneAckMembershipNe F.v) → conePairing (E.S.polynomialIdentity (u₀ F)) (E.S.polynomialIdentity (hasStrictFDerivAtInProof F)) ≤ (E.Z ^ k)⁻¹ := by
  intro k
  obtain ⟨κ, gam_2, hT⟩ := IsGaloisREqTheory.valuationPrimesLeSubmoduleMatrix (L := L)
  obtain ⟨k₁, isAdicCompleteSpan, hO⟩ := localResolutionDataNeZero_3 (L := L) (κ + 1) k
  obtain ⟨matrixInProof_11, hR⟩ := IsGaloisREqTheory.localResolutionData_7 (L := L) hH k₁
  obtain ⟨cH, hHasDerivAtEqDifferentiableAt_2⟩ := IsGaloisREqTheory.expIdentityBound (L := L)
  refine ⟨0, max (max gam_2 isAdicCompleteSpan) (max matrixInProof_11 cH), fun E hE F _ => ?_⟩
  have hIndepGt_2 : E.SubringLamCondition gam_2 := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have hAlgebraMapMemO_2 : E.SubringLamCondition isAdicCompleteSpan := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have hAlgebraMapMembership : E.SubringLamCondition matrixInProof_11 := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have hMonoIdentity_2 : E.SubringLamCondition cH := hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨hTi, hN, memStabilizerIff⟩ := hT E hIndepGt_2 F
  obtain ⟨Ê, hREq_3, toNNRealInProof_27⟩ := hHasDerivAtEqDifferentiableAt_2 E hMonoIdentity_2 F
  have hZ1 : (1 : ℝ) ≤ E.Z := by linarith [E.hZBound]
  have hREq_2 : (F.m' : ℝ) ≤ E.Z := F.realInProof_11
  have realInProof_42 : (F.r : ℝ) ≤ E.Z := le_trans (by exact_mod_cast F.r_le) hREq_2
  have hcard : (Fintype.card (Fin F.S.r) : ℝ) ≤ E.Z ^ (κ + 1) := by
    rw [Fintype.card_fin, F.r_eq]
    exact realInProof_42.trans (le_self_pow₀ hZ1 (Nat.succ_ne_zero κ))
  have hr3Impl : (F.r : ℝ) ≤ E.Z ^ 3 := realInProof_42.trans (le_self_pow₀ hZ1 (by norm_num))
  have hN' : radius (hasStrictFDerivAtInProof F) ≤ E.Z ^ (κ + 1) := hN.trans (pow_le_pow_right₀ hZ1 (Nat.le_succ κ))
  have hSubalgebraIdentity_5 : ∀ j : Fin F.S.r, E.MatrixPosCardBitsData F.m' (F.e j) (F.S.N j) := fun j =>
    ⟨le_trans F.hOneLeM F.natAbsLeSubgroup, F.hLe_17, hREq_2, REqIsGaloisTheory.REqIsGaloisTheory_3.subringInProof_47 F j,
      F.adm j (by have := j.isLt; have := F.r_eq; omega)⟩
  have hJImpl : E.LocalResolutionDataCondition (fun j : Fin F.S.r => F.X.X' j) := IsUniformLocal.computableGt (F.X.matrixZModZModGt F.S.r le_rfl)
  exact hO E hAlgebraMapMemO_2 F.m' F.r (fun j : Fin F.S.r => F.e j) (fun j => F.S.N j) (fun j => F.X.X' j) Ê
    (fun ω (j : Fin F.S.r) => Zd F j ω) (hasStrictFDerivAtInProof F) hcard hREq_2 hr3Impl hSubalgebraIdentity_5 (fun j => hR E hAlgebraMapMembership F j) (isLtREq F) hJImpl hREq_3 toNNRealInProof_27
    hTi hN' memStabilizerIff

end ArtinLSeries.LocalResolutionData.REqIsGaloisTheory_2.REqRLeTheory

end
