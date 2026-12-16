module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ElimLeCard

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.IsGaloisTopTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem isOpenMemTarget : ∀ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ (m r : ℕ) (a s : MeasurableBddAboveCarrier L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → MeasurableBddAboveCarrier.subringInProof_3 E.g m a → MeasurableBddAboveCarrier.subringInProof_3 E.g m s →
      (r : ℝ) ≤ E.Z ^ 3 → E.NumberFieldCloseLogHeightSetupData m r E.top →
      ∀ (D : MixedSampleSpace → expIdentity E.w.D E.top) (W : MixedSampleSpace → expIdentity E.w.D (E.localResolutionData E.υ)), IsUniformLocal (pairVariables W D) →
        dist (E.rangeInclusion a (E.localResolutionData E.υ) W ⊞₂ E.rangeInclusion s E.top D)
            (E.S.polynomialIdentity (E.spanUniv (fun _ : Unit => s) (fun _ => E.top) (fun _ => D))) ≤
          Real.sqrt (rangeIoi_5 m a a) + (E.Z ^ k)⁻¹ := by
  intro k
  obtain ⟨c₀, hc₀⟩ := NeZeroMeasureTheoryTheory.rangeInclusionLeAdd (L := L)
  refine ⟨max (max c₀ (2 * k)) 7, ?_⟩
  intro E hE m r a s hm1 realInProof_34 hmn ha hs hr hCardBound_12 D W hWD
  have distInProof_12 : E.SubringLamCondition c₀ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) hZImpl
  have hZ0 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos hZ1
  have hZT : E.Z ^ (max (max c₀ (2 * k)) 7) ≤ E.sc.T := hE.2.1
  have hT0Impl : (0 : ℝ) < E.sc.T := lt_of_lt_of_le (by norm_num) E.sc.tEqLeSelfPowLe
  have hW : IsUniformLocal W := ExportDependsOnTheory.submoduleSubmoduleHA hWD
  have hsum : E.spanUniv (fun _ : Unit => s) (fun _ => E.top) (fun _ => D) = E.ℛ.fractionRingAlgebraMap s E.top D := by
    simp only [LocalResolutionData.spanUniv, boxSum, Finset.univ_unique, Finset.toList_singleton, List.map_cons,
      List.map_nil, List.foldr_cons, List.foldr_nil, boxEqTop]
  rw [hsum]
  have hcR : 1 ≤ E.matrixInProof_11 := le_trans (le_trans (by norm_num) (le_max_right _ _)) hE.1
  obtain ⟨⟨-, ⟨-, -, hPowBound_72, hLoBound_3, -⟩⟩, -⟩ := E.logBound
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
  have hAddBound_15 : (1 : ℝ) ≤ E.g.β := le_trans (one_le_pow₀ coefficientNormInProof) hPowBound_72
  have hOneLeLo : (1 : ℝ) ≤ E.sc.lo := le_trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hAddBound_15 coefficientNormInProof)) hLoBound_3
  have hP1 : 1 ≤ E.P := le_trans (by norm_num) E.mBound
  have hLocalResolutionDataIdentity_3 : ((E.Υ : ℕ) : ℝ) = ((E.P : ℕ) : ℝ) ^ E.υ := by simp [LocalResolutionData.Υ]
  have hLeSelfPowIdentity : E.sc.lo ≤ ((E.Υ : ℕ) : ℝ) := by
    rw [hLocalResolutionDataIdentity_3]; nlinarith [E.hPowBound_9]
  have hLtOfLtOfLeIdentity_6 : (0 : ℝ) < ((E.Υ : ℕ) : ℝ) := lt_of_lt_of_le one_pos (le_trans hOneLeLo hLeSelfPowIdentity)
  have hTopEqBy_3 : E.top ≤ E.localResolutionData E.υ * E.Υ := by
    simp only [LocalResolutionData.top, LocalResolutionData.localResolutionData, LocalResolutionData.Υ, ← pow_add]
    exact Nat.pow_le_pow_right hP1 (by omega)
  have htop : ((E.top : ℕ) : ℝ) ≤ ((E.localResolutionData E.υ : ℕ) : ℝ) * ((E.Υ : ℕ) : ℝ) := by exact_mod_cast hTopEqBy_3
  have hTopEqBy_8 : E.localResolutionData E.υ ≤ E.top := by
    simp only [LocalResolutionData.top, LocalResolutionData.localResolutionData]
    exact Nat.pow_le_pow_right hP1 (Nat.sub_le _ _)
  have hadm1 : E.sc.Y ^ m * E.sc.lo ≤ ((E.localResolutionData E.υ : ℕ) : ℝ) := by
    have h1 := hCardBound_12.1
    have ht0Impl : (0 : ℝ) ≤ ((E.localResolutionData E.υ : ℕ) : ℝ) := Nat.cast_nonneg _
    have hyuImpl : E.sc.Y ^ m * ((E.Υ : ℕ) : ℝ) ≤ ((E.localResolutionData E.υ : ℕ) : ℝ) := by
      by_contra hcon
      have := mul_lt_mul_of_pos_right (lt_of_not_ge hcon) hLtOfLtOfLeIdentity_6
      nlinarith
    rcases le_or_gt 0 (E.sc.Y ^ m) with hy | hy
    · exact le_trans (mul_le_mul_of_nonneg_left hLeSelfPowIdentity hy) hyuImpl
    · nlinarith
  have hadm2 : (Fintype.card E.w.D : ℝ) * Real.log ((E.localResolutionData E.υ : ℕ) : ℝ) ≤ E.sc.T := by
    have primeInProof_32 : (1 : ℝ) ≤ ((E.P : ℕ) : ℝ) := by exact_mod_cast hP1
    have hLogLeS : 0 ≤ Real.log ((E.P : ℕ) : ℝ) := Real.log_nonneg primeInProof_32
    have hd0Impl : (0 : ℝ) ≤ (Fintype.card E.w.D : ℝ) := Nat.cast_nonneg _
    have hlt : Real.log ((E.localResolutionData E.υ : ℕ) : ℝ) ≤ (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log ((E.P : ℕ) : ℝ) := by
      have hpos : (0 : ℝ) < ((E.localResolutionData E.υ : ℕ) : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (E.localResolutionData E.υ))
      have h := Real.log_le_log hpos (show ((E.localResolutionData E.υ : ℕ) : ℝ) ≤ ((E.top : ℕ) : ℝ) by exact_mod_cast hTopEqBy_8)
      refine le_trans h (le_of_eq ?_)
      simp only [LocalResolutionData.top, Nat.cast_pow, Real.log_pow]
    have hdP : (Fintype.card E.w.D : ℝ) * Real.log ((E.P : ℕ) : ℝ) ≤ Real.log E.Z := by
      rw [← Real.log_pow]
      exact Real.log_le_log (pow_pos (lt_of_lt_of_le one_pos primeInProof_32) _) E.pow_le
    have hCardEqBy_3 : Real.log E.Z ≤ E.Z := by
      have := Real.add_one_le_exp (Real.log E.Z)
      rw [Real.exp_log hZ0] at this; linarith
    have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (pow_nonneg hZ0.le _))
    have hPowEqPowMul_3 : E.Z ≤ E.Z ^ 6 := le_self_pow₀ hZ1 (by norm_num)
    have hPowEqLeTrans_53 : E.Z ^ 7 ≤ E.sc.T := le_trans (pow_le_pow_right₀ hZ1 (le_max_right _ _)) hZT
    have hc0 : (0 : ℝ) ≤ (⌈E.Z ^ 5⌉₊ : ℝ) := Nat.cast_nonneg _
    calc (Fintype.card E.w.D : ℝ) * Real.log ((E.localResolutionData E.υ : ℕ) : ℝ)
        ≤ (Fintype.card E.w.D : ℝ) * ((⌈E.Z ^ 5⌉₊ : ℝ) * Real.log ((E.P : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hlt hd0Impl
      _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log ((E.P : ℕ) : ℝ)) := by ring
      _ ≤ (E.Z ^ 5 + 1) * E.Z := by
          apply mul_le_mul hceil (le_trans hdP hCardEqBy_3) (mul_nonneg hd0Impl hLogLeS) (by positivity)
      _ ≤ E.Z ^ 7 := by nlinarith [pow_pos hZ0 6]
      _ ≤ E.sc.T := hPowEqLeTrans_53
  have elimSym_2 : E.MatrixPosCardBitsData m a (E.localResolutionData E.υ) := ⟨hm1, hmn, realInProof_34, ha, hadm1, hadm2⟩
  have hn := hc₀ E distInProof_12 m (E.localResolutionData E.υ) a W elimSym_2 hW
  have hd : dist (E.rangeInclusion a (E.localResolutionData E.υ) W ⊞₂ E.rangeInclusion s E.top D) (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap s E.top D)) ≤
      radius (E.rangeInclusion a (E.localResolutionData E.υ) W) := by
    have h := ArithmeticProofFramework.RadialMetricAction.distBound (E.rangeInclusion a (E.localResolutionData E.υ) W) (E.rangeInclusion s E.top D) 0 (E.rangeInclusion s E.top D)
    rw [ArithmeticProofFramework.RadialMetricAction.xIdentity, dist_self, add_zero] at h
    exact h
  refine le_trans hd ?_
  have hε0 : (0 : ℝ) < (E.Z ^ k)⁻¹ := inv_pos.mpr (pow_pos hZ0 _)
  have hPowEqBy_172 : E.sc.T⁻¹ ≤ ((E.Z ^ k)⁻¹) ^ 2 := by
    rw [inv_pow, ← pow_mul]
    apply inv_anti₀ (pow_pos hZ0 _)
    refine le_trans (pow_le_pow_right₀ hZ1 ?_) hZT
    exact le_trans (by omega) (le_trans (le_max_right c₀ (2 * k)) (le_max_left _ _))
  have inlInr := ArithmeticProofFramework.RadialMetricAction.valueNonneg (E.rangeInclusion a (E.localResolutionData E.υ) W)
  have hS0 : 0 ≤ Real.sqrt (rangeIoi_5 m a a) := Real.sqrt_nonneg _
  have hG : rangeIoi_5 m a a ≤ Real.sqrt (rangeIoi_5 m a a) ^ 2 := by
    rcases le_or_gt 0 (rangeIoi_5 m a a) with h | h
    · rw [Real.sq_sqrt h]
    · nlinarith
  nlinarith
