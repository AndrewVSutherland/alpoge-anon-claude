module

public import P.GaloisReductionEstimates.LocalResidueTowers.TopLeToNNReal
public import P.GaloisReductionEstimates.LocalResidueTowers.ExpEqPow
public import P.GaloisResidueFamilies.RationalApproximationBounds.LocalResolutionDataNeZero
public import P.GaloisReductionEstimates.LocalResidueTowers.ZModIdentity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem addIdentity_461 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ δ : ℝ,
    (∀ F : E.LocalLogConditionRLeTopLeData, E.NeZeroSubmoduleCondition F.m F.r δ (E.coneAckMembershipNe F.v) →
      F.γ - E.g.β * (E.Z ^ (k + 1))⁻¹ ≤ E.S.b F.EffectiveFormInjectiveCondition (E.S.isUnitIffEval (E.icoInProof F.σ F.r F.X.submoduleExpIdentity_2))) →
    ∀ (m m' r q : ℕ) [NeZero q] (σ α : ℕ → ℝ) (τ : L ≃ₐ[ℚ] L) (i : ℕ) (v : PrimesResLargeErrData L) (X : MixedSampleSpace → expIdentity E.w.D q),
      1 ≤ m → m ≤ m' → r ≤ m' → (m' : ℝ) ≤ E.Z → m' ≤ E.sc.n → i < E.intermediateFieldAlgebraicClosure →
      Antitone σ → (∀ j, σ j ≤ E.g.β * E.Z) → (∀ j, r ≤ j → σ j = 0) →
      (∀ j, r ≤ j → α j = 0) → (∀ j, α j ≤ σ j) →
      (∀ j, α j - α (j + 1) = 0 ∨ (E.g.β / E.sc.T ≤ α j - α (j + 1) ∧ α j - α (j + 1) ≤ E.expInProof_12 i)) →
      E.MatrixPosCardBitsData m (E.coneAckMembershipNe v) q → E.NeZeroSubmoduleCondition m r δ (E.coneAckMembershipNe v) → E.NumberFieldCloseLogHeightSetupData m r q →
      (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → IsUniformLocal X →
      E.localResolutionData_2 * ∑ j ∈ Finset.range r, α j * (v τ i j : ℝ) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.fractionRingAlgebraMap (E.coneAckMembershipNe v) q X) (E.S.isUnitIffEval (E.icoInProof σ r X)) := by
  intro k
  obtain ⟨cS, hS⟩ := ExpLogEqAbsHmmTheory.expEqPow_6 (L := L)
  obtain ⟨countableMvPolynomial, hM⟩ := SumRangeSubAbsSubLeTheory.localResolutionDataNeZero_13 (L := L) k
  refine ⟨max (max cS countableMvPolynomial) 1, fun E hE δ hF m m' r q _ σ α τ i v X hm1 hmm' hIsLittleOLogRpowAtTop hREq_2 maxHmm hi hAdjoinRootIdentity hBBound_11 hAlgebraMapIdentity_11 hMaxIdentity_4 hValuationIdentity_35
    hAddIdentity_19 hSubalgebraIdentity_5 evalInProof_33 hPosIdentity hTopIdentity_3 hX => ?_⟩
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hZ0 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos hZ1
  have hStepIdentity_2 := E.logBound.1.2
  have hAddBound_15 : (1 : ℝ) ≤ E.g.β := le_trans (one_le_pow₀ coefficientNormInProof) hStepIdentity_2.2.2.1
  have filterInProof_54 : (0 : ℝ) ≤ E.g.β := le_trans zero_le_one hAddBound_15
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  ·
    have h0 : E.icoInProof σ 0 X = 0 := by simp [LocalResolutionData.icoInProof]
    rw [h0, Finset.sum_range_zero, mul_zero, zero_sub]
    simp only [LamDenseIsDenseLamData.isUnitIffEval, LamDenseIsDenseLamData.b, GeometryPlace.integralIdentityEq, GeometryPlace.valueEqZero_16]
    have : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_nonneg filterInProof_54 (inv_nonneg.mpr (pow_nonneg hZ0.le k))
    linarith
  obtain ⟨S, hP, hArithmeticIdentity, hr, hQEqMul, hAevalIdentity_12, hA0Impl, hInjectiveEqFaithfulSMul, hJNotMemA, hAU, hMvPolynomialIdentity_18, hBaseEqHCsubN, hUle, hHQQ, hUbaseHUmem, htop, hExpEqLeTrans_2⟩ :=
    hS E (hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))) m m' r q hm1 hmm' hr1 hIsLittleOLogRpowAtTop hREq_2 maxHmm
      hSubalgebraIdentity_5.2.2.2.2 hPosIdentity hTopIdentity_3
  obtain ⟨Lt, hBlockTriangularEqBy⟩ := IndepInjEqTheory.zModIdentity_25 S hQEqMul X hX
  let F : E.LocalLogConditionRLeTopLeData :=
    { m := m, m' := m', r := r, σ := σ, α := α, τ := τ, i := i, v := v, S := S, X := Lt, hOneLeM := hm1,
      natAbsLeSubgroup := hmm', r_le := hIsLittleOLogRpowAtTop, realInProof_11 := hREq_2, hLe_17 := maxHmm, fderivIdentityLtPow := hi, antitoneInProof := hAdjoinRootIdentity, hMulBound := hBBound_11,
      hEqInProof_4 := hAlgebraMapIdentity_11, hValueEqZero_8 := hMaxIdentity_4, oneBound_32 := hValuationIdentity_35, hAddEqExp := hAddIdentity_19, intermediateFieldIdentity_5 := hP, hEqInProof_24 := hArithmeticIdentity, r_eq := hr,
      topBound_2 := ⟨hSubalgebraIdentity_5.1, hSubalgebraIdentity_5.2.1, hSubalgebraIdentity_5.2.2.1, hSubalgebraIdentity_5.2.2.2.1, hA0Impl⟩,
      topLe_3 := ⟨hSubalgebraIdentity_5.1, hSubalgebraIdentity_5.2.1, hSubalgebraIdentity_5.2.2.1, hSubalgebraIdentity_5.2.2.2.1, hInjectiveEqFaithfulSMul⟩,
      adm := hJNotMemA, topLe := hAU, side := hMvPolynomialIdentity_18, topLe_4 := hBaseEqHCsubN, monotoneLe := hUle, arithmeticAllDegreesFormLe := hHQQ, hMulBound_22 := hUbaseHUmem,
      top_le := htop, hMulLeExp_2 := hExpEqLeTrans_2 }
  have hLinearIndependentGt := hF F evalInProof_33
  have hPrimrecSuccEqZero_3 : IsUniformLocal Lt.submoduleExpIdentity_2 := (indepIff.mp Lt.valuationIdentity_2).1
  have hD : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h2 : ((Fintype.card E.w.D : ℕ) : ℝ) ≤ (2 : ℝ) ^ Fintype.card E.w.D := by
      exact_mod_cast (Nat.lt_two_pow_self (n := Fintype.card E.w.D)).le
    have hP2 : (2 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by
      have h5 := E.mBound
      exact_mod_cast (by omega : 2 ≤ (E.p.1.P : ℕ))
    calc (Fintype.card E.w.D : ℝ) ≤ (2 : ℝ) ^ Fintype.card E.w.D := h2
      _ ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := pow_le_pow_left₀ (by norm_num) hP2 _
      _ ≤ E.Z := E.pow_le
  have hcR : 1 ≤ E.matrixInProof_11 := le_trans (le_max_right _ _) hE.1
  have hZT : E.Z ≤ E.sc.T := by
    have h := hE.2.1
    exact le_trans (le_self_pow₀ hZ1 (by omega)) h
  have hDisjointUnionIdentity : E.sc.T ≤ E.sc.lo := by
    have h1 : E.sc.T ≤ E.g.β * E.sc.T := le_mul_of_one_le_left (by linarith) hAddBound_15
    have h2 : E.g.β * E.sc.T ≤ (E.g.β * E.sc.T) ^ E.matrixInProof_11 := le_self_pow₀ (by nlinarith) (by omega)
    exact h1.trans (h2.trans hStepIdentity_2.2.2.2.1)
  have hOneBound_29 : ((E.Υ : ℕ) : ℝ) = ((E.P : ℕ) : ℝ) ^ E.υ := by simp [LocalResolutionData.Υ]
  have hOneLeLo : (1 : ℝ) ≤ E.sc.lo := coefficientNormInProof.trans hDisjointUnionIdentity
  have hCardEqBy_139 : (Fintype.card E.w.D : ℝ) ≤ (E.Υ : ℝ) := by
    rw [hOneBound_29]
    calc (Fintype.card E.w.D : ℝ) ≤ E.sc.lo := hD.trans (hZT.trans hDisjointUnionIdentity)
      _ ≤ E.sc.lo ^ 2 := by nlinarith
      _ ≤ _ := E.hPowBound_9
  have hOneLeIffNeZeroIdentity : (1 : ℝ) ≤ (E.Υ : ℝ) := by rw [hOneBound_29]; exact hOneLeLo.trans ((by nlinarith : E.sc.lo ≤ E.sc.lo ^ 2).trans E.hPowBound_9)
  have hpr : eventProbability (fun o => E.w.submoduleInProof_5 1 X o ≠ E.w.submoduleInProof_5 1 Lt.submoduleExpIdentity_2 o) ≤ (E.Υ : ℝ)⁻¹ := by
    have hq0Impl : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have hHmm : (q : ℝ) ≤ S.Ω := by exact_mod_cast hQEqMul
    have hValuePos_34 : (0 : ℝ) < S.Ω := lt_of_lt_of_le hq0Impl hHmm
    have hCardBound_12 : ((E.P : ℝ) ^ r) * (E.Υ : ℝ) ^ 2 ≤ q := by exact_mod_cast hPosIdentity.2.1
    calc eventProbability (fun o => E.w.submoduleInProof_5 1 X o ≠ E.w.submoduleInProof_5 1 Lt.submoduleExpIdentity_2 o)
        ≤ eventProbability (fun o => ∃ j, (Lt.submoduleExpIdentity_2 o j).val ≠ (X o j).val) := by
          refine AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe fun o ho => ?_
          by_contra hc
          push_neg at hc
          apply ho
          simp only [ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.submoduleInProof_5, ZeroFreeHalfPlane.Field.lieLeNorm]
          exact Finset.sum_congr rfl fun j _ => by rw [hc j]
      _ ≤ Fintype.card E.w.D * ((S.Ω : ℝ) - q) / S.Ω := hBlockTriangularEqBy
      _ ≤ Fintype.card E.w.D * ((E.P : ℝ) ^ r) / S.Ω := by
          gcongr
      _ ≤ (E.Υ : ℝ) * ((E.P : ℝ) ^ r) / ((E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2) := by
          have primeInProof_32 : (0 : ℝ) < (E.P : ℝ) ^ r := by
            have : (0 : ℝ) < (E.P : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
            positivity
          rw [div_le_div_iff₀ hValuePos_34 (by positivity)]
          have := mul_le_mul hCardEqBy_139 (hCardBound_12.trans hHmm) (by positivity) (by linarith)
          nlinarith [this]
      _ = (E.Υ : ℝ)⁻¹ := by
          have primeInProof_32 : (E.P : ℝ) ^ r ≠ 0 := pow_ne_zero _ (by exact_mod_cast (NeZero.ne _))
          have hLtOfLtOfLeIdentity_6 : (E.Υ : ℝ) ≠ 0 := by linarith
          field_simp
  have homogeneousComponentMemMove := hM E (hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))) m r q S.Ω (E.coneAckMembershipNe v) σ X Lt.submoduleExpIdentity_2
    hSubalgebraIdentity_5 F.topLe_3 hX hPrimrecSuccEqZero_3 (le_trans (by exact_mod_cast hIsLittleOLogRpowAtTop) hREq_2) hAdjoinRootIdentity hBBound_11 hAlgebraMapIdentity_11 hpr
  have hPowEqPowAdd : 2 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv, ← mul_assoc, mul_comm 2, mul_assoc]
    have hk : 0 ≤ (E.Z ^ k)⁻¹ := inv_nonneg.mpr (pow_nonneg hZ0.le k)
    have h2 : 2 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hZ0]
      linarith [E.hZBound]
    nlinarith
  have hab := (abs_le.mp homogeneousComponentMemMove).1
  have hIsIntegralEqBy : E.g.β * (2 * (E.Z ^ (k + 1))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_left hPowEqPowAdd filterInProof_54
  change E.localResolutionData_2 * ∑ j ∈ Finset.range r, α j * (v τ i j : ℝ) - E.g.β * (E.Z ^ (k + 1))⁻¹ ≤
    E.S.b (E.ℛ.fractionRingAlgebraMap (E.coneAckMembershipNe v) S.Ω Lt.submoduleExpIdentity_2) (E.S.isUnitIffEval (E.icoInProof σ r Lt.submoduleExpIdentity_2)) at hLinearIndependentGt
  linarith

end ArtinLSeries.LocalResolutionData

end
