module

public import P.GaloisReductionEstimates.LocalResidueTowers.TopLeToNNReal
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.DistBound
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.PowBound
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MatrixLePow
public import P.LocalDegreesAtPrimes.WordMatrices.IocGrpOver

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem LocalLogConditionRLeTopLeData.powLeCard_19 {E : LocalResolutionData L} (F : E.LocalLogConditionRLeTopLeData) (hc : 2 ≤ E.matrixInProof_11) :
    radius F.B ^ 2 ≤ 2 * Fintype.card E.w.D * E.sc.T := by
  have elimSym_2 := F.topBound_2
  have hU := F.X.matrixZModZModGt 0 (Nat.zero_le _)
  have h3 := ExportDependsOnTheory.submoduleSubmoduleHA (ExportDependsOnTheory.submoduleHASubmodule hU)
  have hX : IsUniformLocal (F.X.X 0) := (iffCardSubmoduleIndep.1 h3).1 ⟨0, by omega⟩
  exact QuantitativeNeZeroSubmoduleDepthData.powLeCard E.ℛ (by omega) hc
    ⟨elimSym_2.1, elimSym_2.2.1, E.g, E.logBound, E.hMulLeB, elimSym_2.2.2.2.1⟩ elimSym_2.2.2.2.2 hX

theorem localResolutionDataBound_3 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ F : E.LocalLogConditionRLeTopLeData, E.NeZeroSubmoduleCondition F.m F.r (E.Z ^ k')⁻¹ (E.coneAckMembershipNe F.v) →
      F.γ - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.isUnitIffEval F.u) := by
  intro k
  obtain ⟨c₁, hstepImpl⟩ := REqIsGaloisTheory.distBound_224 hH
  obtain ⟨c₂, hSphereMembership⟩ := REqIsGaloisTheory.powBoundInProof_587 hH (k + 1)
  refine ⟨0, max (max c₁ c₂) (2 * k + 8), ?_⟩
  intro E hE F _
  have hE1 : E.SubringLamCondition c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have hE2Impl : E.SubringLamCondition c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have hMap_3 : E.SubringLamCondition (2 * k + 8) := hE.mono (le_max_right _ _)
  have hZBound_4 : (100 : ℝ) ≤ E.Z := E.hZBound
  have hZ0 : 0 < E.Z := by linarith
  have updateInProof_20 : E.Z ^ (2 * k + 8) ≤ E.sc.T := hMap_3.2.1
  have hT0Impl : 0 < E.sc.T := lt_of_lt_of_le (by positivity) updateInProof_20
  have hβ : 0 < E.g.β := E.g.hValuePos
  have hchain : ∀ n : ℕ, n ≤ F.r → dist (E.S.isUnitIffEval (E.A • REqIsGaloisTheory.normLeBoundedContinuousFunction F n)) (E.S.isUnitIffEval (E.A • REqIsGaloisTheory.normLeBoundedContinuousFunction F 0)) ≤
      n * (E.g.β / E.sc.T) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      calc dist (E.S.isUnitIffEval (E.A • REqIsGaloisTheory.normLeBoundedContinuousFunction F (n + 1))) (E.S.isUnitIffEval (E.A • REqIsGaloisTheory.normLeBoundedContinuousFunction F 0))
          ≤ dist (E.S.isUnitIffEval (E.A • REqIsGaloisTheory.normLeBoundedContinuousFunction F (n + 1))) (E.S.isUnitIffEval (E.A • REqIsGaloisTheory.normLeBoundedContinuousFunction F n)) +
            dist (E.S.isUnitIffEval (E.A • REqIsGaloisTheory.normLeBoundedContinuousFunction F n)) (E.S.isUnitIffEval (E.A • REqIsGaloisTheory.normLeBoundedContinuousFunction F 0)) := dist_triangle _ _ _
        _ ≤ E.g.β / E.sc.T + n * (E.g.β / E.sc.T) := add_le_add (hstepImpl E hE1 F n (by omega)) (ih (by omega))
        _ = ((n + 1 : ℕ) : ℝ) * (E.g.β / E.sc.T) := by push_cast; ring
  have hd := hchain F.r le_rfl
  rw [REqIsGaloisTheory.rEqIsLtEq]
  have hvol : ∀ y, E.S.integralIdentity (E.S.isUnitIffEval y) = 0 := fun y => (E.S.surjectiveIffValuation.integralIdentityIdentity y y).2.1
  have hlip : |E.S.b F.B (E.S.isUnitIffEval (E.A • REqIsGaloisTheory.normLeBoundedContinuousFunction F F.r)) - E.S.b F.B (E.S.isUnitIffEval (E.A • REqIsGaloisTheory.normLeBoundedContinuousFunction F 0))| ≤
      2 * radius F.B * dist (E.S.isUnitIffEval (E.A • REqIsGaloisTheory.normLeBoundedContinuousFunction F F.r)) (E.S.isUnitIffEval (E.A • REqIsGaloisTheory.normLeBoundedContinuousFunction F 0)) :=
    E.S.surjectiveIffValuation.distH0 F.B (hvol (E.A • REqIsGaloisTheory.normLeBoundedContinuousFunction F F.r)) (hvol (E.A • REqIsGaloisTheory.normLeBoundedContinuousFunction F 0))
  have hg := hSphereMembership E hE2Impl F
  set b := radius F.B with hcposInProof_3
  set rr : ℝ := (F.r : ℝ) with hchainInProof_6
  set d : ℝ := (Fintype.card E.w.D : ℝ) with hSubEqD
  have hb0Impl : 0 ≤ b := valueNonneg _
  have hb2 : b ^ 2 ≤ 2 * d * E.sc.T := F.powLeCard_19 (le_trans (by omega) hMap_3.1)
  have hr0 : 0 ≤ rr := Nat.cast_nonneg _
  have realInProof_42 : rr ≤ E.Z := le_trans (Nat.cast_le.2 F.r_le) F.realInProof_11
  have cardinalInProof_2 : d ≤ E.Z := by
    have h1 : (1 : ℝ) + Fintype.card E.w.D * 1 ≤ (1 + 1) ^ Fintype.card E.w.D :=
      one_add_mul_le_pow (by norm_num) _
    have hP : (2 : ℝ) ≤ (E.p.1.P : ℕ) := by exact_mod_cast le_trans (by norm_num) E.mBound
    have h2 : (2 : ℝ) ^ Fintype.card E.w.D ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D :=
      pow_le_pow_left₀ (by norm_num) hP _
    have h3 := E.pow_le
    norm_num at h1
    linarith
  have e1 : b ^ 2 * rr ^ 2 ≤ 2 * E.sc.T * E.Z ^ 3 := by
    have hr2Impl : rr ^ 2 ≤ E.Z ^ 2 := pow_le_pow_left₀ hr0 realInProof_42 2
    calc b ^ 2 * rr ^ 2 ≤ (2 * d * E.sc.T) * E.Z ^ 2 := mul_le_mul hb2 hr2Impl (sq_nonneg _) (by positivity)
      _ ≤ (2 * E.Z * E.sc.T) * E.Z ^ 2 := by gcongr
      _ = 2 * E.sc.T * E.Z ^ 3 := by ring
  have e2 : 32 * E.Z ^ (2 * k + 3) ≤ E.sc.T := by
    have h5 : (32 : ℝ) ≤ E.Z ^ 5 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hZBound_4 5
      norm_num at this ⊢
      linarith
    calc 32 * E.Z ^ (2 * k + 3) ≤ E.Z ^ 5 * E.Z ^ (2 * k + 3) := by gcongr
      _ = E.Z ^ (2 * k + 8) := by ring
      _ ≤ E.sc.T := updateInProof_20
  have e3Impl : (4 * b * rr * E.Z ^ k) ^ 2 ≤ E.sc.T ^ 2 := by
    calc (4 * b * rr * E.Z ^ k) ^ 2 = 16 * (b ^ 2 * rr ^ 2) * E.Z ^ (2 * k) := by ring
      _ ≤ 16 * (2 * E.sc.T * E.Z ^ 3) * E.Z ^ (2 * k) := by gcongr
      _ = E.sc.T * (32 * E.Z ^ (2 * k + 3)) := by ring
      _ ≤ E.sc.T * E.sc.T := by gcongr
      _ = E.sc.T ^ 2 := by ring
  have hkeyImpl : 4 * b * rr * E.Z ^ k ≤ E.sc.T := by
    have h0 : 0 ≤ 4 * b * rr * E.Z ^ k := by positivity
    nlinarith
  have hPowEqPowPos_16 : 0 < E.Z ^ k := pow_pos hZ0 k
  have h1 : 2 * b * (rr * (E.g.β / E.sc.T)) ≤ E.g.β * (E.Z ^ k)⁻¹ / 2 := by
    rw [show 2 * b * (rr * (E.g.β / E.sc.T)) = E.g.β * (2 * b * rr) / E.sc.T by ring, div_le_iff₀ hT0Impl]
    calc E.g.β * (2 * b * rr) = E.g.β * (E.Z ^ k)⁻¹ * (2 * b * rr * E.Z ^ k) := by field_simp
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ * (E.sc.T / 2) := by gcongr; linarith
      _ = E.g.β * (E.Z ^ k)⁻¹ / 2 * E.sc.T := by ring
  have h2 : E.g.β * (E.Z ^ (k + 1))⁻¹ ≤ E.g.β * (E.Z ^ k)⁻¹ / 2 := by
    rw [pow_succ, mul_inv]
    have hAlgebraicIndependentGt : E.Z⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ hZ0 (by norm_num)]; linarith
    calc E.g.β * ((E.Z ^ k)⁻¹ * E.Z⁻¹) ≤ E.g.β * ((E.Z ^ k)⁻¹ * (1 / 2)) := by gcongr
      _ = E.g.β * (E.Z ^ k)⁻¹ / 2 := by ring
  have hl := (abs_le.1 hlip).1
  have hbdImpl : 2 * b * dist (E.S.isUnitIffEval (E.A • REqIsGaloisTheory.normLeBoundedContinuousFunction F F.r)) (E.S.isUnitIffEval (E.A • REqIsGaloisTheory.normLeBoundedContinuousFunction F 0)) ≤
      2 * b * (rr * (E.g.β / E.sc.T)) := by gcongr
  have hg' : F.γ - E.g.β * (E.Z ^ (k + 1))⁻¹ ≤ E.S.b F.B (E.S.isUnitIffEval (E.A • REqIsGaloisTheory.normLeBoundedContinuousFunction F 0)) := hg
  linarith

end ArtinLSeries.LocalResolutionData

end
