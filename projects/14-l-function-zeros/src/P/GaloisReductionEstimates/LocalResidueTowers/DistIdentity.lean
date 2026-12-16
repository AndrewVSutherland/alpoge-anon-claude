module

public import P.GaloisReductionEstimates.LocalResidueTowers.TopLeToNNReal
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.PowEqLog
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MatrixLePow
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.MatrixBound
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.SqrtBound
public import P.ResidueGeometry.ResidueFamilies.CompletionIdentity
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
public import P.Framework.GaussianModels.StepRankIntegrals.GeometryPlace
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.IsGaloisLtOfLtOfLeTheory.EvalAddMonoidHomProdMapTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem distIdentity_78 : ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.LocalLogConditionRLeTopLeData,
    F.B.firstMoment = 0 ∧ radius F.B ≤ E.Z ∧ (entropyFiltration E.w.W F.X.V).firstMoment = 0 ∧ radius (entropyFiltration E.w.W F.X.V) ≤ E.Z ^ 3 ∧
      dist (E.S.isUnitIffEval F.univErase_2) L2Point.o ≤ E.g.β * E.Z ^ 6 ∧ -(E.sc.e * E.sc.T ^ 2) ≤ conePairing F.B (entropyFiltration E.w.W F.X.V) := by
  obtain ⟨c₀, hc₀⟩ := powBoundInProof_44 (L := L)
  refine ⟨max c₀ 3, fun E hE F => ?_⟩
  have distInProof_12 : E.SubringLamCondition c₀ := hE.mono (le_max_left _ _)
  have hcR : 3 ≤ E.matrixInProof_11 := (le_max_right _ _).trans hE.1
  have hZImpl := E.hZBound
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) hZImpl
  have hZ0 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos hZ1
  have hZT : E.Z ^ 3 ≤ E.sc.T := (pow_le_pow_right₀ hZ1 (le_max_right c₀ 3)).trans hE.2.1
  have filterInProof_54 : 0 < E.g.β := E.g.hValuePos
  have sq_le : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → x ^ 2 ≤ y ^ 2 → x ≤ y := fun hx hy h => by
    have := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq hx, Real.sqrt_sq hy] at this
  have hNNRealEqBy : ∀ n : ℕ, √(E.Z ^ (2 * n)) = E.Z ^ n := fun n => by
    rw [pow_mul', Real.sqrt_sq (pow_nonneg hZ0.le n)]
  have hByIdentity_52 : IsUniformLocal (pairVariables F.X.submoduleExpIdentity_2 F.X.V) := by
    let f : expIdentity E.w.D F.S.Ω × expIdentity E.w.D F.S.cardOnePoint × ((j : Fin F.S.r) → expIdentity E.w.D (F.S.N (j + 1))) ×
        (Fin F.S.r → expIdentity E.w.D F.S.ForAllDataFrameCondition) →+ expIdentity E.w.D F.S.Ω × expIdentity E.w.D F.S.cardOnePoint :=
      (AddMonoidHom.id _).prodMap (AddMonoidHom.fst _ _)
    have hf : Function.Surjective f := by
      rintro ⟨x, v⟩
      exact ⟨(x, v, 0, 0), rfl⟩
    exact IsUniformLocal.comp F.X.valuationIdentity_2 (cardEqFintypeCardCardSubtype f hf)
  have hPrimrecSuccEqZero_3 : IsUniformLocal F.X.submoduleExpIdentity_2 := (indepIff.mp hByIdentity_52).1
  have hV : IsUniformLocal F.X.V := (indepIff.mp hByIdentity_52).2.1
  have hClosedBallMembership : IsUniformLocal (F.X.X 0) := by
    have h := F.X.matrixZModZModGt 0 (Nat.zero_le _)
    let g : ((i : Fin 0) → expIdentity E.w.D (F.S.N i)) ×
        ((i : Fin (F.S.r + 1 - 0)) → expIdentity E.w.D (F.S.N (0 + (i : ℕ)))) × (Fin F.S.r → expIdentity E.w.D F.S.ForAllDataFrameCondition) →+
        expIdentity E.w.D (F.S.N 0) :=
      (Pi.evalAddMonoidHom (fun i : Fin (F.S.r + 1 - 0) => expIdentity E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩).comp
        ((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _))
    have hg : Function.Surjective g := fun y =>
      ⟨(0, Pi.single (M := fun i : Fin (F.S.r + 1 - 0) => expIdentity E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩ y, 0),
        by
          show Pi.single (M := fun i : Fin (F.S.r + 1 - 0) => expIdentity E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩ y ⟨0, by omega⟩ = y
          exact Pi.single_eq_same _ _⟩
    exact IsUniformLocal.comp h (cardEqFintypeCardCardSubtype g hg)
  have hmem : (F.B, F.B) ∈ neZeroSubmodule E.ℛ E.g :=
    ⟨F.m, F.S.N 0, inferInstance, _, _, F.X.X 0, F.topBound_2.1, F.topBound_2.2.1, F.topBound_2.2.2.2.1,
      F.topBound_2.2.2.2.1, F.topBound_2.2.2.2.2, hClosedBallMembership, rfl⟩
  have hMatrixBound_2 : F.B.firstMoment = 0 := (E.indep.size _ _ hmem).1.1
  have hNatDegreeLeN_3 : radius F.B ≤ E.Z :=
    sq_le (valueNonneg _) hZ0.le (hc₀ E distInProof_12 F.m (F.S.N 0) (E.coneAckMembershipNe F.v) (F.X.X 0) F.topBound_2 hClosedBallMembership)
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast le_trans (by norm_num) E.mBound
  have polynomialInProof_117 : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos (by linarith) _) E.pow_le
  have hCardEqBy_3 : Real.log E.Z ≤ E.Z - 1 := Real.log_le_sub_one_of_pos hZ0
  have hLogEqLogNonneg_52 : 0 ≤ Real.log E.Z := Real.log_nonneg hZ1
  have hNV : (F.S.cardOnePoint : ℝ) ≤ (E.top : ℝ) := by
    have h1 : F.S.cardOnePoint ≤ F.S.N 0 := by
      rw [LocalImpl.ZeroEmodSubEmodTheory.LogCondition_3.mulIdentity_95]
      exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne _))
    have h2 : F.S.N 0 ≤ E.top :=
      le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _))) F.top_le
    exact_mod_cast h1.trans h2
  have hCardEqBy_86 : (Fintype.card E.w.D : ℝ) * Real.log F.S.cardOnePoint ≤ E.Z ^ 6 := by
    have hPosOfNeZeroIdentity_10 : (0 : ℝ) < F.S.cardOnePoint := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have htop : Real.log (E.top : ℝ) = (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log (E.P : ℝ) := by
      rw [LocalResolutionData.top, Nat.cast_pow, Real.log_pow]
    have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hl : Real.log F.S.cardOnePoint ≤ Real.log (E.top : ℝ) := Real.log_le_log hPosOfNeZeroIdentity_10 hNV
    have hD0 : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
    have hValueNonneg_30 : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg hP1
    calc (Fintype.card E.w.D : ℝ) * Real.log F.S.cardOnePoint
        ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ) := mul_le_mul_of_nonneg_left hl hD0
      _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by rw [htop]; ring
      _ ≤ (E.Z ^ 5 + 1) * Real.log E.Z :=
          mul_le_mul hceil polynomialInProof_117 (mul_nonneg hD0 hValueNonneg_30) (by positivity)
      _ ≤ (E.Z ^ 5 + 1) * (E.Z - 1) := mul_le_mul_of_nonneg_left hCardEqBy_3 (by positivity)
      _ ≤ E.Z ^ 6 := by
          have h5 : E.Z ≤ E.Z ^ 5 := le_self_pow₀ hZ1 (by norm_num)
          have e : (E.Z ^ 5 + 1) * (E.Z - 1) = E.Z ^ 6 - E.Z ^ 5 + E.Z - 1 := by ring
          rw [e]; linarith
  have hMonotoneEqMono : (entropyFiltration E.w.W F.X.V).firstMoment = 0 := (E.w.W.normIdentity (setoidKer hV.1)).1
  have hVn : radius (entropyFiltration E.w.W F.X.V) ≤ E.Z ^ 3 := by
    have h : radius (entropyFiltration E.w.W F.X.V) ≤ √(E.Z ^ (2 * 3)) := ZeroFreeHalfPlane.Field.QuantitativeImpl.CardEqNatCardCardAutEqFinrankTheory.sqrtBound_7 E.w hV id hCardEqBy_86
    rwa [hNNRealEqBy] at h
  have extInProof_22 : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h1 : Fintype.card E.w.D < 2 ^ Fintype.card E.w.D := Nat.lt_two_pow_self
    have h2 : (2 : ℝ) ^ Fintype.card E.w.D ≤ (E.P : ℝ) ^ Fintype.card E.w.D :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast le_trans (by norm_num) E.mBound) _
    have h3 : (Fintype.card E.w.D : ℝ) ≤ (2 : ℝ) ^ Fintype.card E.w.D := by exact_mod_cast h1.le
    exact h3.trans (h2.trans E.pow_le)
  have hCardEqBy_102 : (Fintype.card E.w.D : ℝ) * Real.log F.S.Ω ≤ E.Z ^ (2 * 2) := by
    have hOneBound_33 : (1 : ℝ) ≤ F.S.Ω := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    have hOneLeIffNeZeroIdentity : (1 : ℝ) ≤ (E.Υ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    have hExpEqLeTrans_2 : (F.S.Ω : ℝ) ≤ 2 * Real.exp (E.Z ^ 2) := le_trans (le_mul_of_one_le_right (by linarith) hOneLeIffNeZeroIdentity) F.hMulLeExp_2
    have differentiableOnEqExp : Real.log F.S.Ω ≤ E.Z ^ 2 + 1 := by
      have h := Real.log_le_log (by linarith) hExpEqLeTrans_2
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h
      have h2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
      linarith
    have hAlgebraMapNeZero : 0 ≤ Real.log F.S.Ω := Real.log_nonneg hOneBound_33
    calc (Fintype.card E.w.D : ℝ) * Real.log F.S.Ω ≤ E.Z * (E.Z ^ 2 + 1) :=
          mul_le_mul extInProof_22 differentiableOnEqExp hAlgebraMapNeZero hZ0.le
      _ ≤ E.Z ^ (2 * 2) := by
          have h3 : E.Z ≤ E.Z ^ 3 := le_self_pow₀ hZ1 (by norm_num)
          have e : E.Z ^ (2 * 2) = E.Z * E.Z ^ 3 := by ring
          have e2 : E.Z * (E.Z ^ 2 + 1) = E.Z ^ 3 + E.Z := by ring
          rw [e, e2]
          nlinarith [mul_le_mul_of_nonneg_right hZImpl (pow_nonneg hZ0.le 3)]
  have logHeightInProof_10 : ∀ j, radius (entropyFiltration E.w.W (E.finrankBound (j + 1) F.X.submoduleExpIdentity_2)) ≤ E.Z ^ 2 := fun j => by
    have h : radius (entropyFiltration E.w.W (E.finrankBound (j + 1) F.X.submoduleExpIdentity_2)) ≤ √(E.Z ^ (2 * 2)) :=
      ZeroFreeHalfPlane.Field.QuantitativeImpl.CardEqNatCardCardAutEqFinrankTheory.sqrtBound_7 E.w hPrimrecSuccEqZero_3
        (fun x => expIdentity_2 (E.w.linearIndependentMemSubmodule 1) (E.P ^ (j + 1)) (lieLeNorm (E.w.linearIndependentMemSubmodule 1) x)) hCardEqBy_102
    rwa [hNNRealEqBy] at h
  have algebraMapInProof_146 : 0 ≤ F.σ 0 := by
    have h := F.antitoneInProof (Nat.zero_le F.r)
    rw [F.hEqInProof_4 F.r le_rfl] at h
    exact h
  have hPi : radius (E.icoInProof F.σ F.r F.X.submoduleExpIdentity_2) ≤ F.σ 0 * E.Z ^ 2 := by
    unfold LocalResolutionData.icoInProof
    refine (ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.CardCoeSetEqSumMapToListTheory.spanLeSum _ _).trans ?_
    have hsum : ∑ j ∈ Finset.range F.r, (F.σ j - F.σ (j + 1)) = F.σ 0 := by
      rw [Finset.sum_range_sub' F.σ F.r, F.hEqInProof_4 F.r le_rfl, sub_zero]
    calc ∑ j ∈ Finset.range F.r, radius ((F.σ j - F.σ (j + 1)).toNNReal • entropyFiltration E.w.W (E.finrankBound (j + 1) F.X.submoduleExpIdentity_2))
        ≤ ∑ j ∈ Finset.range F.r, (F.σ j - F.σ (j + 1)) * E.Z ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hdj : 0 ≤ F.σ j - F.σ (j + 1) := sub_nonneg.mpr (F.antitoneInProof (Nat.le_succ j))
          rw [RadialMetricAction.valuationIdentity_3, Real.coe_toNNReal _ hdj]
          exact mul_le_mul_of_nonneg_left (logHeightInProof_10 j) hdj
      _ = F.σ 0 * E.Z ^ 2 := by rw [← Finset.sum_mul, hsum]
  have hNodeBound : radius F.univErase_2 ≤ E.g.β * E.Z ^ 6 := by
    have h1 : radius F.univErase_2 ≤ radius (E.icoInProof F.σ F.r F.X.submoduleExpIdentity_2) + radius ((F.σ 0).toNNReal • entropyFiltration E.w.W F.X.V) :=
      ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData.spanLeCard (E.icoInProof F.σ F.r F.X.submoduleExpIdentity_2) ((F.σ 0).toNNReal • entropyFiltration E.w.W F.X.V)
    rw [RadialMetricAction.valuationIdentity_3, Real.coe_toNNReal _ algebraMapInProof_146] at h1
    have hRootDistinct := F.hMulBound 0
    have hSubringEqMulLeMulOfNonnegLeft : E.Z ^ 2 ≤ E.Z ^ 3 := pow_le_pow_right₀ hZ1 (by norm_num)
    have h2 : F.σ 0 * E.Z ^ 2 + F.σ 0 * E.Z ^ 3 ≤ 2 * (E.g.β * E.Z) * E.Z ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_left hSubringEqMulLeMulOfNonnegLeft algebraMapInProof_146, mul_le_mul_of_nonneg_right hRootDistinct (pow_nonneg hZ0.le 3)]
    have h3 : 2 * (E.g.β * E.Z) * E.Z ^ 3 ≤ E.g.β * E.Z ^ 6 := by
      have e : 2 * (E.g.β * E.Z) * E.Z ^ 3 = E.g.β * (2 * E.Z ^ 4) := by ring
      have e6 : E.Z ^ 6 = E.Z ^ 4 * E.Z ^ 2 := by ring
      rw [e, e6]
      apply mul_le_mul_of_nonneg_left _ filterInProof_54.le
      nlinarith [pow_pos hZ0 4]
    linarith [mul_le_mul_of_nonneg_left hVn algebraMapInProof_146]
  have hno : dist (E.S.surjectiveIffValuation.isUnitIffEval F.univErase_2) L2Point.o ≤ radius F.univErase_2 := by
    have h1 := (E.S.surjectiveIffValuation.integralIdentityIdentity F.univErase_2 0).1
    rw [E.S.surjectiveIffValuation.integralIdentityEq] at h1
    exact h1.trans (L2Filtration.distBound_2 E.S.surjectiveIffValuation.totalRank_eq_one _ _)
  have hPowEqBy_281 : E.Z ^ 6 ≤ E.sc.T ^ 2 := by
    have e : E.Z ^ 6 = (E.Z ^ 3) ^ 2 := by ring
    rw [e]; exact pow_le_pow_left₀ (pow_nonneg hZ0.le 3) hZT 2
  have hHV : H F.X.V ≤ E.sc.T ^ 2 := by
    rw [hV.H, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    linarith
  have hc1 : 1 ≤ E.matrixInProof_11 := le_trans (by omega) hcR
  have initInProof_2 : ArtinLSeries.lamInProof E.w E.sc E.matrixInProof_11 E.B F.m (E.coneAckMembershipNe F.v) :=
    ⟨F.topBound_2.1, F.topBound_2.2.1, E.g, E.logBound, E.hMulLeB, F.topBound_2.2.2.2.1⟩
  have hip : -(E.sc.e * E.sc.T ^ 2) ≤ conePairing F.B (entropyFiltration E.w.W F.X.V) :=
    ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.mulLeMatrix E.ℛ hc1 initInProof_2 F.topBound_2.2.2.2.2 hClosedBallMembership hV.1 hHV
  exact ⟨hMatrixBound_2, hNatDegreeLeN_3, hMonotoneEqMono, hVn, hno.trans hNodeBound, hip⟩

end ArtinLSeries.LocalResolutionData.IsGaloisLtOfLtOfLeTheory.EvalAddMonoidHomProdMapTheory

end
