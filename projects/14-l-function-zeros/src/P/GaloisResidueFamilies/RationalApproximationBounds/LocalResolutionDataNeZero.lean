module

public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.LogToNNReal
public import P.GaloisReductionEstimates.LocalResidueTowers.FinrankBoundGt
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.DistLePow
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.ExistsLocalResolutionDataNeZero
public import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity
public import P.GaloisPrimeEstimates.ScaleParameters.LtOfLtOfLePowPosLe
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.MatrixBound
public import P.GaloisPrimeEstimates.TelescopingSums.PowBound
public import P.GaloisPrimeEstimates.TelescopingSums.MatrixBound
public import P.RationalPointApproximation.StepIntegrals.IntegralIdentityEqBoundedDegree
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.InlBound
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.SumRangeSubAbsSubLeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.LocalImpl.ZeroEmodSubEmodTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem distBound_44 {K : Type} [Field K] {W : GaussianGeometry K} {ι : Type} (s : Finset ι) (u v : ι → W.M.F) :
    dist (boxSum s u) (boxSum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  have key : ∀ l : List ι, dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤
      (l.map fun i => dist (u i) (v i)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.foldr_cons, List.sum_cons]
      exact (distBound _ _ _ _).trans (add_le_add le_rfl ih)
  unfold boxSum
  rw [← Finset.sum_map_toList]
  exact key _

theorem depBound_14 {σ : ℕ → ℝ} {r : ℕ} (hσ : Antitone σ) (hr : ∀ j, r ≤ j → σ j = 0) :
    ∑ j ∈ Finset.range r, ((σ j - σ (j + 1)).toNNReal : ℝ) ≤ σ 0 := by
  have h1 : ∀ j ∈ Finset.range r, ((σ j - σ (j + 1)).toNNReal : ℝ) = σ j - σ (j + 1) := fun j _ =>
    Real.coe_toNNReal _ (sub_nonneg.2 (hσ (Nat.le_succ j)))
  have h2 : ∑ j ∈ Finset.range r, (σ j - σ (j + 1)) = σ 0 - σ r := Finset.sum_range_sub' σ r
  rw [Finset.sum_congr rfl h1, h2, hr r le_rfl]
  linarith

theorem icoLeSqrt (E : LocalResolutionData L) {σ : ℕ → ℝ} {r m q : ℕ} [NeZero q] {X : MixedSampleSpace → expIdentity E.w.D q} (hX : IsUniformLocal X)
    (hσ : Antitone σ) (hr : ∀ j, r ≤ j → σ j = 0) (hq : IntegralIdentityLogCondition E.w E.sc m q) :
    radius (E.icoInProof σ r X) ≤ σ 0 * Real.sqrt E.sc.T := by
  unfold LocalResolutionData.icoInProof
  refine (ZeroFreeHalfPlane.Field.QuantitativeImpl.SumMapToListSqrtMulTheory.spanLeCard_3 E.w _ _).trans ?_
  have h1 : ∀ j ∈ Finset.range r, radius ((σ j - σ (j + 1)).toNNReal • entropyFiltration E.w.W (E.finrankBound (j + 1) X)) ≤
      ((σ j - σ (j + 1)).toNNReal : ℝ) * Real.sqrt E.sc.T := by
    intro j _
    rw [ArithmeticProofFramework.RadialMetricAction.valuationIdentity_3]
    exact mul_le_mul_of_nonneg_left (ZeroFreeHalfPlane.Field.QuantitativeImpl.CardEqNatCardCardAutEqFinrankTheory.sqrtBound_7 E.w hX
      (fun x => expIdentity_2 (E.w.linearIndependentMemSubmodule 1) (E.P ^ (j + 1)) (lieLeNorm (E.w.linearIndependentMemSubmodule 1) x)) hq.2) (by positivity)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (depBound_14 hσ hr) (Real.sqrt_nonneg _)

theorem distLeMul_103 (E : LocalResolutionData L) {σ : ℕ → ℝ} {r q q' : ℕ} [NeZero q] [NeZero q'] {X : MixedSampleSpace → expIdentity E.w.D q}
    {X' : MixedSampleSpace → expIdentity E.w.D q'} (hX : IsUniformLocal X) (hX' : IsUniformLocal X') (hσ : Antitone σ) (hr : ∀ j, r ≤ j → σ j = 0)
    {x F : ℝ} (hx : eventProbability (fun o => E.w.submoduleInProof_5 1 X o ≠ E.w.submoduleInProof_5 1 X' o) ≤ x) (hx2 : x ≤ 1 / 2)
    (hF : (r : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) ≤ F) :
    dist (E.icoInProof σ r X) (E.icoInProof σ r X') ≤ σ 0 * (2 * binEntropyBound x F) := by
  unfold LocalResolutionData.icoInProof
  refine (distBound_44 _ _ _).trans ?_
  have h1 : ∀ j ∈ Finset.range r, dist ((σ j - σ (j + 1)).toNNReal • entropyFiltration E.w.W (E.finrankBound (j + 1) X))
      ((σ j - σ (j + 1)).toNNReal • entropyFiltration E.w.W (E.finrankBound (j + 1) X')) ≤
      ((σ j - σ (j + 1)).toNNReal : ℝ) * (2 * binEntropyBound x F) := by
    intro j hj
    haveI : NeZero (E.P ^ (j + 1)) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
    rw [ArithmeticProofFramework.RadialMetricAction.distIdentity]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hc : Real.log (Fintype.card (expIdentity E.w.D (E.P ^ (j + 1)))) ≤ F := by
      rw [E.w.cardIdentity_3]
      push_cast
      rw [Real.log_pow, Real.log_pow]
      push_cast
      have hj' : ((j : ℝ) + 1) ≤ r := by exact_mod_cast Finset.mem_range.1 hj
      have hl : 0 ≤ Real.log (E.P : ℝ) := Real.log_natCast_nonneg _
      have h3 := mul_le_mul_of_nonneg_right hj' (mul_nonneg (Nat.cast_nonneg (Fintype.card E.w.D)) hl)
      linarith
    refine distLeMul_3 E.w.W
      (hX.1.comp (fun x => expIdentity_2 (E.w.linearIndependentMemSubmodule 1) (E.P ^ (j + 1)) (lieLeNorm (E.w.linearIndependentMemSubmodule 1) x)))
      (hX'.1.comp (fun x => expIdentity_2 (E.w.linearIndependentMemSubmodule 1) (E.P ^ (j + 1)) (lieLeNorm (E.w.linearIndependentMemSubmodule 1) x))) ?_ hx2 hc
    refine le_trans (ZeroFreeHalfPlane.unfoldMeasureRealMonoLe (B := fun o => E.w.submoduleInProof_5 1 X o ≠ E.w.submoduleInProof_5 1 X' o) fun o h he => h ?_) hx
    show expIdentity_2 (E.w.linearIndependentMemSubmodule 1) (E.P ^ (j + 1)) (E.w.submoduleInProof_5 1 X o) = expIdentity_2 (E.w.linearIndependentMemSubmodule 1) (E.P ^ (j + 1)) (E.w.submoduleInProof_5 1 X' o)
    rw [he]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_mul]
  have h0 : 0 ≤ 2 * binEntropyBound x F := by unfold binEntropyBound; positivity
  exact mul_le_mul_of_nonneg_right (depBound_14 hσ hr) h0

theorem localResolutionDataNeZero_13 : ∀ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ (m r q q' : ℕ) [NeZero q] [NeZero q'] (a : MeasurableBddAboveCarrier L) (σ : ℕ → ℝ) (X : MixedSampleSpace → expIdentity E.w.D q)
      (X' : MixedSampleSpace → expIdentity E.w.D q'), E.MatrixPosCardBitsData m a q → E.MatrixPosCardBitsData m a q' → IsUniformLocal X → IsUniformLocal X' → (r : ℝ) ≤ E.Z →
      Antitone σ → (∀ j, σ j ≤ E.g.β * E.Z) → (∀ j, r ≤ j → σ j = 0) →
      eventProbability (fun o => E.w.submoduleInProof_5 1 X o ≠ E.w.submoduleInProof_5 1 X' o) ≤ (E.Υ : ℝ)⁻¹ →
      |E.S.b (E.ℛ.fractionRingAlgebraMap a q X) (E.S.isUnitIffEval (E.icoInProof σ r X)) - E.S.b (E.ℛ.fractionRingAlgebraMap a q' X') (E.S.isUnitIffEval (E.icoInProof σ r X'))| ≤
        E.g.β * (E.Z ^ (k + 1))⁻¹ := by
  intro k
  obtain ⟨c₀, hc₀⟩ := ArtinLSeries.ToExtSuffixConsTheory.existsLocalResolutionDataNeZero (L := L)
  refine ⟨max c₀ (k + 40), ?_⟩
  intro E hE m r q q' _ _ a σ X X' elimSym_2 hScEqHn hX hX' realInProof_42 hσ hRootDistinct hRevIdentity hpr
  have hc : k + 40 ≤ E.matrixInProof_11 := le_trans (le_max_right _ _) hE.1
  have hT : 100 ≤ E.sc.T := E.sc.tEqLeSelfPowLe
  have hT0Impl : 0 < E.sc.T := by linarith
  have coefficientNormInProof : 1 ≤ E.sc.T := by linarith
  have hZ1 : 1 ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hZ0 : 0 < E.Z := by linarith
  have hZT : E.Z ^ (k + 2) ≤ E.sc.T :=
    (pow_le_pow_right₀ hZ1 (by omega : k + 2 ≤ max c₀ (k + 40))).trans hE.2.1
  have hZLePow : E.Z ≤ E.sc.T := (le_self_pow₀ hZ1 (by omega : k + 2 ≠ 0)).trans hZT
  obtain ⟨⟨⟨he, hArithmeticActionMemSubmodule⟩, hW⟩, _⟩ := E.logBound
  obtain ⟨_, _, hPowBound_72, hLoBound_3, _⟩ := hW
  have hAddBound_15 : 1 ≤ E.g.β := (one_le_pow₀ coefficientNormInProof).trans hPowBound_72
  have filterInProof_54 : 0 < E.g.β := by linarith
  have hBaseIdentity_4 : 1 ≤ E.g.β * E.sc.T := by nlinarith
  have extInProof : E.g.β * E.sc.T ≤ (E.g.β * E.sc.T) ^ E.matrixInProof_11 := le_self_pow₀ hBaseIdentity_4 (by omega)
  have hU2Impl : E.sc.T ^ 40 ≤ (E.g.β * E.sc.T) ^ E.matrixInProof_11 :=
    (pow_le_pow_right₀ coefficientNormInProof (by omega : 40 ≤ E.matrixInProof_11)).trans (pow_le_pow_left₀ hT0Impl.le (by nlinarith) _)
  have hMatrixEqBy_32 : (E.g.β * E.sc.T) ^ E.matrixInProof_11 ≤ (E.Υ : ℝ) := by
    have h1 : (1 : ℝ) ≤ (E.g.β * E.sc.T) ^ E.matrixInProof_11 := one_le_pow₀ hBaseIdentity_4
    have h2 := E.hPowBound_9
    have h3 : (E.Υ : ℝ) = ((E.p.1.P : ℕ) : ℝ) ^ E.υ := by simp [LocalResolutionData.Υ, LocalResolutionData.P]
    have h4 : (E.g.β * E.sc.T) ^ E.matrixInProof_11 * (E.g.β * E.sc.T) ^ E.matrixInProof_11 ≤ E.sc.lo * E.sc.lo :=
      mul_le_mul hLoBound_3 hLoBound_3 (by positivity) (by linarith)
    rw [h3]
    nlinarith
  have hMulIdentity_490 : 2 * E.g.β ≤ (E.Υ : ℝ) := by nlinarith
  have hByIdentity_555 : (E.Υ : ℝ)⁻¹ ≤ E.sc.τ / 2 := by
    calc (E.Υ : ℝ)⁻¹ ≤ (2 * E.g.β)⁻¹ := inv_anti₀ (by positivity) hMulIdentity_490
      _ = E.g.β⁻¹ / 2 := by ring
      _ ≤ E.sc.τ / 2 := by linarith
  have hPowEqInvAnti_6 : (E.Υ : ℝ)⁻¹ ≤ (E.sc.T ^ 40)⁻¹ := inv_anti₀ (by positivity) (hU2Impl.trans hMatrixEqBy_32)
  have hLtOfLtOfLeIdentity_6 : (0 : ℝ) ≤ (E.Υ : ℝ)⁻¹ := by positivity
  have hPowEqPowLePowRight_11 : (E.Υ : ℝ)⁻¹ ≤ 1 / 2 := by
    have hOrderBound : (2 : ℝ) ≤ E.sc.T ^ 40 := by
      have := le_self_pow₀ coefficientNormInProof (by norm_num : 40 ≠ 0)
      linarith
    refine hPowEqInvAnti_6.trans ?_
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hOrderBound
  have algebraMapInProof_146 : 0 ≤ σ 0 := by
    have := hσ (Nat.zero_le r)
    rw [hRevIdentity r le_rfl] at this
    exact this
  have hMulIdentity_237 : σ 0 ≤ E.g.β * E.Z := hRootDistinct 0
  have initInProof_2 : lamInProof E.w E.sc E.matrixInProof_11 E.B m a := ⟨elimSym_2.1, elimSym_2.2.1, E.g, E.logBound, E.hMulLeB, elimSym_2.2.2.2.1⟩
  have hy : dist (E.ℛ.fractionRingAlgebraMap a q X) (E.ℛ.fractionRingAlgebraMap a q' X') ≤ E.sc.e * E.sc.T ^ 2 :=
    E.ℛ.distLePow_10 (by omega) initInProof_2 elimSym_2.2.2.2.2 hScEqHn.2.2.2.2 hX hX' (hpr.trans hByIdentity_555)
  have hy2 : dist (E.ℛ.fractionRingAlgebraMap a q X) (E.ℛ.fractionRingAlgebraMap a q' X') ≤ (E.sc.T ^ E.matrixInProof_11)⁻¹ * E.sc.T ^ 2 :=
    hy.trans (mul_le_mul_of_nonneg_right he (by positivity))
  obtain ⟨z', hMonoLeMaxLeft_2, hMonoLeMaxLeft_4⟩ := hc₀ E (hE.mono (le_max_left _ _)) m q' a X' hScEqHn hX'
  have hSqrtIdentity_15 : radius z' ≤ Real.sqrt E.sc.T :=
    ExpectSumCommExpectConstTheory.rBound_6 E.w.W.mass (Real.sqrt_nonneg _) hMonoLeMaxLeft_2
  have hsq : Real.sqrt E.sc.T ≤ E.sc.T := by
    calc Real.sqrt E.sc.T ≤ Real.sqrt (E.sc.T ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = E.sc.T := Real.sqrt_sq hT0Impl.le
  have hByIdentity_29 : (E.sc.T ^ 3)⁻¹ ≤ E.sc.T := by
    have : (1 : ℝ) ≤ E.sc.T ^ 3 := one_le_pow₀ coefficientNormInProof
    calc (E.sc.T ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
      _ ≤ E.sc.T := coefficientNormInProof
  have hPowLePowIffLeftIdentity : radius (E.ℛ.fractionRingAlgebraMap a q' X') ≤ 2 * E.sc.T := by
    have h1 : radius (E.ℛ.fractionRingAlgebraMap a q' X') ≤ dist (E.ℛ.fractionRingAlgebraMap a q' X') z' + radius z' := by
      show dist _ 0 ≤ dist _ z' + dist z' 0
      exact dist_triangle _ _ _
    linarith
  have hn0Impl : E.S.surjectiveIffValuation.integralIdentity (E.S.isUnitIffEval (E.icoInProof σ r X)) = 0 := ZeroFreeHalfPlane.Field.QuantitativeImpl.LeTopExfalsoTheory.integralIdentityEqZero_2 E.S.surjectiveIffValuation _
  have hCoeffNeMapZero : E.S.surjectiveIffValuation.integralIdentity (E.S.isUnitIffEval (E.icoInProof σ r X')) = 0 := ZeroFreeHalfPlane.Field.QuantitativeImpl.LeTopExfalsoTheory.integralIdentityEqZero_2 E.S.surjectiveIffValuation _
  have hL := E.S.surjectiveIffValuation.distSubSelf (E.ℛ.fractionRingAlgebraMap a q X) (E.ℛ.fractionRingAlgebraMap a q' X') hn0Impl
  have hR := E.S.surjectiveIffValuation.distH0 (E.ℛ.fractionRingAlgebraMap a q' X') hn0Impl hCoeffNeMapZero
  have hsMem : dist (E.S.isUnitIffEval (E.icoInProof σ r X)) L2Point.o ≤ E.g.β * E.Z * E.sc.T := by
    refine le_trans (le_of_eq (E.S.surjectiveIffValuation.distIdentity_5 _)) ?_
    refine (L2Filtration.rBound_2 E.S.surjectiveIffValuation.totalRank_eq_one _).trans ((icoLeSqrt E hX hσ hRevIdentity elimSym_2.2.2.2.2).trans ?_)
    exact mul_le_mul hMulIdentity_237 hsq (Real.sqrt_nonneg _) (by positivity)
  have hLogLeS : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ E.Z := by
    have hP0 : (0 : ℝ) < (E.P : ℝ) := by exact_mod_cast E.p.1.P.prop.pos
    rw [← Real.log_pow]
    calc Real.log ((E.P : ℝ) ^ Fintype.card E.w.D) ≤ Real.log E.Z := Real.log_le_log (by positivity) E.pow_le
      _ ≤ E.Z - 1 := Real.log_le_sub_one_of_pos hZ0
      _ ≤ E.Z := by linarith
  have hLogNonneg : 0 ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  have hF : (r : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) ≤ E.sc.T ^ 20 := by
    calc (r : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) ≤ E.Z * E.Z :=
          mul_le_mul realInProof_42 hLogLeS hLogNonneg hZ0.le
      _ ≤ E.sc.T * E.sc.T := mul_le_mul hZLePow hZLePow hZ0.le hT0Impl.le
      _ = E.sc.T ^ 2 := by ring
      _ ≤ E.sc.T ^ 20 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
  have hf := ZeroFreeHalfPlane.Field.QuantitativeImpl.AbsLeOfSqLeSqScTheory.powBoundInProof_178 hT hLtOfLtOfLeIdentity_6 hPowEqInvAnti_6
  have hdn : dist (E.S.isUnitIffEval (E.icoInProof σ r X)) (E.S.isUnitIffEval (E.icoInProof σ r X')) ≤ E.g.β * E.Z * (4 * (E.sc.T ^ 10)⁻¹) := by
    refine (ZeroFreeHalfPlane.Field.QuantitativeImpl.LeTopExfalsoTheory.distBound_26 E.S.surjectiveIffValuation _ _).trans
      ((distLeMul_103 E hX hX' hσ hRevIdentity hpr hPowEqPowLePowRight_11 hF).trans ?_)
    have h0 : 0 ≤ 2 * binEntropyBound (E.Υ : ℝ)⁻¹ (E.sc.T ^ 20) := by unfold binEntropyBound; positivity
    calc σ 0 * (2 * binEntropyBound (E.Υ : ℝ)⁻¹ (E.sc.T ^ 20)) ≤ (E.g.β * E.Z) * (2 * (2 * (E.sc.T ^ 10)⁻¹)) :=
          mul_le_mul hMulIdentity_237 (by linarith) h0 (by positivity)
      _ = E.g.β * E.Z * (4 * (E.sc.T ^ 10)⁻¹) := by ring
  have hA0Impl : 0 < E.Z ^ (k + 1) := by positivity
  have hZord : E.Z * E.Z ^ (k + 1) ≤ E.sc.T := by
    have : E.Z * E.Z ^ (k + 1) = E.Z ^ (k + 2) := by ring
    rw [this]
    exact hZT
  have hcoordEach_2 : 4 * E.sc.T ^ 3 * (E.Z * E.Z ^ (k + 1)) ≤ E.sc.T ^ E.matrixInProof_11 := by
    have h5 : E.sc.T ^ 5 ≤ E.sc.T ^ E.matrixInProof_11 := pow_le_pow_right₀ coefficientNormInProof (by omega)
    have h6Impl : 4 * E.sc.T ^ 3 * (E.Z * E.Z ^ (k + 1)) ≤ 4 * E.sc.T ^ 3 * E.sc.T :=
      mul_le_mul_of_nonneg_left hZord (by positivity)
    calc 4 * E.sc.T ^ 3 * (E.Z * E.Z ^ (k + 1)) ≤ 4 * E.sc.T ^ 3 * E.sc.T := h6Impl
      _ = E.sc.T ^ 4 * 4 := by ring
      _ ≤ E.sc.T ^ 4 * E.sc.T := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = E.sc.T ^ 5 := by ring
      _ ≤ E.sc.T ^ E.matrixInProof_11 := h5
  have hExpBound_10 : 32 * E.sc.T * (E.Z * E.Z ^ (k + 1)) ≤ E.sc.T ^ 10 := by
    have h8Impl : E.sc.T ≤ E.sc.T ^ 8 := le_self_pow₀ coefficientNormInProof (by norm_num)
    have h6Impl : 32 * E.sc.T * (E.Z * E.Z ^ (k + 1)) ≤ 32 * E.sc.T * E.sc.T :=
      mul_le_mul_of_nonneg_left hZord (by positivity)
    calc 32 * E.sc.T * (E.Z * E.Z ^ (k + 1)) ≤ 32 * E.sc.T * E.sc.T := h6Impl
      _ = E.sc.T ^ 2 * 32 := by ring
      _ ≤ E.sc.T ^ 2 * E.sc.T ^ 8 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = E.sc.T ^ 10 := by ring
  have key1Impl : 2 * dist (E.ℛ.fractionRingAlgebraMap a q X) (E.ℛ.fractionRingAlgebraMap a q' X') * dist (E.S.isUnitIffEval (E.icoInProof σ r X)) L2Point.o ≤
      E.g.β * (E.Z ^ (k + 1))⁻¹ / 2 := by
    calc 2 * dist (E.ℛ.fractionRingAlgebraMap a q X) (E.ℛ.fractionRingAlgebraMap a q' X') * dist (E.S.isUnitIffEval (E.icoInProof σ r X)) L2Point.o
        ≤ 2 * ((E.sc.T ^ E.matrixInProof_11)⁻¹ * E.sc.T ^ 2) * (E.g.β * E.Z * E.sc.T) := by
          gcongr
      _ = (2 * E.sc.T ^ 3 * E.Z * E.g.β) * (E.sc.T ^ E.matrixInProof_11)⁻¹ := by ring
      _ ≤ (2 * E.sc.T ^ 3 * E.Z * E.g.β) * (4 * E.sc.T ^ 3 * (E.Z * E.Z ^ (k + 1)))⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hcoordEach_2) (by positivity)
      _ = E.g.β * (E.Z ^ (k + 1))⁻¹ / 2 := by field_simp; ring
  have key2Impl : 2 * radius (E.ℛ.fractionRingAlgebraMap a q' X') * dist (E.S.isUnitIffEval (E.icoInProof σ r X)) (E.S.isUnitIffEval (E.icoInProof σ r X')) ≤
      E.g.β * (E.Z ^ (k + 1))⁻¹ / 2 := by
    calc 2 * radius (E.ℛ.fractionRingAlgebraMap a q' X') * dist (E.S.isUnitIffEval (E.icoInProof σ r X)) (E.S.isUnitIffEval (E.icoInProof σ r X'))
        ≤ 2 * (2 * E.sc.T) * (E.g.β * E.Z * (4 * (E.sc.T ^ 10)⁻¹)) := by
          gcongr
      _ = (16 * E.sc.T * E.Z * E.g.β) * (E.sc.T ^ 10)⁻¹ := by ring
      _ ≤ (16 * E.sc.T * E.Z * E.g.β) * (32 * E.sc.T * (E.Z * E.Z ^ (k + 1)))⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hExpBound_10) (by positivity)
      _ = E.g.β * (E.Z ^ (k + 1))⁻¹ / 2 := by field_simp; ring
  calc |E.S.b (E.ℛ.fractionRingAlgebraMap a q X) (E.S.isUnitIffEval (E.icoInProof σ r X)) - E.S.b (E.ℛ.fractionRingAlgebraMap a q' X') (E.S.isUnitIffEval (E.icoInProof σ r X'))|
      ≤ |E.S.b (E.ℛ.fractionRingAlgebraMap a q X) (E.S.isUnitIffEval (E.icoInProof σ r X)) - E.S.b (E.ℛ.fractionRingAlgebraMap a q' X') (E.S.isUnitIffEval (E.icoInProof σ r X))| +
        |E.S.b (E.ℛ.fractionRingAlgebraMap a q' X') (E.S.isUnitIffEval (E.icoInProof σ r X)) - E.S.b (E.ℛ.fractionRingAlgebraMap a q' X') (E.S.isUnitIffEval (E.icoInProof σ r X'))| :=
        abs_sub_le _ _ _
    _ ≤ 2 * dist (E.ℛ.fractionRingAlgebraMap a q X) (E.ℛ.fractionRingAlgebraMap a q' X') * dist (E.S.isUnitIffEval (E.icoInProof σ r X)) L2Point.o +
        2 * radius (E.ℛ.fractionRingAlgebraMap a q' X') * dist (E.S.isUnitIffEval (E.icoInProof σ r X)) (E.S.isUnitIffEval (E.icoInProof σ r X')) := add_le_add hL hR
    _ ≤ E.g.β * (E.Z ^ (k + 1))⁻¹ / 2 + E.g.β * (E.Z ^ (k + 1))⁻¹ / 2 := add_le_add key1Impl key2Impl
    _ = E.g.β * (E.Z ^ (k + 1))⁻¹ := by ring

end ArtinLSeries.LocalResolutionData.SumRangeSubAbsSubLeTheory

end
