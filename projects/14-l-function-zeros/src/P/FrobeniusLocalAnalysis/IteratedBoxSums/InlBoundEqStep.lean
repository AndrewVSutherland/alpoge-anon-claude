module

public import P.FrobeniusLocalAnalysis.IteratedBoxSums.ToNNRealUniv
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.DistLePow
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.DistLeCard
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.PowEqLog
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MatrixLePow
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.LogPos
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.CardLeExp
public import P.LocalDegreesAtPrimes.WordMatrices.IocGrpOver
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.Reindex
public import P.GaloisGeometryBaseChange.ResidueStepBounds.ToExt
public import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity
public import P.GaloisReductionEstimates.CoordinateRenamings.Matrix

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.REqIsGaloisTheory_2
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ResNeZeroTheory

variable {E : LocalResolutionData L}

theorem submoduleMatrix_45 {Γ Δ : Type} {Y : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (h : IsDeterminedBy Y Z) {y : E.w.W.M.F} (hy : IsFixedByStabilizer Y y) :
    IsFixedByStabilizer Z y := by
  intro g hg
  apply hy g
  funext ω
  exact h _ _ (congrFun hg ω)

theorem xLeY_7 {x y : ℝ} (hx : 0 ≤ x) (h : x ^ 2 ≤ y) (hy : 1 ≤ y) : x ≤ y := by
  by_contra hc
  push_neg at hc
  have h1 : 1 < x := lt_of_le_of_lt hy hc
  nlinarith

theorem spanLeCard (x y : E.w.W.M.F) : radius (x ⊞₂ y) ≤ radius x + radius y := by
  have h := distBound x y (0 : E.w.W.M.F) 0
  have h0 : (0 : E.w.W.M.F) ⊞₂ 0 = 0 := by simp
  rw [h0] at h
  exact h

theorem subLeDist_20 (E : LocalResolutionData L) (y x x' : E.w.W.M.F) :
    E.S.b y (E.S.isUnitIffEval x) - 2 * radius y * dist x.shiftByNegFirstMoment x'.shiftByNegFirstMoment ≤ E.S.b y (E.S.isUnitIffEval x') := by
  have h0 : E.S.surjectiveIffValuation.integralIdentity (E.S.surjectiveIffValuation.isUnitIffEval x) = 0 := (E.S.surjectiveIffValuation.integralIdentityIdentity x x).2.1
  have h0Impl : E.S.surjectiveIffValuation.integralIdentity (E.S.surjectiveIffValuation.isUnitIffEval x') = 0 := (E.S.surjectiveIffValuation.integralIdentityIdentity x' x').2.1
  have hd : dist (E.S.surjectiveIffValuation.isUnitIffEval x) (E.S.surjectiveIffValuation.isUnitIffEval x') ≤ dist x.shiftByNegFirstMoment x'.shiftByNegFirstMoment := (E.S.surjectiveIffValuation.integralIdentityIdentity x x').1
  have hl := E.S.surjectiveIffValuation.distH0 y h0 h0Impl
  have hy : 0 ≤ radius y := dist_nonneg
  have : 2 * radius y * dist (E.S.surjectiveIffValuation.isUnitIffEval x) (E.S.surjectiveIffValuation.isUnitIffEval x') ≤ 2 * radius y * dist x.shiftByNegFirstMoment x'.shiftByNegFirstMoment :=
    mul_le_mul_of_nonneg_left hd (by positivity)
  have := (abs_le.mp hl).2
  show E.S.surjectiveIffValuation.b y (E.S.surjectiveIffValuation.isUnitIffEval x) - _ ≤ E.S.surjectiveIffValuation.b y (E.S.surjectiveIffValuation.isUnitIffEval x')
  linarith

theorem redDataEq_2 (F : E.LocalLogConditionRLeTopLeData) (j : Fin F.S.r) (ω : MixedSampleSpace) :
    F.X.X' j ω = Zd F j ω + LocalImpl.ZeroEmodSubEmodTheory.expIdentity_12 (F.S.N j) (F.X.U ω j) := by
  unfold Zd
  exact (sub_add_cancel _ _).symm

theorem zeroLeComputableGt (F : E.LocalLogConditionRLeTopLeData) : IsUniformLocal (F.X.X 0) := by
  have h := F.X.matrixZModZModGt 0 (Nat.zero_le _)
  have h1 := IsUniformLocal.computableGt (IsUniformLocal.snd h)
  exact (iffCardSubmoduleIndep.1 h1).1 ⟨0, by omega⟩

theorem computableGtLeRflGt_2 (F : E.LocalLogConditionRLeTopLeData) : IsUniformLocal fun ω (j : Fin F.S.r) => F.X.X' j ω :=
  IsUniformLocal.computableGt (F.X.matrixZModZModGt F.S.r le_rfl)

theorem lamSubmoduleInd (F : E.LocalLogConditionRLeTopLeData) : IsUniformLocal fun ω (j : Fin F.S.r) => (Zd F j ω, F.X.U ω j) := by
  have h := F.X.matrixZModZModGt F.S.r le_rfl
  let e : ((i : Fin F.S.r) → expIdentity E.w.D (F.S.N i)) ×
      ((i : Fin (F.S.r + 1 - F.S.r)) → expIdentity E.w.D (F.S.N (F.S.r + (i : ℕ)))) × (Fin F.S.r → expIdentity E.w.D F.S.ForAllDataFrameCondition) ≃
      ((j : Fin F.S.r) → expIdentity E.w.D (F.S.N j) × expIdentity E.w.D F.S.ForAllDataFrameCondition) ×
        ((i : Fin (F.S.r + 1 - F.S.r)) → expIdentity E.w.D (F.S.N (F.S.r + (i : ℕ)))) :=
    { toFun := fun p => (fun j => (p.1 j - LocalImpl.ZeroEmodSubEmodTheory.expIdentity_12 (F.S.N j) (p.2.2 j), p.2.2 j), p.2.1)
      invFun := fun q => (fun j => (q.1 j).1 + LocalImpl.ZeroEmodSubEmodTheory.expIdentity_12 (F.S.N j) (q.1 j).2, q.2,
        fun j => (q.1 j).2)
      left_inv := fun p => by
        obtain ⟨a, b, c⟩ := p
        simp only [sub_add_cancel]
      right_inv := fun q => by
        obtain ⟨a, b⟩ := q
        refine Prod.ext (funext fun j => ?_) rfl
        simp }
  have h2 : IsUniformLocal (pairVariables (fun ω (j : Fin F.S.r) => (Zd F j ω, F.X.U ω j))
      (fun ω (i : Fin (F.S.r + 1 - F.S.r)) => F.X.X (F.S.r + i) ω)) :=
    ExportDependsOnTheory.submoduleIndep h e
  exact IsUniformLocal.computableGt h2

theorem onePointLeCard : ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.LocalLogConditionRLeTopLeData,
    dist (F.u ⊞₂ spanUniv_12 F) (spanUniv_9 F ⊞₂ spanUniv_12 F) ^ 2 ≤
      (E.A : ℝ) ^ 2 * (8 * F.S.r * (10 * E.sc.T ^ 2) * (3 * (E.sc.e * E.sc.T ^ 2))) := by
  classical
  obtain ⟨c₁, h₁⟩ := distLePow_43 (L := L)
  refine ⟨c₁ + 10, ?_⟩
  intro E hE F
  have hCoeffMemExpBound : E.SubringLamCondition c₁ := hE.mono (by omega)
  obtain ⟨hcR, hZc, -⟩ := hE
  have hr := F.r_eq
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hZ1 : (1 : ℝ) ≤ E.Z := by linarith
  have hZ0 : (0 : ℝ) < E.Z := by linarith
  have hTBound_2 : (100 : ℝ) ≤ E.sc.T := E.sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := by linarith
  have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ hZ1 (by omega : c₁ + 10 ≠ 0)).trans hZc
  have hdT : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := (REqIsGaloisTheory.REqIsGaloisTheory_3.cardBound_19 E).trans hZT
  have filterInProof_54 : 0 < E.g.β := E.g.hValuePos
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    rw [LocalResolutionData.A, Real.coe_toNNReal _ (mul_nonneg filterInProof_54.le hZ0.le)]
  have hA0Impl : (0 : ℝ) < E.A := by rw [hA]; positivity
  have hc1 : 1 ≤ E.matrixInProof_11 := le_trans (by omega) hcR
  have hc2Impl : 2 ≤ E.matrixInProof_11 := le_trans (by omega) hcR
  have hm1 : 1 ≤ F.m' := F.hOneLeM.trans F.natAbsLeSubgroup
  have initInProof_2 : ∀ j, lamInProof E.w E.sc E.matrixInProof_11 E.B F.m' (F.e j) :=
    fun j => ⟨hm1, F.hLe_17, E.g, E.logBound, E.hMulLeB, REqIsGaloisTheory.REqIsGaloisTheory_3.subringInProof_47 F j⟩
  have hAdm : ∀ i : Fin F.S.r, IntegralIdentityLogCondition E.w E.sc F.m' (F.S.N i) := fun i => F.adm i (by have := i.isLt; omega)
  have algebraMapInProof_146 : ∀ i : Fin F.S.r, 0 ≤ F.σ i := by
    intro i
    have h1 := F.antitoneInProof (show (i : ℕ) ≤ F.r by have := i.isLt; omega)
    rw [F.hEqInProof_4 F.r le_rfl] at h1
    exact h1
  have hUBound_4 : IsUniformLocal fun ω (j : Fin F.S.r) => (Zd F j ω, F.X.U ω j) := lamSubmoduleInd F
  have hIndepEqAlgebraicIndependent : ∀ i : Fin F.S.r, IsUniformLocal fun ω => (Zd F i ω, F.X.U ω i) := fun i =>
    (iffCardSubmoduleIndep.1 hUBound_4).1 i
  have hCardEqCardLeUniv_2 : ∀ i : Fin F.S.r, IsUniformLocal (Zd F i) := fun i => IsUniformLocal.computableGt (hIndepEqAlgebraicIndependent i)
  have hAddGt : ∀ i : Fin F.S.r, IsUniformLocal fun ω => F.X.U ω i := fun i => IsUniformLocal.snd (hIndepEqAlgebraicIndependent i)
  have hUX' : ∀ i : Fin F.S.r, IsUniformLocal (F.X.X' i) := fun i =>
    (iffCardSubmoduleIndep.1 (computableGtLeRflGt_2 F)).1 i
  have hByIdentity_780 : ∀ i : Fin F.S.r, IsDeterminedBy (F.X.X' i) fun ω => (Zd F i ω, F.X.U ω i) := by
    intro i ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    rw [redDataEq_2 F i ω, redDataEq_2 F i ω', h1, h2]
  set a : Fin F.S.r → E.w.W.M.F := fun i => E.ℛ.fractionRingAlgebraMap (F.e i) (F.S.N i) (F.X.X' i) with ha
  set a' : Fin F.S.r → E.w.W.M.F := fun i => E.ℛ.fractionRingAlgebraMap (F.e i) F.S.ForAllDataFrameCondition (fun ω => F.X.U ω i) with ha'
  set s : Fin F.S.r → ℝ≥0 := fun i => (F.σ i / E.A).toNNReal with hs
  set b : Fin F.S.r → E.w.W.M.F := fun i => s i • entropyFiltration E.w.W (Zd F i) with hb
  set c : Fin F.S.r → E.w.W.M.F := fun i => a' i ⊞₂ b i with hc
  have haN : ∀ i, IsPolarToInvariants (a i) := fun i => E.ℛ.topInProof_2 (F.X.X' i) (initInProof_2 i) (hAdm i) (hUX' i)
  have hMatrixConditionEqTop_5 : ∀ i, IsPolarToInvariants (a' i) := fun i => E.ℛ.topInProof_2 _ (initInProof_2 i) F.topLe (hAddGt i)
  have isIntegralAdjoin_72 : ∀ i, IsPolarToInvariants (b i) := fun i => (matrixCondition (hCardEqCardLeUniv_2 i).1 : IsPolarToInvariants (entropyFiltration E.w.W (Zd F i))).smul _
  have cardInProof_126 : ∀ i, IsPolarToInvariants (c i) := fun i => (E.w.toExt.isClosedMatrixCondition).2.1 _ _ (hMatrixConditionEqTop_5 i) (isIntegralAdjoin_72 i)
  have haF : ∀ i, IsFixedByStabilizer (fun ω => (Zd F i ω, F.X.U ω i)) (a i) := fun i =>
    submoduleMatrix_45 (hByIdentity_780 i) (E.ℛ.fix (F.X.X' i) (initInProof_2 i) (hAdm i) (hUX' i))
  have hGenerator : ∀ i, IsFixedByStabilizer (fun ω => (Zd F i ω, F.X.U ω i)) (a' i) := fun i =>
    submoduleMatrix_45 (fun ω ω' h => congrArg Prod.snd h) (E.ℛ.fix _ (initInProof_2 i) F.topLe (hAddGt i))
  have hbF : ∀ i, IsFixedByStabilizer (fun ω => (Zd F i ω, F.X.U ω i)) (b i) := fun i =>
    (submoduleMatrixIsClosed _).1.smul _ _ (submoduleMatrix_45 (fun ω ω' h => congrArg Prod.fst h) (submoduleMatrix_3 (hCardEqCardLeUniv_2 i).1))
  have hcF : ∀ i, IsFixedByStabilizer (fun ω => (Zd F i ω, F.X.U ω i)) (c i) := fun i =>
    (submoduleMatrixIsClosed _).1.box _ (hGenerator i) _ (hbF i)
  have hTT : (1 : ℝ) ≤ 2 * E.sc.T ^ 2 := by nlinarith
  have hrd : ∀ i (q : ℕ) [NeZero q] (X : MixedSampleSpace → expIdentity E.w.D q), IntegralIdentityLogCondition E.w E.sc F.m' q → IsUniformLocal X →
      radius (E.ℛ.fractionRingAlgebraMap (F.e i) q X) ≤ 2 * E.sc.T ^ 2 := by
    intro i q _ X hq hX
    have h := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.powLeCard E.ℛ hc1 hc2Impl (initInProof_2 i) hq hX
    refine xLeY_7 dist_nonneg (h.trans ?_) hTT
    nlinarith
  have hna : ∀ i, radius (a i) ≤ 10 * E.sc.T ^ 2 := fun i => (hrd i _ _ (hAdm i) (hUX' i)).trans (by nlinarith)
  have hAbvIdentity : ∀ i, radius (a' i) ≤ 2 * E.sc.T ^ 2 := fun i => hrd i _ _ F.topLe (hAddGt i)
  have hnb : ∀ i, radius (b i) ≤ E.sc.T := by
    intro i
    have hq := (hAdm i).2
    have hF := LocalResolutionData.powEqLog E (Zd F i) (hCardEqCardLeUniv_2 i)
    have hcard : Real.log (Fintype.card (expIdentity E.w.D (F.S.N i))) =
        (Fintype.card E.w.D : ℝ) * Real.log (F.S.N i) := by
      have : (Fintype.card (expIdentity E.w.D (F.S.N i)) : ℝ) = ((F.S.N i : ℕ) : ℝ) ^ Fintype.card E.w.D := by
        simp [expIdentity, Fintype.card_pi, ZMod.card]
      rw [this, Real.log_pow]
    have logHeightInProof_10 : radius (entropyFiltration E.w.W (Zd F i)) ≤ E.sc.T :=
      xLeY_7 dist_nonneg (by rw [hF, hcard]; exact hq) coefficientNormInProof
    have hs1 : (s i : ℝ) ≤ 1 := by
      simp only [hs, Real.coe_toNNReal']
      refine max_le ?_ zero_le_one
      rw [div_le_one hA0Impl, hA]
      exact F.hMulBound i
    show radius (s i • entropyFiltration E.w.W (Zd F i)) ≤ E.sc.T
    rw [RadialMetricAction.valuationIdentity_3]
    calc (s i : ℝ) * radius (entropyFiltration E.w.W (Zd F i)) ≤ 1 * E.sc.T :=
          mul_le_mul hs1 logHeightInProof_10 dist_nonneg zero_le_one
      _ = E.sc.T := one_mul _
  have hnc : ∀ i, radius (c i) ≤ 10 * E.sc.T ^ 2 := by
    intro i
    have h := spanLeCard (E := E) (a' i) (b i)
    have := hAbvIdentity i
    have := hnb i
    show radius (a' i ⊞₂ b i) ≤ _
    nlinarith
  have hSpanGtDerivation : ∀ i, radius (b i) ≤ 10 * E.sc.T ^ 2 := fun i => (hnb i).trans (by nlinarith)
  have hd : ∀ i, dist (a i ⊞₂ b i) (c i) ≤ 3 * (E.sc.e * E.sc.T ^ 2) := fun i => h₁ E hCoeffMemExpBound F i
  have hd' : ∀ i, dist (a' i ⊞₂ b i) (c i) ≤ 0 := fun i => by simp [hc]
  have h1 := MetricSpaceDistTriangleTheory.distLeCard_22 E.w (fun i ω => (Zd F i ω, F.X.U ω i)) hUBound_4 a b c
    (10 * E.sc.T ^ 2) (3 * (E.sc.e * E.sc.T ^ 2)) haN isIntegralAdjoin_72 cardInProof_126 haF hbF hcF hna hSpanGtDerivation hnc hd
  have h2 := MetricSpaceDistTriangleTheory.distLeCard_22 E.w (fun i ω => (Zd F i ω, F.X.U ω i)) hUBound_4 a' b c
    (10 * E.sc.T ^ 2) 0 hMatrixConditionEqTop_5 isIntegralAdjoin_72 cardInProof_126 hGenerator hbF hcF (fun i => (hAbvIdentity i).trans (by nlinarith)) hSpanGtDerivation hnc hd'
  rw [mul_zero] at h2
  have memComplSingletonIff : dist (boxSum Finset.univ a' ⊞₂ boxSum Finset.univ b) (boxSum Finset.univ c) = 0 := by
    have := sq_nonneg (dist (boxSum Finset.univ a' ⊞₂ boxSum Finset.univ b) (boxSum Finset.univ c))
    have h3 : dist (boxSum Finset.univ a' ⊞₂ boxSum Finset.univ b) (boxSum Finset.univ c) ^ 2 = 0 := le_antisymm h2 this
    exact pow_eq_zero_iff (two_ne_zero) |>.1 h3
  rw [Fintype.card_fin] at h1
  have hscImpl : ∀ i : Fin F.S.r, (F.σ i).toNNReal = E.A * s i := by
    intro i
    apply NNReal.eq
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (algebraMapInProof_146 i), Real.coe_toNNReal _ (div_nonneg (algebraMapInProof_146 i) hA0Impl.le)]
    field_simp
  have hτ : spanUniv_12 F = E.A • boxSum Finset.univ b := by
    rw [ZeroFreeHalfPlane.spanIdentity_3]
    unfold spanUniv_12
    congr 1
    funext i
    rw [hscImpl i, ← smul_smul]
  have hu : F.u = E.A • boxSum Finset.univ a := rfl
  have hUBound_3 : spanUniv_9 F = E.A • boxSum Finset.univ a' := rfl
  have hX : F.u ⊞₂ spanUniv_12 F = E.A • (boxSum Finset.univ a ⊞₂ boxSum Finset.univ b) := by
    rw [hu, hτ, boxIdentity]
  have hX' : spanUniv_9 F ⊞₂ spanUniv_12 F = E.A • (boxSum Finset.univ a' ⊞₂ boxSum Finset.univ b) := by
    rw [hUBound_3, hτ, boxIdentity]
  rw [hX, hX', RadialMetricAction.dist_smul_eq_mul]
  have htriImpl := dist_triangle (boxSum Finset.univ a ⊞₂ boxSum Finset.univ b) (boxSum Finset.univ c)
    (boxSum Finset.univ a' ⊞₂ boxSum Finset.univ b)
  rw [dist_comm (boxSum Finset.univ c), memComplSingletonIff, add_zero] at htriImpl
  have h0 := dist_nonneg (x := boxSum Finset.univ a ⊞₂ boxSum Finset.univ b) (y := boxSum Finset.univ a' ⊞₂ boxSum Finset.univ b)
  have hsq : dist (boxSum Finset.univ a ⊞₂ boxSum Finset.univ b) (boxSum Finset.univ a' ⊞₂ boxSum Finset.univ b) ^ 2 ≤
      dist (boxSum Finset.univ a ⊞₂ boxSum Finset.univ b) (boxSum Finset.univ c) ^ 2 :=
    pow_le_pow_left₀ h0 htriImpl 2
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (hsq.trans h1) (sq_nonneg _)

end ResNeZeroTheory

open ResNeZeroTheory in
theorem inlBoundEqStep_2 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ F : E.LocalLogConditionRLeTopLeData, E.NeZeroSubmoduleCondition F.m F.r (E.Z ^ k')⁻¹ (E.coneAckMembershipNe F.v) →
      E.S.b F.B (E.S.isUnitIffEval (F.u ⊞₂ REqIsGaloisTheory_2.spanUniv_12 F)) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.isUnitIffEval (REqIsGaloisTheory_2.spanUniv_9 F ⊞₂ REqIsGaloisTheory_2.spanUniv_12 F)) := by
  intro k
  obtain ⟨c₁, h₁⟩ := ResNeZeroTheory.onePointLeCard (L := L)
  obtain ⟨c₂, h₂⟩ := LocalResolutionData.powBoundInProof_44 (L := L)
  refine ⟨0, c₁ + c₂ + 2 * k + 10, ?_⟩
  intro E hE F _
  have hd := h₁ E (hE.mono (by omega)) F
  have hB := h₂ E (hE.mono (by omega)) F.m (F.S.N 0) (E.coneAckMembershipNe F.v) (F.X.X 0) F.topBound_2 (zeroLeComputableGt F)
  obtain ⟨hcR, hZc, -⟩ := hE
  set x := F.u ⊞₂ REqIsGaloisTheory_2.spanUniv_12 F with hx
  set x' := REqIsGaloisTheory_2.spanUniv_9 F ⊞₂ REqIsGaloisTheory_2.spanUniv_12 F with hx'
  have hb := subLeDist_20 E F.B x x'
  have hctr : dist x.shiftByNegFirstMoment x'.shiftByNegFirstMoment ≤ dist x x' := ArithmeticProofFramework.L2Filtration.distBound_2 (ZeroFreeHalfPlane.Field.IntegralNonposMulNonnegIffOfPosTheory.subEqOne_2 E.w.toSubmoduleMaskElimMaskData) x x'
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hZ1 : (1 : ℝ) ≤ E.Z := by linarith
  have hZ0 : (0 : ℝ) < E.Z := by linarith
  have hTBound_2 : (100 : ℝ) ≤ E.sc.T := E.sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := by linarith
  have hT0Impl : (0 : ℝ) < E.sc.T := by linarith
  have filterInProof_54 : 0 < E.g.β := E.g.hValuePos
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    rw [LocalResolutionData.A, Real.coe_toNNReal _ (mul_nonneg filterInProof_54.le hZ0.le)]
  have hPowEqPowAdd : E.Z ^ (2 * k + 4) ≤ E.sc.T := (pow_le_pow_right₀ hZ1 (by omega)).trans hZc
  have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ hZ1 (by omega)).trans hPowEqPowAdd
  have hr : (F.S.r : ℝ) ≤ E.sc.T := by
    rw [F.r_eq]; exact ((Nat.cast_le.2 F.r_le).trans F.realInProof_11).trans hZT
  have he0 : 0 < E.sc.e := E.sc.valuePos
  have he : E.sc.e * E.sc.T ^ 8 ≤ 1 := by
    have h1 : E.sc.e ≤ (E.sc.T ^ E.matrixInProof_11)⁻¹ := E.logBound.1.1.1
    have h2 : E.sc.T ^ 8 ≤ E.sc.T ^ E.matrixInProof_11 := pow_le_pow_right₀ coefficientNormInProof (by omega)
    calc E.sc.e * E.sc.T ^ 8 ≤ (E.sc.T ^ E.matrixInProof_11)⁻¹ * E.sc.T ^ E.matrixInProof_11 :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hn0Impl : 0 ≤ radius F.B := dist_nonneg
  have hnB : radius F.B ≤ E.Z := (pow_le_pow_iff_left₀ hn0Impl hZ0.le two_ne_zero).1 hB
  set D := dist x x' with hD
  have hD0 : 0 ≤ D := dist_nonneg
  have hD2Impl : D ^ 2 ≤ (E.g.β * E.Z) ^ 2 * (240 * F.S.r * E.sc.e * E.sc.T ^ 4) := by
    calc D ^ 2 ≤ _ := hd
      _ = _ := by rw [hA]; ring
  have h2 : 2 * radius F.B * dist x.shiftByNegFirstMoment x'.shiftByNegFirstMoment ≤ 2 * E.Z * D := by
    have := mul_le_mul hnB hctr dist_nonneg hZ0.le
    nlinarith
  have hM : 960 * E.Z ^ (2 * k + 4) * F.S.r * E.sc.e * E.sc.T ^ 4 ≤ 1 := by
    have hPowIdentity_534 : (960 : ℝ) ≤ E.sc.T ^ 2 := by nlinarith
    calc 960 * E.Z ^ (2 * k + 4) * F.S.r * E.sc.e * E.sc.T ^ 4 ≤
          E.sc.T ^ 2 * E.sc.T * E.sc.T * E.sc.e * E.sc.T ^ 4 := by gcongr
      _ = E.sc.e * E.sc.T ^ 8 := by ring
      _ ≤ 1 := he
  have h3 : 2 * E.Z * D ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    set w := (E.Z ^ k)⁻¹ with hw
    have hw0 : 0 < w := by positivity
    have complexInProof_13 : (E.Z ^ k) ^ 2 * w ^ 2 = 1 := by
      rw [← mul_pow, hw, mul_inv_cancel₀ (by positivity), one_pow]
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero]
    calc (2 * E.Z * D) ^ 2 = 4 * E.Z ^ 2 * D ^ 2 := by ring
      _ ≤ 4 * E.Z ^ 2 * ((E.g.β * E.Z) ^ 2 * (240 * F.S.r * E.sc.e * E.sc.T ^ 4)) := by gcongr
      _ = E.g.β ^ 2 * (960 * ((E.Z ^ k) ^ 2 * E.Z ^ 4) * F.S.r * E.sc.e * E.sc.T ^ 4) * w ^ 2 := by
        linear_combination (-(960 * E.g.β ^ 2 * E.Z ^ 4 * F.S.r * E.sc.e * E.sc.T ^ 4)) * complexInProof_13
      _ ≤ E.g.β ^ 2 * 1 * w ^ 2 := by
        gcongr
        rw [show (E.Z ^ k) ^ 2 * E.Z ^ 4 = E.Z ^ (2 * k + 4) by ring]
        exact hM
      _ = (E.g.β * w) ^ 2 := by ring
  linarith

end ArtinLSeries.LocalResolutionData.REqIsGaloisTheory_2

end
