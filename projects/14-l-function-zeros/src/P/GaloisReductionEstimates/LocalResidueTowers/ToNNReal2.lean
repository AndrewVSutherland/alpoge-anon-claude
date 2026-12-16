module
public import P.GaloisReductionEstimates.LocalResidueTowers.ToNNReal
public import P.GaloisReductionEstimates.ResidueInvariance.AlgebraMapMemCardIdentity
public import P.GaloisReductionEstimates.CoordinateRenamings.MatrixBound2
public import P.GaloisReductionEstimates.LocalResidueTowers.MatrixZModZModGt
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Surjective
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.GaloisReductionEstimates.LocalResidueTowers.AddEqSpan
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
public import P.GaloisReductionEstimates.LiftingModels.HuMove
public import P.GaloisReductionEstimates.CoordinateRenamings.Matrix

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.IsGaloisBigOperatorsTheory_2.IsGaloisMeasureTheoryTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.LocalImpl.ZeroEmodSubEmodTheory ExportDependsOnTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem spanEqZero_21 {E : LocalResolutionData L} {ι : Type} (s : Finset ι) (u : ι → E.w.W.M.F)
    (hu : ∀ i, (u i).firstMoment = 0) : (boxSum s u).firstMoment = 0 := by
  unfold boxSum
  induction s.toList with
  | nil => simp [L2Filtration.valueEqZero_6]
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, L2Filtration.addIdentity, ih, hu, add_zero]

theorem locGt_17 {E : LocalResolutionData L} (F : E.LocalLogConditionRLeTopLeData) (j : ℕ) :
    Loc (fun ω => (F.X.δ j ω, F.X.H j ω)) ∧ Loc (F.X.H j) := by
  have hbig : Loc (fun ω => (F.X.submoduleExpIdentity_2 ω, F.X.V ω, F.X.A ω, F.X.U ω)) := F.X.valuationIdentity_2.1
  have key : ∀ ω ω', (F.X.submoduleExpIdentity_2 ω, F.X.V ω, F.X.A ω, F.X.U ω) = (F.X.submoduleExpIdentity_2 ω', F.X.V ω', F.X.A ω', F.X.U ω') →
      (∀ i, F.X.posOfNeZero i ω = F.X.posOfNeZero i ω') ∧ ∀ i, F.X.T i ω = F.X.T i ω' := by
    intro ω ω' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, -⟩ := h
    have ha : ∀ i, F.X.posOfNeZero i ω = F.X.posOfNeZero i ω' := fun i => by
      funext c
      simp only [LocalImpl.ZeroEmodSubEmodTheory.RedData.posOfNeZero, h2, h3]
    refine ⟨ha, fun i => ?_⟩
    induction i with
    | zero => funext c; unfold LocalImpl.ZeroEmodSubEmodTheory.RedData.T; rw [h1]
    | succ i ih =>
      funext c
      unfold LocalImpl.ZeroEmodSubEmodTheory.RedData.T
      rw [ih, ha]
  refine ⟨hbig.rootSharpMordellConjecture fun ω ω' h => ?_, hbig.rootSharpMordellConjecture fun ω ω' h => ?_⟩
  · obtain ⟨ha, hT⟩ := key ω ω' h
    show (F.X.δ j ω, F.X.H j ω) = (F.X.δ j ω', F.X.H j ω')
    unfold LocalImpl.ZeroEmodSubEmodTheory.RedData.δ LocalImpl.ZeroEmodSubEmodTheory.RedData.H
    simp only [ha, hT]
  · obtain ⟨ha, -⟩ := key ω ω' h
    show F.X.H j ω = F.X.H j ω'
    unfold LocalImpl.ZeroEmodSubEmodTheory.RedData.H
    simp only [ha]

theorem spanUnivEqZero_5 {E : LocalResolutionData L} (F : E.LocalLogConditionRLeTopLeData) : (spanUniv_19 F).firstMoment = 0 := by
  refine spanEqZero_21 _ _ fun j => ?_
  have hm : (entropyFiltration E.w.W fun ω => (F.X.δ j ω, F.X.H j ω)).firstMoment = 0 := (E.w.W.normIdentity (setoidKer (locGt_17 F j).1)).1
  rw [L2Filtration.mulIdentity_2, hm, mul_zero]

theorem spanUnivEqZero_2 {E : LocalResolutionData L} (F : E.LocalLogConditionRLeTopLeData) {m : ℕ} (C : MixedSampleSpace → Fin m) (hC : Loc C) :
    (spanUniv_20 F C).firstMoment = 0 := by
  unfold spanUniv_20
  have hm : (entropyFiltration E.w.W C).firstMoment = 0 := (E.w.W.normIdentity (setoidKer hC)).1
  rw [L2Filtration.addIdentity, spanEqZero_21 _ _ fun j => ?_, L2Filtration.mulIdentity_2, hm, mul_zero, add_zero]
  have hj : (entropyFiltration E.w.W (F.X.H j)).firstMoment = 0 := (E.w.W.normIdentity (setoidKer (locGt_17 F j).2)).1
  rw [L2Filtration.mulIdentity_2, hj, mul_zero]

theorem valueEqZero_545 {E : LocalResolutionData L} (F : E.LocalLogConditionRLeTopLeData) : F.B.firstMoment = 0 := by
  have hClosedBallMembership : IsUniformLocal (F.X.X 0) := by
    have h0 := F.X.matrixZModZModGt 0 (Nat.zero_le _)
    have h1 := (indepIff.1 (indepIff.1 h0).2.1).1
    exact (iffCardSubmoduleIndep.1 h1).1 ⟨0, Nat.succ_pos _⟩
  have primeFactorsInProof_6 : lamInProof E.w E.sc E.matrixInProof_11 E.B F.m (E.coneAckMembershipNe F.v) :=
    ⟨F.topBound_2.1, F.topBound_2.2.1, E.g, E.logBound, E.hMulLeB, F.topBound_2.2.2.2.1⟩
  exact (E.ℛ.topInProof_2 (F.X.X 0) primeFactorsInProof_6 F.topBound_2.2.2.2.2 hClosedBallMembership).eNNRealLeBall

theorem addGt_160 {E : LocalResolutionData L} (F : E.LocalLogConditionRLeTopLeData) {m : ℕ} (C : MixedSampleSpace → Fin m)
    (hU : IsUniformLocal (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)))
    (hC : IsDeterminedBy C (fun ω => (F.X.V ω, F.X.A ω)))
    (hAlgebraMapMemA : IsDeterminedBy (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)))
    {j0Impl : ℕ} (hr : F.S.r = j0Impl + 1) :
    IsUniformLocal (fun ω => ((fun i : Fin (j0Impl + 1) => F.X.δ i ω), ((fun j : Fin F.S.r => F.X.H j ω), C ω))) := by
  have hj0 : j0Impl < F.S.r := by omega
  have u1 : IsUniformLocal (fun ω => (F.X.finrankBound (j0Impl + 1) ω, F.X.V ω, F.X.A ω)) := by
    refine NotMemRangeSelfInvInjTheory.equivOfCardEqSubmoduleIndep (LocalImpl.ZeroEmodSubEmodTheory.MeasureSubgroupEquivCondition.finrankBoundGt_3 F.X) (fun ω ω' => ?_) ?_
    · simp only [Prod.mk.injEq]
      rw [ModOneModMulRightDivSelfTheory.finrankBoundIffCenterInvariant, ModOneModMulRightDivSelfTheory.finrankBoundIffCenterInvariant]
      exact and_congr (forall_congr' fun c => by rw [hr]) Iff.rfl
    · simp only [Fintype.card_prod]
      congr 1
      simp only [Fintype.card_fun, ZMod.card, hr]
  have primrecGtUnpair : IsUniformLocal (fun ω => ((fun i : Fin (j0Impl + 1) => F.X.δ i ω), F.X.V ω, F.X.A ω)) := by
    refine NotMemRangeSelfInvInjTheory.equivOfCardEqSubmoduleIndep u1 (fun ω ω' => ⟨fun e => LocalImpl.ZeroEmodSubEmodTheory.IndicatorIdentitySubmoduleZModLink.finrankBoundGt F.X j0Impl hj0 ω ω' e,
      fun e => LocalImpl.ZeroEmodSubEmodTheory.IndicatorIdentitySubmoduleZModLink.finrankBoundGt_2 F.X j0Impl hj0 ω ω' e⟩) ?_
    simp only [Fintype.card_prod]
    congr 1
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [← pow_mul, ← pow_mul, mul_comm]
  have hFoldr_3 : IsUniformLocal (fun ω => (F.X.V ω, F.X.A ω)) :=
    ((indepIff (E := F.X.finrankBound (j0Impl + 1)) (E' := fun ω => (F.X.V ω, F.X.A ω))).1 u1).2.1
  have hkerImpl : ∀ ω ω', (F.X.V ω, F.X.A ω) = (F.X.V ω', F.X.A ω') ↔
      ((fun j : Fin F.S.r => F.X.H j ω), C ω) = ((fun j : Fin F.S.r => F.X.H j ω'), C ω') :=
    fun ω ω' => ⟨fun e => Prod.ext (LocalImpl.ZeroEmodSubEmodTheory.RedData.redDataGt F.X ω ω' e) (hC ω ω' e),
      fun e => hAlgebraMapMemA ω ω' e⟩
  have hcard := NotMemRangeSelfInvInjTheory.cardIdentity_133 hFoldr_3 hU hkerImpl
  refine NotMemRangeSelfInvInjTheory.equivOfCardEqSubmoduleIndep primrecGtUnpair (fun ω ω' => ⟨fun e => ?_, fun e => ?_⟩) ?_
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    exact Prod.ext e1 ((hkerImpl ω ω').1 e2)
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    exact Prod.ext e1 ((hkerImpl ω ω').2 e2)
  · simp only [Fintype.card_prod] at hcard ⊢
    rw [hcard]

def artinLSeriesLocalResolutionData_14 {E : LocalResolutionData L} (F : E.LocalLogConditionRLeTopLeData) {m : ℕ} (C : MixedSampleSpace → Fin m) (j : Fin F.S.r) :=
  pairVariables (fun ω (i : {i : Fin F.S.r // i ≠ j}) => (F.X.δ i ω, F.X.H i ω)) C

theorem expIdentityToFunGt_4 {E : LocalResolutionData L} (F : E.LocalLogConditionRLeTopLeData) {m : ℕ} (C : MixedSampleSpace → Fin m) {j0Impl : ℕ}
    (hr : F.S.r = j0Impl + 1)
    (hu3 : IsUniformLocal (fun ω => ((fun i : Fin (j0Impl + 1) => F.X.δ i ω), ((fun j : Fin F.S.r => F.X.H j ω), C ω))))
    (j : Fin F.S.r) : IsUniformLocal (pairVariables (fun ω => (F.X.δ j ω, F.X.H j ω)) (artinLSeriesLocalResolutionData_14 F C j)) := by
  let e0 : ((Fin (j0Impl + 1) → expIdentity E.w.D F.S.P) × ((k : Fin F.S.r) → expIdentity E.w.D (F.S.AlgSpanBoundCondition k))) ≃
      ((k : Fin F.S.r) → expIdentity E.w.D F.S.P × expIdentity E.w.D (F.S.AlgSpanBoundCondition k)) :=
    { toFun := fun p k => (p.1 (Fin.cast hr k), p.2 k)
      invFun := fun g => (fun i => (g (Fin.cast hr.symm i)).1, fun k => (g k).2)
      left_inv := fun p => by
        obtain ⟨a, b⟩ := p
        refine Prod.ext (funext fun i => ?_) rfl
        simp
      right_inv := fun g => by
        funext k
        simp }
  let e1 := e0.trans (Equiv.piSplitAt j fun k : Fin F.S.r => expIdentity E.w.D F.S.P × expIdentity E.w.D (F.S.AlgSpanBoundCondition k))
  let e := (Equiv.prodAssoc _ _ _).symm.trans ((Equiv.prodCongr e1 (Equiv.refl (Fin m))).trans
    (Equiv.prodAssoc _ _ _))
  exact ExportDependsOnTheory.submoduleIndep hu3 e

abbrev toNNRealInProof_26 {E : LocalResolutionData L} (F : E.LocalLogConditionRLeTopLeData) (j : Fin F.S.r) : E.w.W.M.F :=
  (F.σ j).toNNReal • entropyFiltration E.w.W fun ω => (F.X.δ j ω, F.X.H j ω)

theorem quantitativeIdentity_2 {E : LocalResolutionData L} (F : E.LocalLogConditionRLeTopLeData) {m : ℕ} (C : MixedSampleSpace → Fin m) {j0Impl : ℕ}
    (hr : F.S.r = j0Impl + 1)
    (hu3 : IsUniformLocal (fun ω => ((fun i : Fin (j0Impl + 1) => F.X.δ i ω), ((fun j : Fin F.S.r => F.X.H j ω), C ω))))
    (locInProof_62 : Loc C) (j : Fin F.S.r) :
    QuantitativeImpl.QuantitativeCondition E.w.toSubmoduleMaskElimMaskData (toNNRealInProof_26 F j) ∧ (toNNRealInProof_26 F j).firstMoment = 0 ∧ ∃ u' : E.w.W.M.F, QuantitativeImpl.QuantitativeCondition E.w.toSubmoduleMaskElimMaskData u' ∧
      L2Filtration.IsOpposite (toNNRealInProof_26 F j) u' ∧ L2Filtration.PairingsCancelOnSteps (toNNRealInProof_26 F j) u' (spanUniv_20 F C) ∧
        ∀ i, L2Filtration.PairingsCancelOnSteps (toNNRealInProof_26 F j) u' (toNNRealInProof_26 F i) := by
  have hL := locGt_17 F (j : ℕ)
  refine ⟨QuantitativeImpl.QuantitativeCondition.smul (QuantitativeImpl.setoidKer_2 hL.1) _, ?_, ?_⟩
  · have hm : (entropyFiltration E.w.W fun ω => (F.X.δ j ω, F.X.H j ω)).firstMoment = 0 := (E.w.W.normIdentity (setoidKer hL.1)).1
    rw [L2Filtration.mulIdentity_2, hm, mul_zero]
  obtain ⟨u', hu', ihInProof_2, hRingHomIdentity_3, hkN⟩ :=
    ArtinLSeries.LamDenseIsDenseLamData.algebraMapMemCardIdentity (h := E.w.toSubmoduleMaskElimMaskData) (expIdentityToFunGt_4 F C hr hu3 j) (F.σ j).toNNReal
  have cardInProof_126 := Ext.isClosedMatrixCondition E.w.toExt
  have hMatrixConditionIdentity_3 : SmulBoxSpanDisjointUnionRightData {x : E.w.W.M.F | IsPolarToInvariants x} := ⟨by
      have h0 := matrixCondition (W := E.w.W) (Loc.rootSharpMordellConjecture locInProof_62 (Z' := fun _ : MixedSampleSpace => ()) (fun _ _ _ => rfl))
      rwa [valueEqZero_20] at h0, fun c x hx => cardInProof_126.2.2 c x hx, fun x hx y hy => cardInProof_126.2.1 x y hx hy⟩
  have hToNNReal_10 := (submoduleMatrixIsClosed (X := E.w.W.M.F) (artinLSeriesLocalResolutionData_14 F C j)).1
  have hK : SmulBoxSpanDisjointUnionRightData {y : E.w.W.M.F | L2Filtration.PairingsCancelOnSteps (toNNRealInProof_26 F j) u' y} :=
    ⟨hkN 0 hMatrixConditionIdentity_3.zero hToNNReal_10.zero, fun c x hx => ihInProof_2.smulStep hx c,
      fun x hx y hy => ihInProof_2.stepInProof hx hy⟩
  have submoduleZMod_10 : ∀ i : Fin F.S.r, i ≠ j → IsDeterminedBy (fun ω => (F.X.δ i ω, F.X.H i ω)) (artinLSeriesLocalResolutionData_14 F C j) := by
    intro i hij ω ω' h
    simp only [artinLSeriesLocalResolutionData_14, pairVariables, Prod.mk.injEq] at h
    exact congrFun h.1 ⟨i, hij⟩
  have frameIsForm : ∀ i : Fin F.S.r, i ≠ j → IsDeterminedBy (F.X.H i) (artinLSeriesLocalResolutionData_14 F C j) := by
    intro i hij ω ω' h
    exact congrArg Prod.snd (submoduleZMod_10 i hij ω ω' h)
  have subalgebraMatrixGt : IsDeterminedBy C (artinLSeriesLocalResolutionData_14 F C j) := by
    intro ω ω' h
    simp only [artinLSeriesLocalResolutionData_14, pairVariables, Prod.mk.injEq] at h
    exact h.2
  refine ⟨u', hu', ihInProof_2, ?_, fun i => ?_⟩
  · unfold spanUniv_20
    refine hK.box _ (hK.spanInProof fun i _ => hK.smul _ _ ?_) _ (hK.smul _ _ ?_)
    · have isIntegralInProof_182 := (locGt_17 F (i : ℕ)).2
      by_cases hij : i = j
      · subst hij
        exact hRingHomIdentity_3 _ (IsFixedByStabilizer.mono (submoduleMatrix_3 isIntegralInProof_182) fun ω ω' h => congrArg Prod.snd h)
      · exact hkN _ (matrixCondition isIntegralInProof_182) (IsFixedByStabilizer.mono (submoduleMatrix_3 isIntegralInProof_182) (frameIsForm i hij))
    · exact hkN _ (matrixCondition locInProof_62) (IsFixedByStabilizer.mono (submoduleMatrix_3 locInProof_62) subalgebraMatrixGt)
  · by_cases hij : i = j
    · subst hij
      exact ihInProof_2.constSmul
    · have isIntegralInProof_182 := (locGt_17 F (i : ℕ)).1
      exact hK.smul _ _ (hkN _ (matrixCondition isIntegralInProof_182) (IsFixedByStabilizer.mono (submoduleMatrix_3 isIntegralInProof_182) (submoduleZMod_10 i hij)))

theorem foldrEqMatrix_3 {E : LocalResolutionData L} (y : E.w.W.M.F) (hy : y.firstMoment = 0) {σ : Type} (u : σ → E.w.W.M.F)
    (hg : ∀ i, QuantitativeImpl.QuantitativeCondition E.w.toSubmoduleMaskElimMaskData (u i) ∧ (u i).firstMoment = 0 ∧ ∃ u' : E.w.W.M.F, QuantitativeImpl.QuantitativeCondition E.w.toSubmoduleMaskElimMaskData u' ∧
      L2Filtration.IsOpposite (u i) u' ∧ L2Filtration.PairingsCancelOnSteps (u i) u' y ∧ ∀ j, L2Filtration.PairingsCancelOnSteps (u i) u' (u j)) :
    ∀ l : List σ, E.S.b y (E.S.isUnitIffEval ((l.map u).foldr (· ⊞₂ ·) 0)) = conePairing y ((l.map u).foldr (· ⊞₂ ·) 0)
  | [] => by
      simp only [List.map_nil, List.foldr_nil]
      show E.S.surjectiveIffValuation.b y (E.S.surjectiveIffValuation.isUnitIffEval 0) = conePairing y 0
      rw [E.S.surjectiveIffValuation.integralIdentityEq, E.S.surjectiveIffValuation.valueEqZero_16, matrixEqZero]
  | a :: l => by
      obtain ⟨hu, -, u', hu', ihInProof_2, uInProof_2, hkkImpl⟩ := hg a
      have ht : L2Filtration.PairingsCancelOnSteps (u a) u' ((l.map u).foldr (· ⊞₂ ·) 0) := by
        clear hy hg
        induction l with
        | nil => exact ihInProof_2.constInProof_4 0
        | cons b l ih => exact ihInProof_2.stepInProof (hkkImpl b) ih
      have htm : ((l.map u).foldr (· ⊞₂ ·) 0).firstMoment = 0 := by
        clear ht
        induction l with
        | nil => exact L2Filtration.valueEqZero_6
        | cons b l ih =>
          simp only [List.map_cons, List.foldr_cons, L2Filtration.addIdentity, ih, (hg b).2.1, add_zero]
      simp only [List.map_cons, List.foldr_cons]
      rw [boxMidIdentityEq, ArtinLSeries.LamDenseIsDenseLamData.matrixBound_7 E.S hu hu' ihInProof_2 ht uInProof_2 htm hy, ihInProof_2.matrixBound ht uInProof_2, foldrEqMatrix_3 y hy u hg l]

theorem spanUnivEqZero_4 {E : LocalResolutionData L} (F : E.LocalLogConditionRLeTopLeData) {m : ℕ} (C : MixedSampleSpace → Fin m)
    (hU : IsUniformLocal (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)))
    (hC : IsDeterminedBy C (fun ω => (F.X.V ω, F.X.A ω)))
    (hAlgebraMapMemA : IsDeterminedBy (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω))) :
    ZeroFreeHalfPlane.polynomialMvPolynomial_2 E.S.surjectiveIffValuation (spanUniv_20 F C) (spanUniv_19 F) = 0 := by
  classical
  obtain ⟨j0Impl, hr⟩ : ∃ j0Impl, F.S.r = j0Impl + 1 := ⟨F.S.r - 1, by have := F.S.hOneLeR; omega⟩
  have hu3 := addGt_160 F C hU hC hAlgebraMapMemA hr
  have locInProof_62 : Loc C := hU.1.rootSharpMordellConjecture fun ω ω' e => congrArg Prod.snd e
  have hymImpl := spanUnivEqZero_2 F C locInProof_62
  have key := foldrEqMatrix_3 (spanUniv_20 F C) hymImpl (toNNRealInProof_26 F) (quantitativeIdentity_2 F C hr hu3 locInProof_62) Finset.univ.toList
  unfold ZeroFreeHalfPlane.polynomialMvPolynomial_2
  rw [sub_eq_zero]
  exact key

end ArtinLSeries.LocalResolutionData.IsGaloisBigOperatorsTheory_2.IsGaloisMeasureTheoryTheory

end
