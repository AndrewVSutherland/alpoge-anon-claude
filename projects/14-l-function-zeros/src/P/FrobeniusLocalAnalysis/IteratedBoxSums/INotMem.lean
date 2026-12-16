module

public import P.FrobeniusLocalAnalysis.IteratedBoxSums.ToNNRealUniv
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.MatrixIdentity
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.FilterLeB
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.PowLeSqrt
public import P.GaloisReductionEstimates.LocalResidueTowers.PolynomialIdentity
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.LogPos
public import P.GaloisReductionEstimates.LiftingModels.HuMove
public import P.Framework.PrimePowerFiltrations.EquivariantRules.GeneralPosition
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.REqIsGaloisTheory_2.UnivNonemptyIffREqTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ExportDependsOnTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace UnivNonemptyIffToNNRealPosTheory

variable {E : LocalResolutionData L}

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

theorem zeroLeComputableGt (F : E.LocalLogConditionRLeTopLeData) : IsUniformLocal (F.X.X 0) := by
  have h := F.X.matrixZModZModGt 0 (Nat.zero_le _)
  have h1 := IsUniformLocal.computableGt (IsUniformLocal.snd h)
  exact (iffCardSubmoduleIndep.1 h1).1 ⟨0, by omega⟩

def huInProof_3 (F : E.LocalLogConditionRLeTopLeData) (k : Fin F.S.r) :=
  pairVariables (fun ω (j : Fin F.S.r) => Zd F j ω) fun ω (j : {j : Fin F.S.r // j ≠ k}) => F.X.U ω j.1

theorem keyExpIdentityGt (F : E.LocalLogConditionRLeTopLeData) (k : Fin F.S.r) : IsUniformLocal (pairVariables (fun ω => F.X.U ω k) (huInProof_3 F k)) := by
  have hU := lamSubmoduleInd F
  have key := LevelLift.equivOfBijective hU
    (f := fun x : ((j : Fin F.S.r) → expIdentity E.w.D (F.S.N j) × expIdentity E.w.D F.S.ForAllDataFrameCondition) =>
      ((x k).2, ((fun j => (x j).1), fun j : {j : Fin F.S.r // j ≠ k} => (x j.1).2)))
  refine key ⟨?_, ?_⟩
  · intro x y hxy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨hk, h1, h2⟩ := hxy
    funext j
    refine Prod.ext (congrFun h1 j) ?_
    by_cases hj : j = k
    · subst hj; exact hk
    · exact congrFun h2 ⟨j, hj⟩
  · rintro ⟨a, b, c⟩
    refine ⟨fun j => (b j, if hj : j = k then a else c ⟨j, hj⟩), ?_⟩
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · simp
    · funext j
      simp [j.2]

theorem injEqInProof_4 (F : E.LocalLogConditionRLeTopLeData) (k j : Fin F.S.r) : IsDeterminedBy (Zd F j) (huInProof_3 F k) := by
  intro ω ω' h
  simp only [huInProof_3, pairVariables, Prod.mk.injEq] at h
  exact congrFun h.1 j

theorem injEqGt_4 (F : E.LocalLogConditionRLeTopLeData) {j k : Fin F.S.r} (hj : j ≠ k) :
    IsDeterminedBy (fun ω => F.X.U ω j) (huInProof_3 F k) := by
  intro ω ω' h
  simp only [huInProof_3, pairVariables, Prod.mk.injEq] at h
  exact congrFun h.2 ⟨j, hj⟩

abbrev sizeZMod (F : E.LocalLogConditionRLeTopLeData) (j : Fin F.S.r) : E.w.W.M.F :=
  (E.A⁻¹ * (F.σ j).toNNReal) • entropyFiltration E.w.W fun ω => F.X.U ω j

abbrev iNotMem_2 (F : E.LocalLogConditionRLeTopLeData) : E.w.W.M.F :=
  E.spanUniv (fun j : Fin F.S.r => F.e j) (fun _ => F.S.ForAllDataFrameCondition) (fun j ω => F.X.U ω j) ⊞₂ E.A⁻¹ • spanUniv_12 F

theorem spanUnivEqSpan_4 (F : E.LocalLogConditionRLeTopLeData) : E.A⁻¹ • spanUniv_18 F = boxSum Finset.univ (sizeZMod F) := by
  unfold spanUniv_18
  rw [ZeroFreeHalfPlane.spanIdentity_3]
  congr 1
  funext j
  exact (mul_smul _ _ _).symm

theorem cartanMatrixPosDef (E : LocalResolutionData L) : 0 < E.A := by
  unfold LocalResolutionData.A
  exact Real.toNNReal_pos.2 (mul_pos E.g.hValuePos (by linarith [E.hZBound]))

theorem spanUnivIdentity_15 (F : E.LocalLogConditionRLeTopLeData) (hr : F.S.r ≠ 0) :
    F.B.firstMoment = 0 ∧ (iNotMem_2 F).firstMoment = 0 ∧ (E.A⁻¹ • spanUniv_18 F).firstMoment = 0 ∧
      conePairing (E.S.polynomialIdentity (iNotMem_2 F)) (E.S.polynomialIdentity (E.A⁻¹ • spanUniv_18 F)) = conePairing (iNotMem_2 F) (E.A⁻¹ • spanUniv_18 F) := by
  have hP := lamSubmoduleInd F
  have hZU : ∀ j : Fin F.S.r, IsUniformLocal fun ω => (Zd F j ω, F.X.U ω j) := fun j => (iffCardSubmoduleIndep.1 hP).1 j
  have hLogDerivIdealSheafIterateLePow : ∀ j : Fin F.S.r, Loc (Zd F j) := fun j => (IsUniformLocal.computableGt (hZU j)).1
  have hPullEqCover : ∀ j : Fin F.S.r, IsUniformLocal fun ω => F.X.U ω j := fun j => IsUniformLocal.snd (hZU j)
  have hLU : ∀ j : Fin F.S.r, Loc fun ω => F.X.U ω j := fun j => (hPullEqCover j).1
  have hClosedBallMembership := zeroLeComputableGt F
  have primeFactorsInProof_6 : lamInProof E.w E.sc E.matrixInProof_11 E.B F.m (E.coneAckMembershipNe F.v) :=
    ⟨F.topBound_2.1, F.topBound_2.2.1, E.g, E.logBound, E.hMulLeB, F.topBound_2.2.2.2.1⟩
  have hBN : IsPolarToInvariants F.B := E.ℛ.topInProof_2 (F.X.X 0) primeFactorsInProof_6 F.topBound_2.2.2.2.2 hClosedBallMembership
  have cardInProof_126 := Ext.isClosedMatrixCondition E.w.toExt
  have hMatrixConditionIdentity_3 : SmulBoxSpanDisjointUnionRightData {x : E.w.W.M.F | IsPolarToInvariants x} := ⟨by
      have h0 := matrixCondition (W := E.w.W)
        (Loc.rootSharpMordellConjecture (hLU ⟨0, Nat.pos_of_ne_zero hr⟩) (Z' := fun _ : MixedSampleSpace => ()) (fun _ _ _ => rfl))
      rwa [valueEqZero_20] at h0, fun c x hx => cardInProof_126.2.2 c x hx, fun x hx y hy => cardInProof_126.2.1 x y hx hy⟩
  have hLamIdentity_31 : ∀ j : Fin F.S.r, lamInProof E.w E.sc E.matrixInProof_11 E.B F.m' (F.e j) := fun j =>
    ⟨le_trans F.hOneLeM F.natAbsLeSubgroup, F.hLe_17, E.g, E.logBound, E.hMulLeB, REqIsGaloisTheory.REqIsGaloisTheory_3.subringInProof_47 F j⟩
  have commuteInProof_56 : ∀ j : Fin F.S.r, IsPolarToInvariants (E.ℛ.fractionRingAlgebraMap (F.e j) F.S.ForAllDataFrameCondition fun ω => F.X.U ω j) := fun j =>
    E.ℛ.topInProof_2 _ (hLamIdentity_31 j) F.topLe (hPullEqCover j)
  have injectiveAlgebraMap_26 : ∀ j : Fin F.S.r, IsFixedByStabilizer (fun ω => F.X.U ω j) (E.ℛ.fractionRingAlgebraMap (F.e j) F.S.ForAllDataFrameCondition fun ω => F.X.U ω j) := fun j =>
    E.ℛ.fix _ (hLamIdentity_31 j) F.topLe (hPullEqCover j)
  have hxNImpl : IsPolarToInvariants (iNotMem_2 F) :=
    hMatrixConditionIdentity_3.box _ (hMatrixConditionIdentity_3.spanInProof fun j _ => commuteInProof_56 j) _
      (hMatrixConditionIdentity_3.smul _ _ (hMatrixConditionIdentity_3.spanInProof fun j _ => hMatrixConditionIdentity_3.smul _ _ (matrixCondition (hLogDerivIdealSheafIterateLePow j))))
  have hNBound_6 : IsPolarToInvariants (E.A⁻¹ • spanUniv_18 F) :=
    hMatrixConditionIdentity_3.smul _ _ (hMatrixConditionIdentity_3.spanInProof fun j _ => hMatrixConditionIdentity_3.smul _ _ (matrixCondition (hLU j)))
  refine ⟨hBN.eNNRealLeBall, hxNImpl.eNNRealLeBall, hNBound_6.eNNRealLeBall, ?_⟩
  have hgr : ∀ i : Fin F.S.r, ∃ u' : E.w.W.M.F, QuantitativeImpl.QuantitativeCondition E.w.toSubmoduleMaskElimMaskData (sizeZMod F i) ∧ QuantitativeImpl.QuantitativeCondition E.w.toSubmoduleMaskElimMaskData u' ∧
      L2Filtration.IsOpposite (sizeZMod F i) u' ∧ L2Filtration.PairingsCancelOnSteps (sizeZMod F i) u' (iNotMem_2 F) ∧
      ∀ j ∈ Finset.univ, L2Filtration.PairingsCancelOnSteps (sizeZMod F i) u' (sizeZMod F j) := by
    intro i
    obtain ⟨u', hu', ihInProof_2, hRingHomIdentity_3, hkN⟩ :=
      ArtinLSeries.LamDenseIsDenseLamData.algebraMapMemCardIdentity (h := E.w.toSubmoduleMaskElimMaskData) (keyExpIdentityGt F i) (E.A⁻¹ * (F.σ i).toNNReal)
    have hToNNReal_10 := (submoduleMatrixIsClosed (X := E.w.W.M.F) (huInProof_3 F i)).1
    have hK : SmulBoxSpanDisjointUnionRightData {y : E.w.W.M.F | L2Filtration.PairingsCancelOnSteps (sizeZMod F i) u' y} :=
      ⟨hkN 0 hMatrixConditionIdentity_3.zero hToNNReal_10.zero, fun c x hx => ihInProof_2.smulStep hx c,
        fun x hx y hy => ihInProof_2.stepInProof hx hy⟩
    refine ⟨u', QuantitativeImpl.QuantitativeCondition.smul (QuantitativeImpl.setoidKer_2 (hLU i)) _, hu', ihInProof_2, ?_, fun j _ => ?_⟩
    · refine hK.box _ (hK.spanInProof fun j _ => ?_) _ (hK.smul _ _ (hK.spanInProof fun j _ => ?_))
      · by_cases hj : j = i
        · subst hj; exact hRingHomIdentity_3 _ (injectiveAlgebraMap_26 j)
        · exact hkN _ (commuteInProof_56 j) (IsFixedByStabilizer.mono (injectiveAlgebraMap_26 j) (injEqGt_4 F hj))
      · exact hkN _ (hMatrixConditionIdentity_3.smul _ _ (matrixCondition (hLogDerivIdealSheafIterateLePow j)))
          (hToNNReal_10.smul _ _ (IsFixedByStabilizer.mono (submoduleMatrix_3 (hLogDerivIdealSheafIterateLePow j)) (injEqInProof_4 F i j)))
    · by_cases hj : j = i
      · subst hj; exact ihInProof_2.constSmul
      · exact hkN _ (hMatrixConditionIdentity_3.smul _ _ (matrixCondition (hLU j)))
          (hToNNReal_10.smul _ _ (IsFixedByStabilizer.mono (submoduleMatrix_3 (hLU j)) (injEqGt_4 F hj)))
  choose u' hu' using hgr
  rw [spanUnivEqSpan_4 F]
  exact ArtinLSeries.LamDenseIsDenseLamData.ToListEqNilConsNeNilTheory.matrixIdentity_695 E.S Finset.univ (sizeZMod F) u' (iNotMem_2 F)
    (Finset.univ_nonempty_iff.2 ⟨⟨0, Nat.pos_of_ne_zero hr⟩⟩) fun i _ => hu' i

end UnivNonemptyIffToNNRealPosTheory

theorem localResolutionDataLeSpanUniv_4 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ F : E.LocalLogConditionRLeTopLeData, E.NeZeroSubmoduleCondition F.m F.r (E.Z ^ k')⁻¹ (E.coneAckMembershipNe F.v) →
      E.S.b F.B (E.S.isUnitIffEval (REqIsGaloisTheory_2.spanUniv_9 F ⊞₂ REqIsGaloisTheory_2.spanUniv_12 F)) + conePairing F.B (REqIsGaloisTheory_2.spanUniv_18 F) -
          E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b F.B (E.S.isUnitIffEval ((REqIsGaloisTheory_2.spanUniv_9 F ⊞₂ REqIsGaloisTheory_2.spanUniv_12 F) ⊞₂ REqIsGaloisTheory_2.spanUniv_18 F)) := by
  intro k
  obtain ⟨κ, c1, hN⟩ := REqToNNRealPosTheory.filterLeB (L := L)
  obtain ⟨k', c2, hR⟩ := matrixBound_51 (L := L) κ k
  refine ⟨0, max c1 c2, fun E hE F _ => ?_⟩
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hErrBound : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    have := E.g.hValuePos
    have : 0 < E.Z := by linarith
    positivity
  by_cases hr : F.S.r = 0
  · have h0 : REqIsGaloisTheory_2.spanUniv_18 F = 0 := by
      haveI : IsEmpty (Fin F.S.r) := by rw [hr]; infer_instance
      simp [REqIsGaloisTheory_2.spanUniv_18, boxSum, Finset.univ_eq_empty]
    rw [h0, boxEqTop, matrixEqZero]
    linarith
  obtain ⟨powBoundInProof_14, nu, minAnalyticAt⟩ := hN E (hE.mono (le_max_left _ _)) F
  obtain ⟨mBImpl, mu, toSubmoduleInProof_3, hdefImpl⟩ := UnivNonemptyIffToNNRealPosTheory.spanUnivIdentity_15 F hr
  have hA := UnivNonemptyIffToNNRealPosTheory.cartanMatrixPosDef E
  have hIntegrableGtMul_2 : ∀ y : E.w.W.M.F, E.A • (E.A⁻¹ • y) = y := fun y => by
    rw [← mul_smul, mul_inv_cancel₀ hA.ne', one_smul]
  have ex : REqIsGaloisTheory_2.spanUniv_9 F ⊞₂ REqIsGaloisTheory_2.spanUniv_12 F = E.A • UnivNonemptyIffToNNRealPosTheory.iNotMem_2 F := by
    unfold REqIsGaloisTheory_2.spanUniv_9
    rw [UnivNonemptyIffToNNRealPosTheory.iNotMem_2, boxIdentity, hIntegrableGtMul_2]
  have eyImpl : (REqIsGaloisTheory_2.spanUniv_9 F ⊞₂ REqIsGaloisTheory_2.spanUniv_12 F) ⊞₂ REqIsGaloisTheory_2.spanUniv_18 F =
      E.A • (UnivNonemptyIffToNNRealPosTheory.iNotMem_2 F ⊞₂ E.A⁻¹ • REqIsGaloisTheory_2.spanUniv_18 F) := by
    rw [boxIdentity, ← ex, hIntegrableGtMul_2]
  have hMatrixIdentity_145 : conePairing F.B (REqIsGaloisTheory_2.spanUniv_18 F) = (E.A : ℝ) * conePairing F.B (E.A⁻¹ • REqIsGaloisTheory_2.spanUniv_18 F) := by
    rw [ZeroSmulMetricSpaceTheory.matrixIdentity_2, NNReal.coe_inv, ← mul_assoc,
      mul_inv_cancel₀ (NNReal.coe_ne_zero.2 hA.ne'), one_mul]
  have hOfMulToMul : conePairing (E.S.polynomialIdentity (UnivNonemptyIffToNNRealPosTheory.iNotMem_2 F)) (E.S.polynomialIdentity (E.A⁻¹ • REqIsGaloisTheory_2.spanUniv_18 F)) -
      conePairing (UnivNonemptyIffToNNRealPosTheory.iNotMem_2 F) (E.A⁻¹ • REqIsGaloisTheory_2.spanUniv_18 F) ≤ (E.Z ^ k')⁻¹ := by
    rw [hdefImpl, sub_self]
    exact inv_nonneg.2 (pow_nonneg (by linarith) _)
  have h := hR E (hE.mono (le_max_right _ _)) F.B (UnivNonemptyIffToNNRealPosTheory.iNotMem_2 F) (E.A⁻¹ • REqIsGaloisTheory_2.spanUniv_18 F) mBImpl mu toSubmoduleInProof_3 powBoundInProof_14 nu
    minAnalyticAt hOfMulToMul
  rw [eyImpl, ex, hMatrixIdentity_145]
  exact h

end ArtinLSeries.LocalResolutionData.REqIsGaloisTheory_2.UnivNonemptyIffREqTheory

end
