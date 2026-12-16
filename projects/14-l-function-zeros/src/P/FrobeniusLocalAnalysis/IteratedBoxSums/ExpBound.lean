module

public import P.FrobeniusLocalAnalysis.IteratedBoxSums.ToNNRealUniv
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.SubmoduleMatrix
public import P.GaloisReductionEstimates.LocalResidueTowers.FinrankBoundGt
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.LogPos
public import P.GaloisReductionEstimates.CoordinateRenamings.LocUnfold
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.REqIsGaloisTheory_2
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ExportDependsOnTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace DistLeIntegrableOneAddNormTheory

theorem zMod_8 (w : QuantitativeImpl.PairMemDomUpperData L) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {T : MixedSampleSpace → Γ} {T' : MixedSampleSpace → Δ}
    (hT : IsUniformLocal (pairVariables T T')) {x y z : w.W.M.F} (hx : IsFixedByStabilizer T x) (hy : IsFixedByStabilizer T y) (hz : IsFixedByStabilizer T' z)
    (hxNImpl : IsPolarToInvariants x) (minpolyInProof_4 : IsPolarToInvariants y) (integerInProof_16 : IsPolarToInvariants z) (h0 : IsPolarToInvariants (0 : w.W.M.F)) :
    (x ⊞₂ z) ⊞₂ y = x ⊞₂ (y ⊞₂ z) := by
  have pairIdentity : IsFixedByStabilizer T' (0 : w.W.M.F) := fun g _ => valueEqZero_4 g
  have e1 := (ArtinLSeries.IsGaloisProdCongrTheory.submoduleMatrix_18 w hT hx hy hz pairIdentity hxNImpl minpolyInProof_4 integerInProof_16 h0).1
  have e2 := (ArtinLSeries.IsGaloisProdCongrTheory.submoduleMatrix_18 w hT hx hy pairIdentity hz hxNImpl minpolyInProof_4 h0 integerInProof_16).1
  rw [boxEqTop, boxEqTop] at e1
  rw [boxEqTop, xIdentity] at e2
  rw [e1, ← e2]

theorem toFunInvFun_29 {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {a : MixedSampleSpace → A} {b : MixedSampleSpace → B}
    {c : MixedSampleSpace → C} (h : IsUniformLocal fun ω => (a ω, b ω, c ω)) : IsUniformLocal (pairVariables a c) := by
  let e : A × (B × C) ≃ (A × C) × B :=
    { toFun := fun x => ((x.1, x.2.2), x.2.1)
      invFun := fun y => (y.1.1, (y.2, y.1.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h2 : IsUniformLocal (pairVariables (pairVariables a c) b) := h.comp (uniqueApplySymmApply e)
  exact IsUniformLocal.computableGt h2

theorem toFunInvFunGt_5 (h : SubmoduleMaskElimMaskData L) {ι : Type} [Fintype ι] [DecidableEq ι] {Γ Δ : ι → Type}
    [∀ j, Fintype (Γ j)] [∀ j, Fintype (Δ j)] (Z : ∀ j, MixedSampleSpace → Γ j) (Z' : ∀ j, MixedSampleSpace → Δ j)
    (hZImpl : IsUniformLocal (pairVariables (fun ω j => Z j ω) (fun ω j => Z' j ω))) (t : ι → ℝ≥0) :
    ZeroFreeHalfPlane.normLeBoundedContinuousFunction h.W (fun j => pairVariables (Z j) (Z' j)) t = ZeroFreeHalfPlane.normLeBoundedContinuousFunction h.W Z t ⊞₂ ZeroFreeHalfPlane.normLeBoundedContinuousFunction h.W Z' t := by
  let e : ((∀ j, Γ j) × (∀ j, Δ j)) ≃ ∀ j, Γ j × Δ j :=
    { toFun := fun p j => (p.1 j, p.2 j)
      invFun := fun f => (fun j => (f j).1, fun j => (f j).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hP : IsUniformLocal fun ω j => pairVariables (Z j) (Z' j) ω := hZImpl.comp (uniqueApplySymmApply e)
  have hP' := iffCardSubmoduleIndep.1 hP
  exact ZeroFreeHalfPlane.Field.QuantitativeImpl.haveIToExtGt Z Z' hP'.2 (fun j => IsUniformLocal.pEqZero (hP'.1 j)) t

end DistLeIntegrableOneAddNormTheory

namespace DistLeIntegrableOneAddNormTheory

theorem spanUnivIdentity_16 (E : LocalResolutionData L) (F : E.LocalLogConditionRLeTopLeData) :
    (spanUniv_9 F ⊞₂ spanUniv_12 F) ⊞₂ spanUniv_18 F = (spanUniv_9 F ⊞₂ F.spanUniv_14) ⊞₂ spanUniv_18 F := by
  have hfr := F.X.matrixZModZModGt F.S.r le_rfl
  have evalInProof_31 : IsUniformLocal (pairVariables (fun ω (j : Fin F.S.r) => F.X.X' j ω) F.X.U) := toFunInvFun_29 hfr
  let κ : (Fin F.S.r → expIdentity E.w.D F.S.ForAllDataFrameCondition) → ∀ j : Fin F.S.r, expIdentity E.w.D (F.S.N j) :=
    fun u j => -LocalImpl.ZeroEmodSubEmodTheory.expIdentity_12 (F.S.N j) (u j)
  have hZU : IsUniformLocal (pairVariables (fun ω (j : Fin F.S.r) => Zd F j ω) F.X.U) := by
    have h := evalInProof_31.addGt κ
    have e : (fun ω (j : Fin F.S.r) => Zd F j ω) =
        fun ω => (fun j : Fin F.S.r => F.X.X' j ω) + κ (F.X.U ω) := by
      funext ω j
      simp only [Zd, κ, Pi.add_apply, sub_eq_add_neg]
    rw [e]
    exact h
  have hCardEqCardLeUniv_2 := hZU.swap
  have hUX := evalInProof_31.swap
  have extInProof : ∀ j : Fin F.S.r, IsUniformLocal fun ω => F.X.U ω j := (iffCardSubmoduleIndep.1 hUX.computableGt).1
  have hZ1 : ∀ j : Fin F.S.r, IsUniformLocal (Zd F j) := (iffCardSubmoduleIndep.1 hZU.computableGt).1
  have hX1 : ∀ j : Fin F.S.r, IsUniformLocal (F.X.X' j) := (iffCardSubmoduleIndep.1 evalInProof_31.computableGt).1
  have cardInProof_126 := Ext.isClosedMatrixCondition E.w.toExt
  have h0 : IsPolarToInvariants (0 : E.w.W.M.F) := by
    have h := matrixCondition (W := E.w.W) (Loc.rootSharpMordellConjecture hUX.computableGt.1 (Z' := fun _ : MixedSampleSpace => ()) (fun _ _ _ => rfl))
    rwa [valueEqZero_20] at h
  have hMatrixConditionIdentity_3 : SmulBoxSpanDisjointUnionRightData {x : E.w.W.M.F | IsPolarToInvariants x} :=
    ⟨h0, fun c x hx => cardInProof_126.2.2 c x hx, fun x hx y hy => cardInProof_126.2.1 x y hx hy⟩
  have hHP_7 := (submoduleMatrixIsClosed (X := E.w.W.M.F) F.X.U).1
  have hHP_6 := (submoduleMatrixIsClosed (X := E.w.W.M.F) fun ω (j : Fin F.S.r) => Zd F j ω).1
  have hHP_5 := (submoduleMatrixIsClosed (X := E.w.W.M.F) fun ω (j : Fin F.S.r) => F.X.X' j ω).1
  have hfU : IsFixedByStabilizer F.X.U (spanUniv_18 F) := hHP_7.spanInProof fun j _ =>
    hHP_7.smul _ _ (IsFixedByStabilizer.mono (submoduleMatrix_3 (extInProof j).1) fun ω ω' h => congrFun h j)
  have hnU : IsPolarToInvariants (spanUniv_18 F) := hMatrixConditionIdentity_3.spanInProof fun j _ => hMatrixConditionIdentity_3.smul _ _ (matrixCondition (extInProof j).1)
  have hLinearIndependentEqBy_3 : IsFixedByStabilizer (fun ω (j : Fin F.S.r) => Zd F j ω) (spanUniv_12 F) := hHP_6.spanInProof fun j _ =>
    hHP_6.smul _ _ (IsFixedByStabilizer.mono (submoduleMatrix_3 (hZ1 j).1) fun ω ω' h => congrFun h j)
  have hZModDistinct : IsPolarToInvariants (spanUniv_12 F) := hMatrixConditionIdentity_3.spanInProof fun j _ => hMatrixConditionIdentity_3.smul _ _ (matrixCondition (hZ1 j).1)
  have hfX : IsFixedByStabilizer (fun ω (j : Fin F.S.r) => F.X.X' j ω) F.spanUniv_14 := hHP_5.spanInProof fun j _ =>
    hHP_5.smul _ _ (IsFixedByStabilizer.mono (submoduleMatrix_3 (hX1 j).1) fun ω ω' h => congrFun h j)
  have hNLeX : IsPolarToInvariants F.spanUniv_14 := hMatrixConditionIdentity_3.spanInProof fun j _ => hMatrixConditionIdentity_3.smul _ _ (matrixCondition (hX1 j).1)
  have hm1 : 1 ≤ F.m' := le_trans F.hOneLeM F.natAbsLeSubgroup
  have initInProof_2 : ∀ j, ArtinLSeries.lamInProof E.w E.sc E.matrixInProof_11 E.B F.m' (F.e j) :=
    fun j => ⟨hm1, F.hLe_17, E.g, E.logBound, E.hMulLeB, REqIsGaloisTheory.REqIsGaloisTheory_3.subringInProof_47 F j⟩
  have hfu : IsFixedByStabilizer F.X.U (spanUniv_9 F) := hHP_7.smul _ _ (hHP_7.spanInProof fun j _ =>
    IsFixedByStabilizer.mono (E.ℛ.fix (fun ω => F.X.U ω j) (initInProof_2 j) F.topLe (extInProof j)) fun ω ω' h => congrFun h j)
  have hnuImpl : IsPolarToInvariants (spanUniv_9 F) := hMatrixConditionIdentity_3.smul _ _ (hMatrixConditionIdentity_3.spanInProof fun j _ =>
    E.ℛ.topInProof_2 (fun ω => F.X.U ω j) (initInProof_2 j) F.topLe (extInProof j))
  have eL : (spanUniv_9 F ⊞₂ spanUniv_12 F) ⊞₂ spanUniv_18 F = spanUniv_9 F ⊞₂ (spanUniv_18 F ⊞₂ spanUniv_12 F) :=
    zMod_8 E.w hCardEqCardLeUniv_2 hfu hfU hLinearIndependentEqBy_3 hnuImpl hnU hZModDistinct h0
  have eRImpl : (spanUniv_9 F ⊞₂ F.spanUniv_14) ⊞₂ spanUniv_18 F = spanUniv_9 F ⊞₂ (spanUniv_18 F ⊞₂ F.spanUniv_14) :=
    zMod_8 E.w hUX hfu hfU hfX hnuImpl hnU hNLeX h0
  let t : Fin F.S.r → ℝ≥0 := fun j => (F.σ j).toNNReal
  have hk : ∀ j : Fin F.S.r, entropyFiltration E.w.W (pairVariables (fun ω => F.X.U ω j) (Zd F j)) =
      entropyFiltration E.w.W (pairVariables (fun ω => F.X.U ω j) (F.X.X' j)) := by
    intro j
    unfold entropyFiltration
    congr 2
    refine Setoid.ext fun ω ω' => ?_
    simp only [Setoid.ker_def, pairVariables, Prod.mk.injEq, Zd]
    constructor
    · rintro ⟨h1, h2⟩
      rw [h1] at h2
      exact ⟨h1, sub_left_inj.1 h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rw [h1, h2]⟩
  have mZ := toFunInvFunGt_5 E.w.toSubmoduleMaskElimMaskData (fun j ω => F.X.U ω j) (Zd F) hCardEqCardLeUniv_2 t
  have gMemIdeal := toFunInvFunGt_5 E.w.toSubmoduleMaskElimMaskData (fun j ω => F.X.U ω j) (fun j : Fin F.S.r => F.X.X' j) hUX t
  have matrixSumApply : ZeroFreeHalfPlane.normLeBoundedContinuousFunction E.w.W (fun j => pairVariables (fun ω => F.X.U ω j) (Zd F j)) t =
      ZeroFreeHalfPlane.normLeBoundedContinuousFunction E.w.W (fun j : Fin F.S.r => pairVariables (fun ω => F.X.U ω j) (F.X.X' j)) t := by
    unfold ZeroFreeHalfPlane.normLeBoundedContinuousFunction
    congr 1
    funext j
    rw [hk j]
  have mulBoundInProof_3 : spanUniv_18 F ⊞₂ spanUniv_12 F = spanUniv_18 F ⊞₂ F.spanUniv_14 :=
    calc spanUniv_18 F ⊞₂ spanUniv_12 F = ZeroFreeHalfPlane.normLeBoundedContinuousFunction E.w.W (fun j => pairVariables (fun ω => F.X.U ω j) (Zd F j)) t := mZ.symm
      _ = ZeroFreeHalfPlane.normLeBoundedContinuousFunction E.w.W (fun j : Fin F.S.r => pairVariables (fun ω => F.X.U ω j) (F.X.X' j)) t := matrixSumApply
      _ = spanUniv_18 F ⊞₂ F.spanUniv_14 := gMemIdeal
  rw [eL, eRImpl, mulBoundInProof_3]

end DistLeIntegrableOneAddNormTheory

theorem expBound_42 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ F : E.LocalLogConditionRLeTopLeData, E.NeZeroSubmoduleCondition F.m F.r (E.Z ^ k')⁻¹ (E.coneAckMembershipNe F.v) →
      E.S.b F.B (E.S.isUnitIffEval ((REqIsGaloisTheory_2.spanUniv_9 F ⊞₂ REqIsGaloisTheory_2.spanUniv_12 F) ⊞₂ REqIsGaloisTheory_2.spanUniv_18 F)) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.isUnitIffEval ((REqIsGaloisTheory_2.spanUniv_9 F ⊞₂ F.spanUniv_14) ⊞₂ REqIsGaloisTheory_2.spanUniv_18 F)) := by
  intro k
  refine ⟨0, 0, fun E _ F _ => ?_⟩
  rw [DistLeIntegrableOneAddNormTheory.spanUnivIdentity_16 E F]
  have hβ : 0 ≤ E.g.β := E.g.hValuePos.le
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hnn : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_nonneg hβ (inv_nonneg.2 (pow_nonneg (by linarith) _))
  linarith

end ArtinLSeries.LocalResolutionData.REqIsGaloisTheory_2

end
