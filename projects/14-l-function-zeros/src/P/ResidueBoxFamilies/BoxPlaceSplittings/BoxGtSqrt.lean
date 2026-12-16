module

public import P.ResidueBoxFamilies.BoxPlaceSplittings.ArtinLSeries
public import P.ResidueBoxFamilies.FamilyClosenessBounds.SmulIdentity
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SpanIdentity
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Surjective
public import P.ResidueBoxFamilies.BoxPlaceSplittings.Small
public import P.ResidueBoxFamilies.BoxPlaceSplittings.DistBound3
public import P.ResidueBoxFamilies.BoxPlaceSplittings.ElimInr

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.BoxStTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxShearEstimates.RangeEqTopOfSurjectiveEvalAddTheory

theorem submoduleMatrixGtSpan {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ ι : Type} {Z : MixedSampleSpace → Γ} (s : Finset ι) (u : ι → w.A.M.F)
    (hu : ∀ i ∈ s, IsFixedByStabilizer Z (u i)) : IsFixedByStabilizer Z (boxSum s u) := by
  unfold boxSum
  have key : ∀ l : List ι, (∀ i ∈ l, IsFixedByStabilizer Z (u i)) → IsFixedByStabilizer Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _; exact ArtinLSeries.ResidueFamilyEstimates.InvLeInvMulLtMulTheory.submoduleMatrix_12 Z
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact (submoduleMatrixIsClosed Z).1.box _ (h a (by simp)) _ (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem injectiveGt_15 {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype rInProof_4] (e : InjectiveElimCondition Pl rInProof_4 σ) {q' : σ → ℕ} :
    Function.Injective fun X : Box q' => (e.boxInProof_4 X, e.mvPowerSeries_5 X) := by
  intro X Y h
  simp only [Prod.mk.injEq] at h
  funext α
  by_cases hα : e.BoxCondition_3 α
  · simpa [InjectiveElimCondition.mvPowerSeries_5, hα] using congrFun h.2 α
  · simpa [InjectiveElimCondition.boxInProof_4, hα] using congrFun h.1 α

theorem boxGtSqrt {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype rInProof_4] {e : InjectiveElimCondition Pl rInProof_4 σ} {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.matrixInProof_10 a q α)] [∀ α, NeZero (e.matrixInProof_10 a Q α)] (ha : e.SignIdentityWittVectorCondition a q) (fixInProof_2 : e.SignIdentityWittVectorCondition a Q) (ha2Impl : a ≤ 2)
    (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) (hlo : 3 ≤ sc.lo) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi)
    (hwH : (wi : ℝ) ≤ Hn) (hHn : 1 ≤ Hn) (hMatrixBound : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (hJImpl : 4 ≤ J)
    (boxInProof_31 : ∀ π, Hn * sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (hLogLePow_11 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {st' : σ → ℕ → ℝ → ℝ≥0}
    (J' : ∀ α, w.AtTopMeasureCondition sc (e.matrixInProof_10 a Q α) (st' α)) (famZMod_32 : ∀ π, w.AtTopMeasureCondition sc (Q (e.lo π)) (st' (e.lo π))) :
    CondSuccCondition (distDistBound 1 e.boxInProof_4 (famBox_6 e fixInProof_2 (fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (fun π => (famZMod_32 π).toNeZeroSubmoduleZModDigitsData.toFamImpl)))
      (distDistBound 1 e.boxInProof_4 (FamImpl.productSubmodules fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl))
      (ResidueFamilyEstimates.oneInProof sc 2 * Real.sqrt (Fintype.card σ)) := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have subringInProof_502 : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    have h := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    exact_mod_cast (show Fintype.card Pl ≤ Fintype.card σ by omega)
  have hσ1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card σ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos)
  have hErrBound : (Fintype.card Pl : ℝ) * ResidueFamilyEstimates.oneInProof sc 1 ≤ ResidueFamilyEstimates.oneInProof sc 2 := by
    have e1 : ResidueFamilyEstimates.oneInProof sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by unfold ResidueFamilyEstimates.oneInProof; norm_num
    have e2 : ResidueFamilyEstimates.oneInProof sc 2 = sc.T ^ (-(1 / 9 : ℝ)) := by unfold ResidueFamilyEstimates.oneInProof; norm_num
    rw [e1, e2]
    calc (Fintype.card Pl : ℝ) * sc.T ^ (-(1 / 3 : ℝ)) ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-(1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_right (subringInProof_502.trans hσ) (Real.rpow_nonneg hT0Impl.le _)
      _ = sc.T ^ ((1 / 1000 : ℝ) + -(1 / 3)) := (Real.rpow_add hT0Impl _ _).symm
      _ ≤ sc.T ^ (-(1 / 9 : ℝ)) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hUnfoldIdentity_2 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 2 := Real.rpow_nonneg hT0Impl.le _
  have hfin : (Fintype.card Pl : ℝ) * ResidueFamilyEstimates.oneInProof sc 1 ≤ ResidueFamilyEstimates.oneInProof sc 2 * Real.sqrt (Fintype.card σ) :=
    hErrBound.trans (le_mul_of_one_le_right hUnfoldIdentity_2 hσ1)
  have hP := FIdHframeTheory.boxFamBox fixInProof_2 (fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (fun π => (famZMod_32 π).toNeZeroSubmoduleZModDigitsData.toFamImpl)
    (e₁ := ResidueFamilyEstimates.oneInProof sc 1) (Real.rpow_nonneg hT0Impl.le _)
    (fun X hX π => StCoprimeOneLeftTheory.distBound_208 ha fixInProof_2 ha2Impl hT hlo hσ hw hwH hHn hMatrixBound hJImpl boxInProof_31 hQ hLogLePow_11 J' famZMod_32 X hX π)
  intro X hX
  exact (hP X hX).trans hfin

theorem boxGtSqrt_2 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype rInProof_4] {e : InjectiveElimCondition Pl rInProof_4 σ} {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.matrixInProof_10 a q α)] [∀ α, NeZero (e.matrixInProof_10 a Q α)] (ha : e.SignIdentityWittVectorCondition a q) (fixInProof_2 : e.SignIdentityWittVectorCondition a Q) (ha2Impl : a ≤ 2)
    (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi)
    (hwH : (wi : ℝ) ≤ Hn) (hHn : 1 ≤ Hn) (hMatrixBound : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (hJImpl : 4 ≤ J)
    (boxInProof_31 : ∀ π, Hn * sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (hLogLePow_11 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {st' : σ → ℕ → ℝ → ℝ≥0}
    (J' : ∀ α, w.AtTopMeasureCondition sc (e.matrixInProof_10 a Q α) (st' α)) (famZMod_32 : ∀ π, w.AtTopMeasureCondition sc (Q (e.lo π)) (st' (e.lo π))) :
    CondSuccCondition (toExtLeMatrix 1 e.boxInProof_4 e.mvPowerSeries_5 (FamImpl.productSubmodules fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl))
      (FamImpl.productSubmodules fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl)
      (ResidueFamilyEstimates.oneInProof sc 2 * Real.sqrt (Fintype.card σ)) := by
  classical
  intro X hX
  have hXc : ∀ α, IsUniformLocal fun o => X o α := (iffCardSubmoduleIndep.1 hX).1
  have hXI : MutuallyIndependent fun α o => X o α := (iffCardSubmoduleIndep.1 hX).2
  set u : σ → w.A.M.F := fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y fun o => X o α with hu
  have hSubmoduleMatrixEqFix_2 : ∀ α, IsFixedByStabilizer (fun o => X o α) (u α) := fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl.fix _ (hXc α)
  have isUnitSubmoduleSubfield : ∀ α, IsPolarToInvariants (u α) := fun α => matrixCondition_4 w.A.prod ((J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl.mean _ (hXc α))
  obtain ⟨K, hK, hKMembership_3, hKN⟩ := matrixConditionMembership hXI (x := u) fun α => ⟨isUnitSubmoduleSubfield α, hSubmoduleMatrixEqFix_2 α⟩
  have hy : (FamImpl.productSubmodules fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y X =
      boxSum (Finset.univ.filter fun α => ¬ e.BoxCondition_3 α) u ⊞₂ boxSum (Finset.univ.filter fun α => e.BoxCondition_3 α) u := by
    have hU : (Finset.univ : Finset σ) =
        (Finset.univ.filter fun α => ¬ e.BoxCondition_3 α) ∪ Finset.univ.filter fun α => e.BoxCondition_3 α := by
      ext α; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and]; tauto
    show boxSum Finset.univ u = _
    rw [← hK.spanIdentity_29 (Finset.disjoint_filter.2 fun _ _ h h' => h h') fun i _ => hKMembership_3 i]
    exact congrArg (boxSum · u) hU
  have hm : ∀ T : Finset σ, (boxSum T u).firstMoment = 0 := fun T => IsPolarToInvariants.eNNRealLeBall (hKN _ (hK.spanMembership fun i _ => hKMembership_3 i))
  have hsplit : IsUniformLocal (pairVariables (fun o (i : {α // ¬ e.BoxCondition_3 α}) => X o i) (fun o (i : {α // ¬¬ e.BoxCondition_3 α}) => X o i)) :=
    ExportDependsOnTheory.submoduleIndep hX (Equiv.piEquivPiSubtypeProd (fun α => ¬ e.BoxCondition_3 α) fun α => ZMod (e.matrixInProof_10 a Q α))
  have hI : Indep (fun o => e.boxInProof_4 (X o)) (fun o => e.mvPowerSeries_5 (X o)) := by
    refine (indepIff.1 hsplit).2.2.mono (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · funext α; by_cases hα : e.BoxCondition_3 α
      · simp [InjectiveElimCondition.boxInProof_4, hα]
      · simpa [InjectiveElimCondition.boxInProof_4, hα] using congrFun h ⟨α, hα⟩
    · funext α; by_cases hα : e.BoxCondition_3 α
      · simpa [InjectiveElimCondition.mvPowerSeries_5, hα] using congrFun h ⟨α, not_not.2 hα⟩
      · simp [InjectiveElimCondition.mvPowerSeries_5, hα]
  have hx : IsFixedByStabilizer (fun o => e.boxInProof_4 (X o)) (boxSum (Finset.univ.filter fun α => ¬ e.BoxCondition_3 α) u) :=
    submoduleMatrixGtSpan _ u fun α hα => (hSubmoduleMatrixEqFix_2 α).mono fun ω ω' h => by
      have hα' : ¬ e.BoxCondition_3 α := (Finset.mem_filter.1 hα).2
      simpa [InjectiveElimCondition.boxInProof_4, hα'] using congrFun h α
  have hx' : IsFixedByStabilizer (fun o => e.mvPowerSeries_5 (X o)) (boxSum (Finset.univ.filter fun α => e.BoxCondition_3 α) u) :=
    submoduleMatrixGtSpan _ u fun α hα => (hSubmoduleMatrixEqFix_2 α).mono fun ω ω' h => by
      have hα' : e.BoxCondition_3 α := (Finset.mem_filter.1 hα).2
      simpa [InjectiveElimCondition.mvPowerSeries_5, hα'] using congrFun h α
  rw [hZSubmoduleMatrixEq 1 (injectiveGt_15 e) _ X hX hI hx hx' (hm _) (hm _) hy, dist_self]
  exact mul_nonneg (Real.rpow_nonneg (le_trans (by positivity) hT.1) _)
    (Real.sqrt_nonneg _)

end ArtinLSeries.BoxShearEstimates.BoxStTheory
