module

public import P.ResidueBoxFamilies.RampProfiles.FamZMod
import P.ResidueBoxFamilies.FamilyClosenessBounds.SmulIdentity
import P.ResidueBoxFamilies.FamilyOperations.EquivArrowProdEquivProdArrow
import P.ResidueBoxFamilies.FamilyClosenessBounds.DistBound8
import P.ResidueBoxFamilies.FamilyClosenessBounds.LogBound
import P.ResidueBoxFamilies.FamilyClosenessBounds.UnivCard
import P.ResidueBoxFamilies.FamilyClosenessBounds.DistBound
import P.ResidueBoxFamilies.FamilyClosenessBounds.DistLeCard
import P.ResidueBoxFamilies.FamilyClosenessBounds.LogLePow

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates.TsubSelfAddTsubCancelRightTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.SqrtLeSqrtSqSqrtTheory

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

private def artinLSeries_68 (V : MixedSampleSpace → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (x : w.A.M.F) : w.A.M.F :=
  aevalEqRange w.A.toGaussianGeometry 2 ((x ⊞₂ (2 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (fun o => (V o).1)) ⊞₂
    (2 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (fun o => (V o).2))

private theorem submoduleMatrixGt_15 {V : MixedSampleSpace → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : IsUniformLocal V) (c : ℝ≥0) :
    IsFixedByStabilizer V (c • entropyFiltration w.A.toGaussianGeometry (fun o => (V o).1)) := by
  have hu := (LevelLift.indepGt_5 hV).1
  exact IsFixedByStabilizer.mono ((FamImpl.filterLocal (w := w) c).fix _ hu) fun ω ω' h => by simp only [h]

private theorem submoduleMatrixGt_11 {V : MixedSampleSpace → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : IsUniformLocal V) (c : ℝ≥0) :
    IsFixedByStabilizer V (c • entropyFiltration w.A.toGaussianGeometry (fun o => (V o).2)) := by
  have hu := (LevelLift.indepGt_5 hV).2.1
  exact IsFixedByStabilizer.mono ((FamImpl.filterLocal (w := w) c).fix _ hu) fun ω ω' h => by simp only [h]

private theorem distBound_269 {V : MixedSampleSpace → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : IsUniformLocal V) {x y : w.A.M.F}
    (hx : IsFixedByStabilizer V x) (hy : IsFixedByStabilizer V y) : dist (artinLSeries_68 V x) (artinLSeries_68 V y) ≤ dist x y := by
  have h1 := submoduleMatrixGt_15 (w := w) hV 2
  have h2 := submoduleMatrixGt_11 (w := w) hV 2
  have fx := ShareDistSmulTheory.submoduleMatrixGt (ShareDistSmulTheory.submoduleMatrixGt hx h1) h2
  have xEqZero := ShareDistSmulTheory.submoduleMatrixGt (ShareDistSmulTheory.submoduleMatrixGt hy h1) h2
  refine (distBound_25 (fx.impMono hV.1) (xEqZero.impMono hV.1) 2).trans ?_
  refine (distBound _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  refine (distBound _ _ _ _).trans ?_
  rw [dist_self, add_zero]

private theorem distBound_261 {V : MixedSampleSpace → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : IsUniformLocal V) {x y : w.A.M.F}
    (hx : IsFixedByStabilizer V x) (hy : IsFixedByStabilizer V y) :
    dist (artinLSeries_68 V x) (artinLSeries_68 V y) ≤
      dist (x ⊞₂ (2 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (fun o => (V o).1))
        (y ⊞₂ (2 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (fun o => (V o).1)) := by
  have h1 := submoduleMatrixGt_15 (w := w) hV 2
  have h2 := submoduleMatrixGt_11 (w := w) hV 2
  have fx := ShareDistSmulTheory.submoduleMatrixGt (ShareDistSmulTheory.submoduleMatrixGt hx h1) h2
  have xEqZero := ShareDistSmulTheory.submoduleMatrixGt (ShareDistSmulTheory.submoduleMatrixGt hy h1) h2
  refine (distBound_25 (fx.impMono hV.1) (xEqZero.impMono hV.1) 2).trans ?_
  refine (distBound _ _ _ _).trans ?_
  rw [dist_self, add_zero]

private theorem submoduleMatrix_192 {V : MixedSampleSpace → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : IsUniformLocal V) {x : w.A.M.F}
    (hx : IsFixedByStabilizer V x) : IsFixedByStabilizer V (artinLSeries_68 V x) :=
  submoduleMatrix_35 hV.1 (ShareDistSmulTheory.submoduleMatrixGt (ShareDistSmulTheory.submoduleMatrixGt hx (submoduleMatrixGt_15 (w := w) hV 2)) (submoduleMatrixGt_11 (w := w) hV 2)) 2

private theorem famIdentity_30 {a : σ → ℕ → ℝ → ℝ≥0} {θ : ℝ≥0} (hValuePos_26 : 0 < θ)
    (ζ' : ∀ α, NeZeroFamZModCellData w sc (q' α) (a α)) {V : MixedSampleSpace → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : IsUniformLocal V) :
    aevalEqRange w.A.toGaussianGeometry θ ((θ • entropyFiltration w.A.toGaussianGeometry V ⊞₂ (FamImpl.productSubmodules fun α => (ζ' α).toFamImpl).Y (fun o => (V o).2)) ⊞₂
      θ • entropyFiltration w.A.toGaussianGeometry (fun o => (V o).1)) =
      θ • entropyFiltration w.A.toGaussianGeometry (fun o => (V o).1) ⊞₂ (FamImpl.productSubmodules fun α => (ζ' α).toFamImpl).Y (fun o => (V o).2) := by
  have setoidInProof_19 : Indep (fun o => (V o).1) (fun o => (V o).2) := (LevelLift.indepGt_5 hV).2.2
  have hZu : IsUniformLocal fun o => (V o).1 := (LevelLift.indepGt_5 hV).1
  have hXLeExp : IsUniformLocal fun o => (V o).2 := (LevelLift.indepGt_5 hV).2.1
  have hFV : entropyFiltration w.A.toGaussianGeometry V = entropyFiltration w.A.toGaussianGeometry (fun o => (V o).1) ⊞₂ entropyFiltration w.A.toGaussianGeometry (fun o => (V o).2) :=
    (entropyFiltration_pair_and_orthogonal_of_indep setoidInProof_19).1
  have hSubmoduleMatrixIdentity_72 : IsFixedByStabilizer (fun o => (V o).2) ((FamImpl.productSubmodules fun α => (ζ' α).toFamImpl).Y (fun o => (V o).2)) :=
    (FamImpl.productSubmodules fun α => (ζ' α).toFamImpl).fix _ hXLeExp
  have hSubmoduleMatrixIdentity_54 : IsFixedByStabilizer (fun o => (V o).2) (θ • entropyFiltration w.A.toGaussianGeometry (fun o => (V o).2)) :=
    (FamImpl.filterLocal (w := w) θ).fix _ hXLeExp
  have hSubmoduleMatrixEqFix := ShareDistSmulTheory.submoduleMatrixGt hSubmoduleMatrixIdentity_54 hSubmoduleMatrixIdentity_72
  have i1Impl := (matrixIdentity_19 setoidInProof_19.symm hSubmoduleMatrixEqFix).2
  have i2Impl := (matrixIdentity_19 setoidInProof_19.symm hSubmoduleMatrixIdentity_72).2
  have i3Impl := (entropyFiltration_pair_and_orthogonal_of_indep (W := w.A.toGaussianGeometry) setoidInProof_19).2
  have e1 : θ • entropyFiltration w.A.toGaussianGeometry V ⊞₂ (FamImpl.productSubmodules fun α => (ζ' α).toFamImpl).Y (fun o => (V o).2) =
      θ • entropyFiltration w.A.toGaussianGeometry (fun o => (V o).1) ⊞₂ (θ • entropyFiltration w.A.toGaussianGeometry (fun o => (V o).2) ⊞₂
        (FamImpl.productSubmodules fun α => (ζ' α).toFamImpl).Y (fun o => (V o).2)) := by
    rw [hFV, boxIdentity]
    refine distDistNonnegEq ?_
    rw [matrixIdentity_4, matrixIdentity_4, matrixIdentity_4, matrixIdentity_2, matrixIdentity _ (_ ⊞₂ _), i1Impl, i3Impl, matrixIdentity, i2Impl]
    simp
  have e2 : (θ • entropyFiltration w.A.toGaussianGeometry (fun o => (V o).1) ⊞₂ (θ • entropyFiltration w.A.toGaussianGeometry (fun o => (V o).2) ⊞₂
        (FamImpl.productSubmodules fun α => (ζ' α).toFamImpl).Y (fun o => (V o).2))) ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry (fun o => (V o).1) =
      (θ + θ) • entropyFiltration w.A.toGaussianGeometry (fun o => (V o).1) ⊞₂ (θ • entropyFiltration w.A.toGaussianGeometry (fun o => (V o).2) ⊞₂
        (FamImpl.productSubmodules fun α => (ζ' α).toFamImpl).Y (fun o => (V o).2)) := by
    rw [boxMidIdentityEq (θ • entropyFiltration w.A.toGaussianGeometry (fun o => (V o).1)), distDistNonnegEq, addIdentity_5, boxMidIdentityEq]
    rw [addIdentity_5, matrixIdentity_2, matrixIdentity_2, i1Impl]
    simp
  rw [e1, e2, lamSubmoduleIdentity hZu setoidInProof_19 hSubmoduleMatrixEqFix le_add_self, add_tsub_cancel_right]
  congr 1
  have hN := CoefficientNets.YTsubAddCancelOfLeTheory.univCard_2 θ θ hValuePos_26 le_rfl (FamImpl.productSubmodules fun α => (ζ' α).toFamImpl) _ hXLeExp
  rw [tsub_self] at hN
  have hN' := dist_le_zero.1 hN
  rw [boxMidIdentityEq]
  refine hN'.trans ?_
  show (FamImpl.productSubmodules fun α => (ζ' α).toFamImpl).Y (fun o => (V o).2) ⊞₂ (0 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (fun o => id ((V o).2)) = _
  rw [RadialMetricAction.valueEqZero_3, boxEqTop]

theorem famGtCard_4 {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : σ → ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}
    (hθ₀ : (sc.T)⁻¹ ≤ θ) (hθ : θ ≤ 1) (hT : TendstoNhdsCondition sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (ζ : ∀ α, NeZeroFamZModCellData w sc (q α) (a α)) (ζ' : ∀ α, NeZeroFamZModCellData w sc (q' α) (a α)) (hζ : ∀ α, NeZeroSubmoduleZModData (ζ α))
    (hζ' : ∀ α, NeZeroSubmoduleZModData (ζ' α)) (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (hLogLePow_11 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) (_J : ∀ α, w.AtTopMeasureCondition sc (Q α) (a α)) :
    CondSuccCondition (famZMod_4 θ q' (distDistBound θ id (FamImpl.productSubmodules fun α => (ζ α).toFamImpl)))
      (FamImpl.box (FamImpl.filterLocal θ) (FamImpl.productSubmodules fun α => (ζ' α).toFamImpl)) (oneInProof sc 3 * √(Fintype.card σ)) := by
  intro V hV
  obtain ⟨hZu, hXLeExp, setoidInProof_19⟩ := LevelLift.indepGt_5 hV
  have hIndep_5 : IsUniformLocal fun o => (V o).1 := hZu
  have hCircleMapIdentity_3 : IsUniformLocal fun o => (V o).2 := hXLeExp
  have hIndepIdentity_28 : Indep (fun o => (V o).1) (fun o => (V o).2) := setoidInProof_19
  obtain ⟨hValuationEqOne, -, hDX⟩ := LevelLift.indepGt_5 (updateGt hV)
  have hIsUnitIdentity : IsUniformLocal fun o => zMod_2 (V o).1 (V o).2 := hValuationEqOne
  have hIndepEqHDX : Indep (fun o => zMod_2 (V o).1 (V o).2) (fun o => (V o).2) := hDX
  have hT0Impl : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have hValuePos_26 : 0 < θ := by
    have : (0 : ℝ) < θ := lt_of_lt_of_le (inv_pos.2 hT0Impl) hθ₀
    exact_mod_cast this
  set P := (FamImpl.productSubmodules fun α => (ζ α).toFamImpl).Y (fun o => zMod_2 (V o).1 (V o).2) with hPdef
  set P' := (FamImpl.productSubmodules fun α => (ζ' α).toFamImpl).Y (fun o => (V o).2) with hCoeffInProof_26
  set u := θ • entropyFiltration w.A.toGaussianGeometry V with hudef
  have hSubmoduleMatrixEqFam_4 : IsFixedByStabilizer (fun o => zMod_2 (V o).1 (V o).2) P := (FamImpl.productSubmodules fun α => (ζ α).toFamImpl).fix _ hIsUnitIdentity
  have hSubmoduleMatrixIdentity_129 : IsFixedByStabilizer V P := IsFixedByStabilizer.mono hSubmoduleMatrixEqFam_4 fun ω ω' h => by rw [h]
  have hSubmoduleMatrixEqFam_6 : IsFixedByStabilizer (fun o => (V o).2) P' := (FamImpl.productSubmodules fun α => (ζ' α).toFamImpl).fix _ hCircleMapIdentity_3
  have hSubmoduleMatrixIdentity_130 : IsFixedByStabilizer V P' := IsFixedByStabilizer.mono hSubmoduleMatrixEqFam_6 fun ω ω' h => by rw [h]
  have hSubmoduleMatrixEqFam_5 : IsFixedByStabilizer V u := (FamImpl.filterLocal (w := w) θ).fix V hV
  have hZModIdentity_62 : entropyFiltration w.A.toGaussianGeometry (pairVariables (fun o => zMod_2 (V o).1 (V o).2) (fun o => (V o).2)) =
      entropyFiltration w.A.toGaussianGeometry (fun o => zMod_2 (V o).1 (V o).2) ⊞₂ entropyFiltration w.A.toGaussianGeometry (fun o => (V o).2) :=
    (entropyFiltration_pair_and_orthogonal_of_indep hIndepEqHDX).1
  have hsh : entropyFiltration w.A.toGaussianGeometry (pairVariables (fun o => zMod_2 (V o).1 (V o).2) (fun o => (V o).2)) =
      entropyFiltration w.A.toGaussianGeometry V := zModIdentity_188 V
  have hip := matrixIdentity_19 (W := w.A.toGaussianGeometry) hIndepEqHDX hSubmoduleMatrixEqFam_4
  have hFV : entropyFiltration w.A.toGaussianGeometry V =
      entropyFiltration w.A.toGaussianGeometry (fun o => (V o).1) ⊞₂ entropyFiltration w.A.toGaussianGeometry (fun o => (V o).2) := (entropyFiltration_pair_and_orthogonal_of_indep hIndepIdentity_28).1
  have hM : (P ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry (fun o => id (zMod_2 (V o).1 (V o).2))) ⊞₂
      θ • entropyFiltration w.A.toGaussianGeometry (fun o => (V o).2) = u ⊞₂ P := by
    have e : (fun o => id (zMod_2 (V o).1 (V o).2)) = fun o => zMod_2 (V o).1 (V o).2 := rfl
    rw [e, distDistNonnegEq, ← boxIdentity, ← hZModIdentity_62, hsh, boxMidIdentityEq]
    rw [← boxIdentity, ← hZModIdentity_62, matrixIdentity_2, matrixIdentity_2, matrixIdentity_2, hip.1, hip.2]
    simp
  show dist (aevalEqRange w.A.toGaussianGeometry θ (artinLSeries_68 V ((P ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry
      (fun o => id (zMod_2 (V o).1 (V o).2))) ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry (fun o => (V o).2)) ⊞₂
      θ • entropyFiltration w.A.toGaussianGeometry (fun o => (V o).1))) (θ • entropyFiltration w.A.toGaussianGeometry (fun o => (V o).1) ⊞₂ P') ≤ _
  rw [hM]
  have hinj : Function.Injective fun x : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => (x.1, x.2) :=
    fun x y h => by simpa using h
  have hPolynomialEqZero_2 : artinLSeries_68 V ((2 : ℝ≥0) • u) = (2 : ℝ≥0) • u := by
    have e : (2 : ℝ≥0) • u = (FamImpl.box (FamImpl.filterLocal (w := w) (2 * θ)) (FamImpl.filterLocal (w := w) (2 * θ))).Y V := by
      show _ = (2 * θ) • entropyFiltration w.A.toGaussianGeometry (fun o => (V o).1) ⊞₂ (2 * θ) • entropyFiltration w.A.toGaussianGeometry (fun o => (V o).2)
      rw [hudef, smul_smul, hFV, boxIdentity]
    rw [e]
    exact hZSubmoduleMatrixEq 2 hinj _ V hV hIndepIdentity_28 ((FamImpl.filterLocal (w := w) (2 * θ)).fix _ hIndep_5)
      ((FamImpl.filterLocal (w := w) (2 * θ)).fix _ hCircleMapIdentity_3) ((FamImpl.filterLocal (w := w) (2 * θ)).mean _ hIndep_5)
      ((FamImpl.filterLocal (w := w) (2 * θ)).mean _ hCircleMapIdentity_3) rfl
  have hArtinLSeriesIdentity_7 : artinLSeries_68 V ((2 : ℝ≥0) • P') = (2 : ℝ≥0) • P' := by
    have e : (2 : ℝ≥0) • P' = (FamilyOperations.comapSubmodule Prod.snd FamilyOperations.toFunInvFunMap
        (FamImpl.smul (2 : ℝ≥0) (FamImpl.productSubmodules fun α => (ζ' α).toFamImpl))).Y V := rfl
    rw [e]
    exact hZSubmoduleMatrixEq 2 hinj _ V hV hIndepIdentity_28 (MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 _)
      ((FamImpl.smul (2 : ℝ≥0) (FamImpl.productSubmodules fun α => (ζ' α).toFamImpl)).fix _ hCircleMapIdentity_3) L2Filtration.valueEqZero_6
      ((FamImpl.smul (2 : ℝ≥0) (FamImpl.productSubmodules fun α => (ζ' α).toFamImpl)).mean _ hCircleMapIdentity_3) (xIdentity _).symm
  have h2u : IsFixedByStabilizer V ((2 : ℝ≥0) • u) := (submoduleMatrixIsClosed V).1.smul 2 u hSubmoduleMatrixEqFam_5
  have hValueNeZero_24 : IsFixedByStabilizer V ((2 : ℝ≥0) • P) := (submoduleMatrixIsClosed V).1.smul 2 P hSubmoduleMatrixIdentity_129
  have hNaiveHeightEqLog : IsFixedByStabilizer V ((2 : ℝ≥0) • P') := (submoduleMatrixIsClosed V).1.smul 2 P' hSubmoduleMatrixIdentity_130
  have isHomogeneousGt : IsFixedByStabilizer V (u ⊞₂ P) := ShareDistSmulTheory.submoduleMatrixGt hSubmoduleMatrixEqFam_5 hSubmoduleMatrixIdentity_129
  have hmid := midIdentity_11 u P
  have ha : dist (artinLSeries_68 V (u ⊞₂ P)) ((2 : ℝ≥0) • u) ≤
      dist (IsCompleteCAT0.mid ((2 : ℝ≥0) • u) ((2 : ℝ≥0) • P)) ((2 : ℝ≥0) • u) := by
    rw [← hmid]
    conv_lhs => rw [← hPolynomialEqZero_2]
    exact distBound_269 hV isHomogeneousGt h2u
  have hb : dist (artinLSeries_68 V (u ⊞₂ P)) (artinLSeries_68 V ((2 : ℝ≥0) • P)) ≤
      dist (IsCompleteCAT0.mid ((2 : ℝ≥0) • u) ((2 : ℝ≥0) • P)) ((2 : ℝ≥0) • P) := by
    rw [← hmid]
    exact distBound_269 hV isHomogeneousGt hValueNeZero_24
  have hcnImpl := distLeCard_23 hT ζ ζ' hζ hζ' hq hQ hLogLePow_11 _J hV
  have hBaseMembership : dist (artinLSeries_68 V ((2 : ℝ≥0) • P)) ((2 : ℝ≥0) • P') ≤ 2 * (√(Fintype.card σ) * oneInProof sc 2) := by
    have e3Impl : dist ((2 : ℝ≥0) • P ⊞₂ (2 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (fun o => (V o).1))
        ((2 : ℝ≥0) • P' ⊞₂ (2 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (fun o => (V o).1)) =
        2 * dist (P ⊞₂ entropyFiltration w.A.toGaussianGeometry (fun o => (V o).1)) (P' ⊞₂ entropyFiltration w.A.toGaussianGeometry (fun o => (V o).1)) := by
      rw [← boxIdentity, ← boxIdentity, RadialMetricAction.distIdentity]
      norm_num
    calc dist (artinLSeries_68 V ((2 : ℝ≥0) • P)) ((2 : ℝ≥0) • P')
        = dist (artinLSeries_68 V ((2 : ℝ≥0) • P)) (artinLSeries_68 V ((2 : ℝ≥0) • P')) := by rw [hArtinLSeriesIdentity_7]
      _ ≤ _ := distBound_261 hV hValueNeZero_24 hNaiveHeightEqLog
      _ = _ := e3Impl
      _ ≤ _ := by linarith
  have hdc := distBound_210 hθ ζ ζ' hζ hζ' hV
  have hd : dist ((2 : ℝ≥0) • u) ((2 : ℝ≥0) • P) ≤ dist ((2 : ℝ≥0) • u) ((2 : ℝ≥0) • P') +
      2 * √(6 * Fintype.card σ / sc.T) := by
    rw [RadialMetricAction.distIdentity, RadialMetricAction.distIdentity]
    push_cast
    linarith
  have hε₁ : 0 ≤ 2 * (√(Fintype.card σ) * oneInProof sc 2) :=
    mul_nonneg zero_le_two (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hT0Impl.le _))
  have hε₂ : 0 ≤ 2 * √(6 * Fintype.card σ / sc.T) := mul_nonneg zero_le_two (Real.sqrt_nonneg _)
  have hsq := distBound_246 hε₁ hε₂ ha hb hBaseMembership hd
  rw [← midIdentity_11 u P'] at hsq
  rw [← famIdentity_30 hValuePos_26 ζ' hV]
  have hSubmoduleMatrixIdentity_85 : IsFixedByStabilizer V (artinLSeries_68 V (u ⊞₂ P) ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry (fun o => (V o).1)) :=
    ShareDistSmulTheory.submoduleMatrixGt (submoduleMatrix_192 hV isHomogeneousGt) (submoduleMatrixGt_15 (w := w) hV θ)
  have huF : IsFixedByStabilizer V ((u ⊞₂ P') ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry (fun o => (V o).1)) :=
    ShareDistSmulTheory.submoduleMatrixGt (ShareDistSmulTheory.submoduleMatrixGt hSubmoduleMatrixEqFam_5 hSubmoduleMatrixIdentity_130) (submoduleMatrixGt_15 (w := w) hV θ)
  refine (distBound_25 (hSubmoduleMatrixIdentity_85.impMono hV.1) (huF.impMono hV.1) θ).trans ?_
  refine (distBound _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  have heightLeFinrank := distLeCard_24 hθ hT ζ' hζ' hq hQ hLogLePow_11 _J hV
  have hd2Impl : dist ((2 : ℝ≥0) • u) ((2 : ℝ≥0) • P') ≤ 2 * √(6 * Fintype.card σ * (sc.T ^ (1 / 1000 : ℝ) + 1)) := by
    rw [RadialMetricAction.distIdentity]
    push_cast
    linarith
  refine le_trans ?_ (logLePow_12 hT (Nat.cast_nonneg _) hd2Impl dist_nonneg)
  exact Real.le_sqrt_of_sq_le hsq

end ArtinLSeries.ResidueFamilyEstimates.TsubSelfAddTsubCancelRightTheory
