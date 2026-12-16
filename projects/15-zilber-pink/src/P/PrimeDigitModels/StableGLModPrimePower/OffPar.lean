module

public import P.PrimeDigitModels.StableGLModPrimePower.BEvalAddMonoidHom

import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.CardIdentity

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData
export _root_.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData (subringInProof_3)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.RenamingSupportSingleSubsetTheory
export _root_.ArithmeticProofFramework.ResidueGeometry.RenamingSupportSingleSubsetTheory (cardIdentity_18 memMapInvFunEq cardIdentity_13)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.RenamingSupportSingleSubsetTheory
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.CharZeroCondition_2
export _root_.ArithmeticProofFramework.ResidueGeometry.CharZeroCondition_2 (shiftElimEq)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.CharZeroCondition_2
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.RenamingDisjointCondition
export _root_.ArithmeticProofFramework.ResidueGeometry.RenamingDisjointCondition (comapBound)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.RenamingDisjointCondition
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (grpOver submoduleInProof_68 grpOverIdentity_6)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.RenamingSupportSingleSubsetTheory
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry _root_.ArithmeticProofFramework.ResidueGeometry.RenamingSupportSingleSubsetTheory

open RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ} {g g' : stableGLModPow p j} {d : ℕ} {β β' : ℕ →₀ ℝ}
    {u u' : W.M.F}

theorem iffSubmoduleSizeRangeImage : RangeImageTopCondition d g β u ↔ SubmoduleDependsOnCondition_3 p j u ∧
    RadialMetricAction.IdealIndRenameBindData (entropyFiltration W (submoduleSize (coordIndices (p ^ (j + 1)) evenEmbedding d))) (negCoordinateFiltration W (coordIndices (p ^ (j + 1)) evenEmbedding d)) u ∧
    ∀ σ, RenamingBothCondition (p ^ (j + 1)) (Finset.range d) σ → σ • (u ⊞₂ AddSubmonoidIsFormCondition W submoduleSubfieldZMod_4 g β) = u ⊞₂ AddSubmonoidIsFormCondition
        W submoduleSubfieldZMod_4 g β := by
  have hFE : (FamElimInrDepNilData.cardLeMul (coordIndices (p ^ (j + 1)) evenEmbedding d)).top W = entropyFiltration W (submoduleSize (coordIndices (p ^ (j + 1)) evenEmbedding d)) := by
    rw [FamElimInrDepNilData.topEqSubmoduleSize]; exact one_smul _ _
  unfold RangeImageTopCondition
  rw [hFE, (submoduleSize_3 _).iffStepAddComm]
  simp only [rangeIff_7]

theorem powNotMemI {τ : Type} {s : Finset τ} {z : τ → W.M.F} (h : ∀ i ∈ s, SubmoduleDependsOnCondition_3 p j (z i)) :
    ∃ I, (∀ i ∈ s, RenamingDisjointCondition I (z i)) ∧ ∀ l, coordIndex (p ^ (j + 1)) (submoduleSubfieldZMod_4 l) ∉ I := by
  classical
  choose! I hI hO using h
  refine ⟨s.biUnion I, fun i hi => (hI i hi).mono (Finset.subset_biUnion_of_mem I hi),
      fun l hl => ?_⟩
  obtain ⟨i, hi, hl⟩ := Finset.mem_biUnion.1 hl
  exact hO i hi l hl

omit [Fact p.Prime] in
theorem subgroupSubsetRange (g : stableGLModPow p j) (β : ℕ →₀ ℝ) :
    ∀ᶠ d in atTop, stableGL.ActsBelow g d ∧ β.support ⊆ Finset.range d := by
  refine (stableGL.atTopSubgroup g).and ((eventually_ge_atTop (β.support.sup id + 1)).mono ?_)
  intro d hd l hl
  exact Finset.mem_range.2 (lt_of_le_of_lt (Finset.le_sup (f := id) hl) (Nat.lt_of_succ_le hd))

private theorem rangeImageNotMem_2 (q d l : ℕ) : coordIndex q (evenEmbedding l) ∉ coordIndices q submoduleSubfieldZMod_4 d := fun hl => by
  obtain ⟨l', -, e⟩ := iffDisjointDisjointRight.1 hl
  exact bothNe l l' (iffBoth.1 e).symm

theorem matrixZMod_17 (hg : stableGL.ActsBelow g d) (hβ : β.support ⊆ Finset.range d) (hg' : stableGL.ActsBelow g' d)
    (hu : RangeImageTopCondition d g β u) :
    RangeImageTopCondition d (g' * g) β (stableGLToRenaming _ evenEmbedding g' • u) := by
  have q2Impl := logHeightLeLog p j
  obtain ⟨⟨I, hI, hO⟩, hp, hs⟩ := iffSubmoduleSizeRangeImage.1 hu
  have aevalMemSubmodule := renamingMatrixZMod evenEmbedding q2Impl hg'
  have hMatrixZModIdentity_4 : stableGLToRenaming (p ^ (j + 1)) submoduleSubfieldZMod_4 g' • u = u := matrixZModEqZ hI hO g'
  have starStarMulEq : stableGLToRenaming (p ^ (j + 1)) evenEmbedding g' • AddSubmonoidIsFormCondition W submoduleSubfieldZMod_4 (g' * g) β = AddSubmonoidIsFormCondition W submoduleSubfieldZMod_4 (g' * g) β := by
    rw [← matrixZModEqMul]
    exact matrixZModEqZ ((rangeImage_4 hg hβ).renaming (renamingMatrixZMod submoduleSubfieldZMod_4 q2Impl hg'))
        (rangeImageNotMem_2 _ d) g'
  have key : stableGLToRenaming (p ^ (j + 1)) evenEmbedding g' • u ⊞₂ AddSubmonoidIsFormCondition W submoduleSubfieldZMod_4 (g' * g) β =
      (stableGLToRenaming (p ^ (j + 1)) evenEmbedding g' * stableGLToRenaming (p ^ (j + 1)) submoduleSubfieldZMod_4 g') • (u ⊞₂ AddSubmonoidIsFormCondition W submoduleSubfieldZMod_4 g β) := by
    rw [mul_smul, isometrySmulLipschitzWithEq (stableGLToRenaming (p ^ (j + 1)) submoduleSubfieldZMod_4 g'), hMatrixZModIdentity_4, matrixZModEqMul, isometrySmulLipschitzWithEq, starStarMulEq]
  obtain ⟨e1, e2⟩ := submoduleSizeIdentity_4 (W := W) aevalMemSubmodule
  refine iffSubmoduleSizeRangeImage.2 ⟨⟨I ∪ coordIndices (p ^ (j + 1)) evenEmbedding d,
    (hI.mono Finset.subset_union_left).renaming (aevalMemSubmodule.mono Finset.subset_union_right),
    fun l hl => (Finset.mem_union.1 hl).elim (hO l) (disjointDisjointRightNotMem d l)⟩, ?_, fun σ hσ => ?_⟩
  · show conePairing _ _ + conePairing _ _ = 0
    rw [← e1, ← e2, matrixIdentity_11, matrixIdentity_11]
    exact hp
  · rw [key, ← mul_smul, RenamingBothCondition.specIdentity_2 q2Impl hσ hg', mul_smul, hs σ hσ]

variable [W.IsDense]

theorem uMembership_9 (h : SubmoduleDependsOnCondition_3 p j u) (g : stableGLModPow p j) : u ∈ finrankIdentityLowRange W submoduleSubfieldZMod_4 g := by
  obtain ⟨I, hI, hO⟩ := h
  exact zMembership_5 hI hO g

theorem submoduleSize_14 {I J : Finset MixedAlphabetIndex} (h : RenamingDisjointCondition I u) (hd : Disjoint J I) :
    RadialMetricAction.IdealIndRenameBindData (entropyFiltration W (submoduleSize J)) (negCoordinateFiltration W J) u := by
  have comapBound : L2Filtration.PairingsCancelOnSteps (entropyFiltration W (submoduleSize J)) (negCoordinateFiltration W J) u := fun t => submoduleSize_5 (RenamingDisjointCondition.existsMvPolynomialAeval h hd t)
  exact (submoduleSize_3 J).iffStepAddComm.1 comapBound

theorem comapBoundSubgroup (h : RenamingDisjointCondition (coordIndices (p ^ (j + 1)) evenEmbedding d) u)
    (fix : ∀ σ, RenamingBothCondition (p ^ (j + 1)) (Finset.range d) σ → σ • (u ⊞₂ AddSubmonoidIsFormCondition W submoduleSubfieldZMod_4 g β) = u ⊞₂
        AddSubmonoidIsFormCondition W submoduleSubfieldZMod_4 g β) :
    RangeImageTopCondition d g β u :=
  ⟨⟨_, h, fun l => disjointDisjointRightNotMem d l⟩, RenamingDisjointCondition.comapBound h, fun σ hσ => fix σ (rangeIff_7.1 hσ)⟩

theorem matrixLeSum {x : PrimePowerFiltrationRule W (j + 1)} {m : ℝ} (hx : SmoothSmoothBijContDiffOnData x m) (hg : stableGL.ActsBelow g d)
    (hβ : β.support ⊆ Finset.range d) (hu : RangeImageTopCondition d g β u) :
    conePairing (V evenEmbedding x 1 (Finset.range d)) u ≤ (β.sum fun _ b => b) * m := by
  obtain ⟨⟨I, hSupportMonomialIdentity, hMatrixGt_3⟩, hBox_27, hsh⟩ := iffSubmoduleSizeRangeImage.1 hu
  have hq := logHeightLeLog p j
  have : NeZero (p ^ (j + 1)) := ⟨by omega⟩
  obtain ⟨σ, hσ⟩ := existsDependsOnCoord hq (Finset.range d)
  set T := AddSubmonoidIsFormCondition W submoduleSubfieldZMod_4 g β with hTdef
  set VojtaEffectiveImpl := RenamingSupportSingleSubsetTheory.V evenEmbedding x 1 (Finset.range d)
  set hAlgebraMapEqIsIntegral := RenamingSupportSingleSubsetTheory.V submoduleSubfieldZMod_4 x 1 (Finset.range d)
  set GenDirectSumSubmodulesMatrixSubCases := entropyFiltration W (submoduleSize (coordIndices (p ^ (j + 1)) evenEmbedding d))
  have ihInProof_2 : RadialMetricAction.box GenDirectSumSubmodulesMatrixSubCases (negCoordinateFiltration W (coordIndices (p ^ (j + 1)) evenEmbedding d)) = 0 := submoduleSize_3 _
  have hdisj : Disjoint (coordIndices (p ^ (j + 1)) evenEmbedding d) (coordIndices (p ^ (j + 1)) submoduleSubfieldZMod_4 d) := disjointInProof_7 d d
  have h1 : stableGL.ActsBelow (1 : stableGLModPow p j) d := ⟨fun _ _ => rfl, fun l hl =>
    Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 (Finset.mem_range.2 hl))⟩
  have hzInProof : RenamingDisjointCondition (coordIndices (p ^ (j + 1)) evenEmbedding d) VojtaEffectiveImpl := rangeImageRange hx.eqvRefl.eqv h1
  have hVdisj : RenamingDisjointCondition (coordIndices (p ^ (j + 1)) submoduleSubfieldZMod_4 d) hAlgebraMapEqIsIntegral := rangeImageRange hx.eqvRefl.eqv h1
  have hT : RenamingDisjointCondition (coordIndices (p ^ (j + 1)) submoduleSubfieldZMod_4 d) T := rangeImage_4 hg hβ
  have hBoxIdentity_8 := hBox_27.box ihInProof_2 (submoduleSize_14 hT hdisj)
  have s1 : RadialMetricAction.conePairing VojtaEffectiveImpl u ≤ RadialMetricAction.conePairing VojtaEffectiveImpl (RadialMetricAction.box u T) := by
    have := RadialMetricAction.matrixBound VojtaEffectiveImpl u T
    linarith [matrixEqZero_6 hdisj (matrixCondition_16 hx.eqvRefl) hzInProof hT]
  have s2 : RadialMetricAction.conePairing VojtaEffectiveImpl (RadialMetricAction.box u T) = RadialMetricAction.conePairing (σ • VojtaEffectiveImpl) (RadialMetricAction.box u T) := by
    rw [← matrixIdentity_11 σ VojtaEffectiveImpl (RadialMetricAction.box u T), hsh σ hσ]
  have s3Impl : RadialMetricAction.conePairing (RadialMetricAction.box u T) (σ • VojtaEffectiveImpl) + RadialMetricAction.conePairing (RadialMetricAction.box u T) GenDirectSumSubmodulesMatrixSubCases ≤
      RadialMetricAction.conePairing (RadialMetricAction.box u T) (RadialMetricAction.box hAlgebraMapEqIsIntegral GenDirectSumSubmodulesMatrixSubCases) := by
    rw [← rangeIdentity_37 hx hσ]; exact RadialMetricAction.matrixBound _ _ _
  have s4Impl : RadialMetricAction.conePairing (RadialMetricAction.box u T) (RadialMetricAction.box hAlgebraMapEqIsIntegral GenDirectSumSubmodulesMatrixSubCases) =
      RadialMetricAction.conePairing (RadialMetricAction.box u T) hAlgebraMapEqIsIntegral + RadialMetricAction.conePairing (RadialMetricAction.box u T) GenDirectSumSubmodulesMatrixSubCases :=
    RadialMetricAction.IdealIndRenameBindData.matrixBound ihInProof_2 (submoduleSize_14 hVdisj hdisj) hBoxIdentity_8
  have hRangeIdentity_30 : hAlgebraMapEqIsIntegral = RenamingSupportSingleSubsetTheory.V submoduleSubfieldZMod_4 x g (Finset.range d) := rangeIdentity_22 hx hg
  have prodMulDistribHprod : RadialMetricAction.box T (AddSubmonoidIsFormCondition W submoduleSubfieldZMod_4 g (-β)) = 0 := by
    rw [hTdef, ← addIdentity_125, add_neg_cancel, valueEqZero_109]
  have hBox : ∀ z ∈ RenamingSupportSingleSubsetTheory.finrankIdentityLowRange W submoduleSubfieldZMod_4 g, RadialMetricAction.IdealIndRenameBindData T (AddSubmonoidIsFormCondition W submoduleSubfieldZMod_4 g (-β)) z := fun z hz => by
    unfold RadialMetricAction.IdealIndRenameBindData
    rw [(sumGt submoduleSubfieldZMod_4 g β).lowIdentity z hz, (sumGt submoduleSubfieldZMod_4 g (-β)).lowIdentity z hz]
    simp [Finsupp.sum, Finsupp.support_neg, Finset.sum_neg_distrib]
  have cardGt : RadialMetricAction.conePairing hAlgebraMapEqIsIntegral (RadialMetricAction.box u T) = RadialMetricAction.conePairing hAlgebraMapEqIsIntegral u + RadialMetricAction.conePairing hAlgebraMapEqIsIntegral T :=
    RadialMetricAction.IdealIndRenameBindData.matrixBound prodMulDistribHprod (hBox u (zMembership_5 hSupportMonomialIdentity hMatrixGt_3 g)) (hBox hAlgebraMapEqIsIntegral (hRangeIdentity_30 ▸ spanMem hx.eqvRefl.eqv))
  have synthInstanceCheckSynthOrder : RadialMetricAction.conePairing hAlgebraMapEqIsIntegral u = 0 := matrixEqZero_6 (disjointInProof hMatrixGt_3 d).symm (matrixCondition_16 hx.eqvRefl) hVdisj hSupportMonomialIdentity
  have valuationSubringMembership : RadialMetricAction.conePairing hAlgebraMapEqIsIntegral T = (β.sum fun _ b => b) * m := by rw [hRangeIdentity_30]; exact matrixEqSum_2 hx hβ
  rw [RadialMetricAction.matrixIdentity (RadialMetricAction.box u T) hAlgebraMapEqIsIntegral] at s4Impl
  rw [RadialMetricAction.matrixIdentity (RadialMetricAction.box u T) (σ • VojtaEffectiveImpl)] at s3Impl
  linarith

theorem offPar (hu : RangeImageTopCondition d g β u) (hu' : RangeImageTopCondition d g β' u') : RangeImageTopCondition d g (β + β') (u ⊞₂ u') := by
  have isUnitDet_3 := uMembership_9 hu.1 g
  have hUMembershipIdentity := uMembership_9 hu'.1 g
  obtain ⟨⟨I, hI, hO⟩, hp, hs⟩ := iffSubmoduleSizeRangeImage.1 hu
  obtain ⟨⟨I', hI', hO'⟩, hp', hs'⟩ := iffSubmoduleSizeRangeImage.1 hu'
  refine iffSubmoduleSizeRangeImage.2 ⟨⟨I ∪ I', (isClosedInProof _).1.box _ (hI.mono Finset.subset_union_left) _
    (hI'.mono Finset.subset_union_right), fun l hl => (Finset.mem_union.1 hl).elim (hO l) (hO' l)⟩,
    hp.box (submoduleSize_3 _) hp', fun σ hσ => ?_⟩
  rw [addIdentity_125, ← CharZeroCondition_2.shiftElimEq evalIffSmul_3 (sumGt submoduleSubfieldZMod_4 g β) (sumGt submoduleSubfieldZMod_4 g β') isUnitDet_3 hUMembershipIdentity,
    isometrySmulLipschitzWithEq, hs σ hσ, hs' σ hσ]

theorem offPar_3 (hu : RangeImageTopCondition d g β u) (c : ℝ≥0) : RangeImageTopCondition d g ((c : ℝ) • β) (c • u) := by
  obtain ⟨⟨I, hI, hO⟩, hp, hs⟩ := iffSubmoduleSizeRangeImage.1 hu
  refine iffSubmoduleSizeRangeImage.2 ⟨⟨I, fun σ I' hσ hd => by rw [smul_comm, hI σ I' hσ hd], hO⟩, hp.smul c,
      fun σ hσ => ?_⟩
  rw [sumGtIsomorphicEq, ← boxIdentity, smul_comm, hs σ hσ]

private theorem rangeEqOne_5 (N : ℕ) :
    (∀ i ∈ Finset.range (N + 1), (0 : ℝ) ≤ (fun _ => 1 / (N + 1 : ℝ)) i) ∧
    ∑ i ∈ Finset.range (N + 1), (fun _ => 1 / (N + 1 : ℝ)) i = 1 :=
  ⟨fun _ _ => by positivity, by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; field_simp⟩

omit [W.IsDense] in
private theorem addEqStarRingEnd {u v : ℕ → W.M.F} {N : ℕ} (h : ∀ i ≤ N, u i = v i) : grpOver u N = grpOver v N :=
  dist_le_zero.1 <|
    (IsCompleteCAT0.distBound_58 _ _ u (rangeEqOne_5 N).1 (rangeEqOne_5 N).2 v).trans_eq <|
    Finset.sum_eq_zero fun i hi => by
      rw [h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)), dist_self, mul_zero]

theorem grpOver_5 {z : ℕ → W.M.F} {N : ℕ} (off : ∀ i, SubmoduleDependsOnCondition_3 p j (z i))
    (hz : ∀ i ≤ N, RangeImageTopCondition d g β (z i)) :
    RangeImageTopCondition d g β (grpOver z N) := by
  obtain ⟨I, hI, hO⟩ := powNotMemI (s := Finset.range (N + 1)) fun i _ => off i
  obtain ⟨h0, h1⟩ := rangeEqOne_5 N
  refine iffSubmoduleSizeRangeImage.2 ⟨⟨I, kMembership_3 _ _ _ h0 h1 ((isClosedInProof I).1.projIdentitySmul (isClosedInProof I).2) hI, hO⟩,
    kMembership_3 _ _ _ h0 h1 (isClosedProjIdentity (submoduleSize_3 (W := W) _)) fun i hi =>
      (iffSubmoduleSizeRangeImage.1 (hz i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))).2.1, fun σ hσ => ?_⟩
  rw [(sumGt submoduleSubfieldZMod_4 g β).grpOverIdentity_13 (fun i => uMembership_9 (off i) g),
    grpOverIdentity_6 (f := (σ • ·)) (K := {y | RadialMetricAction.IdealIndRenameBindData 0 0 y}) (isClosedProjIdentity (boxEqTop 0))
      (fun x _ y _ => dist_smul σ x y) (fun _ => by simp [RadialMetricAction.IdealIndRenameBindData]) N]
  exact addEqStarRingEnd fun i hi => (iffSubmoduleSizeRangeImage.1 (hz i hi)).2.2 σ hσ

theorem sumGt_3 {τ : Type} (ι : ℕ ↪ ℕ) (g : stableGLModPow p j) (C : Finset τ) (β : τ → ℕ →₀ ℝ) :
    CharZeroCondition_2 (finrankIdentityLowRange W ι g) (AddSubmonoidIsFormCondition W ι g (∑ v ∈ C, β v))
      fun z => ∑ v ∈ C, (β v).sum fun l b => b * conePairing z ((matrixZModSubgroupZMod ι g l).top W) :=
  (sumGt ι g _).congr fun _ _ =>
    (Finsupp.sum_finsetSum_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)).symm

theorem sumMembership_8 {C : Finset (OnePoint (ZMod p))} {β : OnePoint (ZMod p) → ℕ →₀ ℝ}
    {z : OnePoint (ZMod p) → W.M.F}
    (hz : ∀ v ∈ C, RangeImageTopCondition d g (β v) (z v)) (s) : RangeImageTopCondition d g (∑ v ∈ C, β v) (fibZMod p C z s) := by
  obtain ⟨I, hI, hO⟩ := powNotMemI fun v hvImpl => (hz v hvImpl).1
  have subMembership := cardIdentity_18 (s := s) evalIffSmul_3 (fun v hvImpl => uMembership_9 (hz v hvImpl).1 g)
    (fun v => sumGt submoduleSubfieldZMod_4 g (β v)) (sumGt_3 submoduleSubfieldZMod_4 g C β)
  refine iffSubmoduleSizeRangeImage.2 ⟨⟨I, fun σ I' hσ hd => ?_, hO⟩,
    (cardIdentity_13 (submoduleSize_3 _) fun v hvImpl => (iffSubmoduleSizeRangeImage.1 (hz v hvImpl)).2.1).1, fun σ hσ => ?_⟩
  · rw [actSubmoduleGt]; exact memMapInvFunEq fun v hvImpl => hI v hvImpl σ I' hσ hd
  · rw [← subMembership, actSubmoduleGt]
    exact memMapInvFunEq fun v hvImpl => (iffSubmoduleSizeRangeImage.1 (hz v hvImpl)).2.2 σ hσ

theorem offSubmoduleSize (h : SubmoduleDependsOnCondition p j u) : RangeImageTopCondition d g 0 u := by
  obtain ⟨I, hI, hO⟩ := h
  refine iffSubmoduleSizeRangeImage.2 ⟨⟨I, hI, fun l => hO _⟩, submoduleSize_14 hI (disjointInProof (fun l => hO _) d).symm,
      fun σ hσ => ?_⟩
  rw [valueEqZero_109, boxEqTop]
  refine hI σ _ hσ.1 (Finset.disjoint_left.2 fun n hn hb => ?_)
  obtain ⟨l, -, e | e⟩ := bothIff.1 hb <;> exact hO _ (e ▸ hn)

private theorem subgroupAnd (g : stableGLModPow p j) (i : ℕ) : IsUniformLocal (pairVariables (vEqZero evenEmbedding g i) (vEqZero submoduleSubfieldZMod_4 g i)) := by
  have q2Impl := logHeightLeLog p j
  obtain ⟨d, hg, hi⟩ := ((stableGL.atTopSubgroup g).and (eventually_gt_atTop i)).exists
  have hs : (column g i).support ⊆ Finset.range d := hg.2 i hi
  let e : Fin 2 ↪ ℕ := ⟨![evenEmbedding i, submoduleSubfieldZMod_4 i], fun a b hab => by
    fin_cases a <;> fin_cases b <;>
      first | rfl | exact absurd hab (bothNe i i) | exact absurd hab.symm (bothNe i i)⟩
  have U : IsUniformLocal (pairVariables (coordVar (p ^ (j + 1)) (evenEmbedding i)) (coordVar (p ^ (j + 1)) (submoduleSubfieldZMod_4 i))) :=
    coordGt_2 (E := fun α => coordVar (p ^ (j + 1)) (e α)) (coordGt q2Impl e)
      (a := 0) (b := 1) (by decide)
  have key : pairVariables (vEqZero evenEmbedding g i) (vEqZero submoduleSubfieldZMod_4 g i) = moveVar (stableGLToRenaming (p ^ (j + 1)) evenEmbedding g * stableGLToRenaming (p ^ (j + 1)) submoduleSubfieldZMod_4 g)
      (pairVariables (coordVar (p ^ (j + 1)) (evenEmbedding i)) (coordVar (p ^ (j + 1)) (submoduleSubfieldZMod_4 i))) := by
    rw [locIdentity_4]
    show pairVariables _ _ = pairVariables (moveVar _ (moveVar _ (coordVar (p ^ (j + 1)) (evenEmbedding i))))
        (moveVar _ (moveVar _ (coordVar (p ^ (j + 1)) (submoduleSubfieldZMod_4 i))))
    rw [coordIdentity_3 (renamingMatrixZMod submoduleSubfieldZMod_4 q2Impl hg) (rangeImageNotMem_2 _ d i), matrixZModEqFinsupp
        q2Impl, matrixZModEqFinsupp q2Impl,
      Renaming.zIdentity_2 (renamingMatrixZMod evenEmbedding q2Impl hg) (disjointInProof_7 d d) (dependsOnRangeImage submoduleSubfieldZMod_4 hs)]
  rw [key]
  exact IsUniformLocal.locInProof U _

theorem finsuppEqMatrix (hg : stableGL.ActsBelow g d) {i : ℕ} (hi : i < d) {x : PrimePowerFiltrationRule W (j + 1)} (hx : Eqv x) {ϱ : ℝ≥0}
    (hle : Le x fun E => ϱ • entropyFiltration W E) : RangeImageTopCondition d g (Finsupp.single i ϱ) (x (vEqZero evenEmbedding g i)) := by
  have hs : (column g i).support ⊆ Finset.range d := hg.2 i hi
  have affineInProof := memSingletonSelfSubgroupZMod evenEmbedding g i
  refine comapBoundSubgroup (IsFixedByStabilizer.renamingZIdentity (fun σ hσ => by rw [hx σ _ affineInProof, hσ]) (dependsOnRangeImage evenEmbedding hs))
      fun σ hσ => ?_
  rw [finsuppIdentity_15, isometrySmulLipschitzWithEq, hx σ _ affineInProof, smul_comm, locIdentity σ (memSingletonSelfSubgroupZMod submoduleSubfieldZMod_4 g i).1,
      RenamingBothCondition.addIdentity_127 hσ hs,
    RenamingBothCondition.sumIdentityEq hσ hs]
  exact hle _ _ (subgroupAnd g i)

private theorem sumMemFinsupp {g : stableGLModPow p j} {d : ℕ} (hg : stableGL.ActsBelow g d) (γ : ℕ → ℝ≥0)
    (s : Finset ℕ)
    (hs : s ⊆ Finset.range d) :
    RangeImageTopCondition d g (∑ l ∈ s, Finsupp.single l (γ l : ℝ))
        (AddSubmonoidIsFormCondition W evenEmbedding g (∑ l ∈ s, Finsupp.single l (γ l : ℝ))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, valueEqZero_109]
    exact offSubmoduleSize ⟨∅, fun σ _ _ _ => valueEqZero_4 σ, fun _ => Finset.notMem_empty _⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, addIdentity_125]
    refine offPar ?_ (ih ((Finset.subset_insert a s).trans hs))
    have one := finsuppEqMatrix hg (Finset.mem_range.1 (hs (Finset.mem_insert_self a s))) (x := entropyFiltration W)
      (eqvSubmodule (W := W)) (ϱ := 1) (by simpa only [one_smul] using submoduleInProof_68 (W := W))
    have := offPar_3 one (γ a)
    rw [finsuppIdentity_15]
    simpa only [Finsupp.smul_single, NNReal.coe_one, smul_eq_mul, mul_one] using this

private theorem sumMemRange_6 {g : stableGLModPow p j} {d : ℕ} (hg : stableGL.ActsBelow g d) :
    RangeImageTopCondition d g (∑ l ∈ Finset.range d, Finsupp.single l (-1 : ℝ))
        (negCoordinateFiltration W (coordIndices (p ^ (j + 1)) evenEmbedding d)) := by
  have hl : RenamingDisjointCondition (coordIndices (p ^ (j + 1)) evenEmbedding d) (negCoordinateFiltration W (coordIndices (p ^ (j + 1)) evenEmbedding d)) := by
    simpa [FamElimInrDepNilData.subringInProof_3, FamElimInrDepNilData.cardLeMul, FamElimInrDepNilData.existsCharZeroIsAlgClosed] using
        (FamElimInrDepNilData.subringTop (W := W) (FamElimInrDepNilData.cardLeMul (coordIndices (p ^ (j + 1)) evenEmbedding d))).2
  refine comapBoundSubgroup hl fun σ hσ => ?_
  rw [(rangeEqSubmoduleSize hg).2, ← unionIdentity_2 (disjointInProof_7 d d)]
  exact (submoduleSizeIdentity_4 (W := W) (I := coordIndices (p ^ (j + 1)) evenEmbedding d ∪ coordIndices (p ^ (j + 1)) submoduleSubfieldZMod_4 d) hσ.1).2

theorem offPar_2 (hg : stableGL.ActsBelow g d) (hβ : β.support ⊆ Finset.range d) : RangeImageTopCondition d g β
    (AddSubmonoidIsFormCondition W evenEmbedding g β) := by
  classical
  set c : ℝ := ∑ l ∈ Finset.range d, |β l| with hc
  have c0 : 0 ≤ c := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have split : β = ∑ l ∈ Finset.range d, Finsupp.single l ((β l + c).toNNReal : ℝ) +
      ((c.toNNReal : ℝ≥0) : ℝ) • ∑ l ∈ Finset.range d, Finsupp.single l (-1 : ℝ) := by
    ext l
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Finsupp.coe_finsetSum, Pi.add_apply, Pi.smul_apply,
      Finset.sum_apply, Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_range, smul_eq_mul]
    by_cases hl : l < d
    · have : |β l| ≤ c := Finset.single_le_sum (f := fun l => |β l|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 hl)
      rw [ite_eq_left hl, ite_eq_left hl, Real.coe_toNNReal _ (by linarith [neg_abs_le (β l)]),
          Real.coe_toNNReal _ c0]
      ring
    · rw [ite_eq_right hl, ite_eq_right hl, mul_zero, add_zero]
      exact Finsupp.notMem_support_iff.1 fun hm => hl (Finset.mem_range.1 (hβ hm))
  rw [split, addIdentity_125, sumGtIsomorphicEq, (rangeEqSubmoduleSize hg).2]
  exact offPar (sumMemFinsupp hg _ _ subset_rfl) (offPar_3 (sumMemRange_6 hg) _)

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.RenamingSupportSingleSubsetTheory
