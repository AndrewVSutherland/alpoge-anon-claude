module

public import P.PrimeDigitModels.StableGLModPrimePower.Subfield

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.ClosedAppSubAppData
export _root_.ArithmeticProofFramework.ResidueGeometry.Action (smul)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.ClosedAppSubAppData
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData
export _root_.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData (subringInProof_3)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.LevelLift
export _root_.ArithmeticProofFramework.ResidueGeometry.LevelLift (yIdentity_8 iffInvOneOneSmul subringIff)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.LevelLift
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (distIdentity_21)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.LevelLift
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry _root_.ArithmeticProofFramework.ResidueGeometry.LevelLift
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ} {η l : ℝ} {D : PrimeDigitModel W} {G : PrimePowerFiltrationRule W j}

section WeightedProjectiveModel
variable {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {B : WeightedProjectiveModel p M} {γ : ℝ → ℝ≥0} {y y' : M.F} {d d' : FpSpace p}
theorem finsuppLapply_2 (i : ℕ) : IsNonzeroFinitelySupported p (Finsupp.lapply i) := by
  refine ⟨fun h => ?_, (eventually_ne_atTop i).mono fun n hn => ?_⟩
  · simpa using LinearMap.congr_fun h (Finsupp.single i 1)
  · simp [e, Finsupp.single_apply, hn.symm]
theorem finsuppLapply_4 (hγ : IsBoundedWeight p γ) (hy : B.SuccCondition y) {i : ℕ} (hd : d i ≠ 0) :
    RadialMetricAction.IdealIndRenameBindData (B.F γ d) (B.H γ (Finsupp.lapply i)) y :=
  ((B.topInProof hγ (finsuppLapply_2 i) hd).sEqStep y).1 ((hy.coneAckMembershipNe hγ).2.2 d _ (finsuppLapply_2 i) hd)
theorem dFunLikeNeIffEq (hγ : IsBoundedWeight p γ) (hy : B.SuccCondition y) (hy' : B.SuccCondition y') (hd : d ≠ 0) :
    (y ⊞₂ B.F γ d) ⊞₂ y' = (y ⊞₂ y') ⊞₂ B.F γ d := by
  obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra! h0
    exact hd (Finsupp.ext h0)
  have o := B.topInProof hγ (finsuppLapply_2 i) hi
  rw [boxMidIdentityEq _ y', ← RadialMetricAction.IdealIndRenameBindData.elimInProof o (finsuppLapply_4 hγ hy' hi) (finsuppLapply_4 hγ hy hi),
    boxMidIdentityEq y' y]
theorem indNeZeroEq (hγ : IsBoundedWeight p γ) (hy : B.SuccCondition y) (hy' : B.SuccCondition y')
    (ind : LinearIndependent (ZMod p) ![d, d']) {i : ℕ} (hd : d i ≠ 0) (hd' : d' i = 0) :
    (y ⊞₂ B.F γ d) ⊞₂ (y' ⊞₂ B.F γ d') = (y ⊞₂ y') ⊞₂ (B.F γ d ⊞₂ B.F γ d') := by
  have hIndDistinct : d' ≠ 0 := by simpa using ind.ne_zero 1
  have o := B.topInProof hγ (finsuppLapply_2 i) hd
  have q : RadialMetricAction.IdealIndRenameBindData (B.F γ d) (B.H γ (Finsupp.lapply i)) (B.F γ d') := by
    rw [RadialMetricAction.IdealIndRenameBindData, matrixIdentity, B.matrixEqZero_7 hγ hγ ind,
      B.matrixEqZero_13 hγ hγ (finsuppLapply_2 i) hIndDistinct (by simpa using hd'), add_zero]
  have hz := RadialMetricAction.IdealIndRenameBindData.box o (finsuppLapply_4 hγ hy' hd) q
  have hyyImpl := RadialMetricAction.IdealIndRenameBindData.box o (finsuppLapply_4 hγ hy' hd) (finsuppLapply_4 hγ hy hd)
  rw [boxMidIdentityEq (y ⊞₂ B.F γ d), ← RadialMetricAction.IdealIndRenameBindData.elimInProof o hz (finsuppLapply_4 hγ hy hd),
    dFunLikeNeIffEq hγ hy' hy hIndDistinct, RadialMetricAction.IdealIndRenameBindData.elimInProof o hyyImpl q, boxMidIdentityEq y' y, boxMidIdentityEq (B.F γ d')]
end WeightedProjectiveModel

private theorem iffSubmoduleValuationBound {I : Finset MixedAlphabetIndex} {a b : MixedSampleSpace} : outsidePartition I a b ↔ ∀ n ∉ I, a n = b n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩
private theorem valuationBoundIff_5 {I : Finset MixedAlphabetIndex} {a b : MixedSampleSpace} : coordinatePartition I a b ↔ ∀ n ∈ I, a n = b n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

private theorem renamingInProof_5 {γ : mixedRenamingGroup} {J : Finset MixedAlphabetIndex} (hγ : Renaming γ.1 J) (I : Finset MixedAlphabetIndex) :
    Renaming γ.1 (J ∪ I) := by
  refine ⟨fun ω => iffSubmoduleValuationBound.2 fun n hn =>
    iffSubmoduleValuationBound.1 (hγ.1 ω) n fun h => hn (Finset.mem_union_left _ h),
    fun ω ω' e => valuationBoundIff_5.2 fun n hn => ?_⟩
  by_cases hJImpl : n ∈ J
  · exact valuationBoundIff_5.1 (hγ.2 ω ω' (valuationBoundIff_5.2 fun m hm =>
      valuationBoundIff_5.1 e m (Finset.mem_union_left _ hm))) n hJImpl
  · rw [iffSubmoduleValuationBound.1 (hγ.1 ω) n hJImpl, iffSubmoduleValuationBound.1 (hγ.1 ω') n hJImpl]
    exact valuationBoundIff_5.1 e n hn

omit [Fact p.Prime] in
theorem disjointRight {γ : mixedRenamingGroup} {I J : Finset MixedAlphabetIndex} (hγ : Renaming γ.1 I) (hd : Disjoint J I)
    {a b : MixedSampleSpace}
    (h : outsidePartition J a b) : outsidePartition J (γ.1 a) (γ.1 b) := by
  rw [iffSubmoduleValuationBound] at h ⊢
  intro n hn
  by_cases hI : n ∈ I
  · have hf : coordinatePartition I a b := valuationBoundIff_5.2 fun m hm => h m (Finset.disjoint_right.1 hd hm)
    exact valuationBoundIff_5.1 (hγ.2 a b hf) n hI
  · rw [iffSubmoduleValuationBound.1 (hγ.1 a) n hI, iffSubmoduleValuationBound.1 (hγ.1 b) n hI]
    exact h n hn
private theorem submoduleZModIdentity_23 (a b : VectorModPow p j) : evenForm (a + b) = fun ω => evenForm a ω + evenForm b ω := formEqSym evenEmbedding a b
private theorem finrankIdentityEqSubmoduleSubfield_4 (i : ℕ) : column (subgroupZMod_7 p j i * subgroupZMod_13 p j i) 0 = basisVec 0 + basisVec (2 * i + 2) ∧
    column (subgroupZMod_7 p j i * subgroupZMod_13 p j i) 1 = basisVec 1 + basisVec (2 * i + 3) ∧
    column (subgroupZMod_7 p j i * subgroupZMod_13 p j i) (2 * i + 2) = basisVec 0 ∧ column (subgroupZMod_7 p j i * subgroupZMod_13 p j i) (2 * i + 3) = basisVec 1 ∧
    ∀ l, l ≠ 0 → l ≠ 1 → l ≠ 2 * i + 2 → l ≠ 2 * i + 3 → column (subgroupZMod_7 p j i * subgroupZMod_13 p j i) l = basisVec l := by
  rw [finrankIdentityIdentity, finrankIdentityIdentity, finrankIdentityIdentity, finrankIdentityIdentity, (finrankIdentityEqSubmoduleSubfield_2 i).1, (finrankIdentityEqSubmoduleSubfield_2 i).2.1, (finrankIdentityEqSubmoduleSubfield_2 i).2.2.1,
    (finrankIdentityEqSubmoduleSubfield_2 i).2.2.2.1]
  exact ⟨(finrankIdentityEqSubmoduleSubfield i).1, (finrankIdentityEqSubmoduleSubfield i).2.1, (finrankIdentityEqSubmoduleSubfield i).2.2 0 (by omega) (by omega),
    (finrankIdentityEqSubmoduleSubfield i).2.2 1 (by omega) (by omega), fun l a b c d => by
      rw [finrankIdentityIdentity, (finrankIdentityEqSubmoduleSubfield_2 i).2.2.2.2 l a b c d]
      exact (finrankIdentityEqSubmoduleSubfield i).2.2 l c d⟩
variable [W.IsDense] {O : LiftingModel D η l G} (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G) {u Φ : W.M.F}
omit h hG in
theorem subfieldInProof_3.topInProof_2 (hΦ : subfieldInProof_3 O u Φ) : IsPolarToInvariants Φ := by
  obtain ⟨Ξ, hyInProof_2, R⟩ := existsSubmoduleZModSubgroupZMod W j 2
  have zero : IsBoundedWeight p 0 := IsBoundedWeight.const 0
  have n₀ := spanRange_5 (D := D) (j := j + 1)
    (exactsConst (η := η) (l := l) (j := j) (ϱ := hiEndNNReal η l) (unfoldFunProp η l))
  have n₁ := spanRange_5 (D := D) (j := j + 1)
    (exactsConst (η := η) (l := l) (j := j) (ϱ := hiEndNNReal η l) zero)
  have u₀ := (generalPositionSubmoduleZMod_2 (p := p) (j := j) 0).valuationIdentity_2
  have u₁ := (generalPositionSubmoduleZMod_2 (p := p) (j := j) 1).valuationIdentity_2
  have on : RenamingDisjointCondition (flatInProof p j 0 1) (submoduleZMod_27 D η l j) :=
    (isClosedInProof _).1.box _ (((generalPositionSubmoduleZMod_2 0).renamingZIdentity (n₀.eqv.aevalEqU u₀)).mono Finset.subset_union_left) _
      (((generalPositionSubmoduleZMod_2 1).renamingZIdentity (n₁.eqv.aevalEqU u₁)).mono Finset.subset_union_right)
  have isOpenMemTarget : IsAsymptotic Ξ Φ (submoduleZMod_27 D η l j) := by
    rw [IsAsymptotic, R.two 0 (by norm_num) 1 (by norm_num) zero_ne_one Φ _ hΦ.on on]
    exact hΦ.isOpenMemTarget
  have comapBoundZeroLeOneLe : L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 (submoduleZMod_27 D η l j) :=
    (evalIffSmul R.topInProof).box _
      (R.submoduleZMod_35 D (exactsConst (unfoldFunProp η l)) (a := 0) (by norm_num)) _
      (R.submoduleZMod_35 D (exactsConst zero) (a := 1) (by norm_num))
  have := IsAsymptotic.topInProof_2 R.topInProof comapBoundZeroLeOneLe isOpenMemTarget (matrixCondition_12 n₀ n₁ (generalPositionSubmoduleZMod zero_ne_one).valuationIdentity_2) R.inv 0
  simpa using this
include h hG
theorem eqvSubfieldEq (g : stableGLModPow p j) {a : VectorModPow p j} (ha : reduceModP a ≠ 0) :
    O.T.b.smul g (O.G' a) = O.G' (g.1 a) := by
  rw [LiftingModel.G', LiftingModel.G', LiftingModel.embed, LiftingModel.embed, O.T.stepEq, subgroupZModEqMatrixZMod,
    (leSuccSubmoduleZMod h hG).eqv.matrixZModEqSubmoduleZMod g ha]
theorem subfieldInProof_3.move (hΦ : subfieldInProof_3 O u Φ) (g : stableGLModPow p j) : stableGLToRenaming _ evenEmbedding g • Φ ∈ prodMapInProof G g {0, 1} (hiEndNNReal η l) ∧
    O.embed (stableGLToRenaming _ evenEmbedding g • Φ) = zModSubmoduleZMod O (column g 0) (column g 1) ∧ (matrixZModSubgroupZMod_2 g 0 1).subringInProof_3 (stableGLToRenaming _ evenEmbedding g • Φ) := by
  refine ⟨by simpa using prodMapInProof.move h hG hΦ.isUnitComap g, ?_, ?_⟩
  · have hb : ∀ x y, O.T.b.smul g (x ⊞₂ y) = O.T.b.smul g x ⊞₂ O.T.b.smul g y := fun x y => by
      simp only [Action.smul, coneIdentity]
    have hs : ∀ (c : ℝ≥0) x, O.T.b.smul g (c • x) = c • O.T.b.smul g x := fun c x => by
      simp only [Action.smul, coneIdentity_2]
    simp only [LiftingModel.embed]
    rw [← subgroupZModEqMatrixZMod, ← O.T.stepEq, ← LiftingModel.embed, hΦ.grImpl, zModSubmoduleZMod, zModSubmoduleZMod, hb, hs, hb,
      eqvSubfieldEq h hG g (zModNeZero_2 0), eqvSubfieldEq h hG g (zModNeZero_2 1),
      O.actEqMove h hG (unfoldFunProp η l) g (zModNeZero_2 0)]
  · simp only [FamElimInrDepNilData.subringInProof_3, matrixZModSubgroupZMod_2, inv_smul_smul]
    exact hΦ.on
theorem submoduleZModMembership (O : LiftingModel D η l G) (g : stableGLModPow p j) (a : ℕ) :
    G.up (j + 1) (evenForm (column g a)) ∈ subInProof_15 G g :=
  xMembership_3 (LiftingModel.finsuppGeSubmoduleZMod h hG g a)
theorem finrankIdentityEqSubmoduleZMod (g : stableGLModPow p j) (a b c d : ℕ) :
    (O.G' (column g a) ⊞₂ O.G' (column g b)) ⊞₂ (O.G' (column g c) ⊞₂ O.G' (column g d)) =
    O.embed ((G.up (j + 1) (evenForm (column g a)) ⊞₂ G.up (j + 1) (evenForm (column g b))) ⊞₂
      (G.up (j + 1) (evenForm (column g c)) ⊞₂ G.up (j + 1) (evenForm (column g d)))) := by
  have m := submoduleZModMembership h hG O g
  have k := (isClosedInProof_3 h hG g).1
  simp only [LiftingModel.G', LiftingModel.embed]
  rw [(distIdentity_9 h hG O.T (k.box _ (m a) _ (m b)) (k.box _ (m c) _ (m d))).2.1,
    (distIdentity_9 h hG O.T (m a) (m b)).2.1, (distIdentity_9 h hG O.T (m c) (m d)).2.1]
private theorem submoduleZModMembership_2 (g : stableGLModPow p j) (s : Finset ℕ) :
    ∃ K : Set W.M.F, SmulBoxMatrixInfixlData K ∧ ∀ l ∈ s, G.up (j + 1) (evenForm (column g l)) ∈ K := by
  obtain ⟨K, f, m, -⟩ := matrixConditionMembership (SupportSingleSubsetIsDenseTheory.linearIndependentZMod g s)
    (x := fun i : s => G.up (j + 1) (evenForm (column g i))) fun i =>
      ⟨(leSuccSubmoduleZMod h hG).isCentered _ (ConjMetricSpaceTheory.submoduleZModFinrankIdentity_7 g i), (leSuccSubmoduleZMod h hG).eqv.aevalEqU (ConjMetricSpaceTheory.submoduleZModFinrankIdentity_7 g i)⟩
  exact ⟨K, f, fun l hl => m ⟨l, hl⟩⟩
theorem addIdentity_83 (i : ℕ) :
    zModSubmoduleZMod O (basisVec 0 + basisVec (2 * i + 2)) (basisVec 1 + basisVec (2 * i + 3)) ⊞₂
      zModSubmoduleZMod O (basisVec (2 * i + 2)) (basisVec (2 * i + 3)) =
      zModSubmoduleZMod O (basisVec 0) (basisVec 1) ⊞₂ zModSubmoduleZMod O (basisVec (2 * i + 2)) (basisVec (2 * i + 3)) := by
  have hψ := unfoldFunProp (p := p) η l
  have b₂ : column (subgroupZMod_12 p j i) (2 * i + 2) = basisVec (2 * i + 2) := (finrankIdentityEqSubmoduleSubfield_3 i).2.2 _ (by omega) (by omega)
  have b₃ : column (subgroupZMod_12 p j i) (2 * i + 3) = basisVec (2 * i + 3) := (finrankIdentityEqSubmoduleSubfield_3 i).2.2 _ (by omega) (by omega)
  have kV : ∀ {a b : VectorModPow p j}, reduceModP a ≠ 0 → reduceModP b ≠ 0 → O.Z.SuccCondition (hiEndNNReal η l • (O.G' a ⊞₂ O.G' b)) :=
    fun ha hb => O.Z.succCondition.cone.smul _ _ (succCondition_3 O h hG ha hb)
  have k₂ := kV (zModNeZero_2 (2 * i + 2)) (zModNeZero_2 (2 * i + 3))
  have hLinearIndependentIdentity_11 : LinearIndependent (ZMod p) ![reduceModP (basisVec 0 : VectorModPow p j), reduceModP (basisVec (2 * i + 2) : VectorModPow p j)] :=
    linearIndependentZMod 1 (show 0 ≠ 2 * i + 2 by omega)
  have li : LinearIndependent (ZMod p)
      ![reduceModP (basisVec 0 + basisVec (2 * i + 2) : VectorModPow p j), reduceModP (basisVec (2 * i + 2) : VectorModPow p j)] := by
    simpa only [(finrankIdentityEqSubmoduleSubfield_3 i).1, b₂] using linearIndependentZMod (subgroupZMod_12 p j i) (show 0 ≠ 2 * i + 2 by omega)
  have hB : reduceModP (basisVec 1 + basisVec (2 * i + 3) : VectorModPow p j) ≠ 0 := (finrankIdentityEqSubmoduleSubfield_3 i).2.1 ▸ zModNeZero (subgroupZMod_12 p j i) 1
  obtain ⟨K, f, m⟩ := submoduleZModMembership_2 h hG (subgroupZMod_12 p j i) {0, 1, 2 * i + 2, 2 * i + 3}
  obtain ⟨K₀, f₀, m₀⟩ := submoduleZModMembership_2 h hG 1 {0, 1, 2 * i + 2, 2 * i + 3}
  have le := (hG.matrixGtIndicatorBase h j.le_succ).2.1
  have e₁ := finrankIdentityEqSubmoduleZMod h hG (O := O) (subgroupZMod_12 p j i) 0 1 (2 * i + 2) (2 * i + 3)
  have e₀ := finrankIdentityEqSubmoduleZMod h hG (O := O) 1 0 1 (2 * i + 2) (2 * i + 3)
  rw [SmulBoxMatrixInfixlData.elimBoxEq f (m 0 (by simp)) (m 1 (by simp)) (m (2 * i + 2) (by simp))
      (m (2 * i + 3) (by simp)),
    (finrankIdentityEqSubmoduleSubfield_3 i).1, (finrankIdentityEqSubmoduleSubfield_3 i).2.1, b₂, b₃, submoduleZModIdentity_23, submoduleZModIdentity_23,
    le _ _ (generalPositionSubmoduleZMod (p := p) (j := j) (a := 0) (b := 2 * i + 2) (by omega)).valuationIdentity_2,
    le _ _ (generalPositionSubmoduleZMod (p := p) (j := j) (a := 1) (b := 2 * i + 3) (by omega)).valuationIdentity_2] at e₁
  rw [SmulBoxMatrixInfixlData.elimBoxEq f₀ (m₀ 0 (by simp)) (m₀ 1 (by simp)) (m₀ (2 * i + 2) (by simp))
    (m₀ (2 * i + 3) (by simp))] at e₀
  simp only [zModSubmoduleZMod]
  rw [indNeZeroEq hψ (kV (by simpa using li.ne_zero 0) hB) k₂ li (i := 0)
      (by simp [zModIdentity_4, zModEqFinsupp])
      (by simp [zModEqFinsupp, Finsupp.single_apply]),
    indNeZeroEq hψ (kV (zModNeZero_2 0) (zModNeZero_2 1)) k₂ hLinearIndependentIdentity_11 (i := 0) (by simp [zModEqFinsupp])
      (by simp [zModEqFinsupp, Finsupp.single_apply]),
    zModIdentity_4, O.Z.addIdentity_9 hψ hLinearIndependentIdentity_11, ← boxIdentity, ← boxIdentity, e₁.trans e₀.symm]
  rfl
theorem subfieldInProof_3.flat (hΦ : subfieldInProof_3 O u Φ) (i : ℕ) :
    stableGLToRenaming _ evenEmbedding (subgroupZMod_7 p j i * subgroupZMod_13 p j i) • Φ ⊞₂ stableGLToRenaming _ evenEmbedding (subgroupZMod_13 p j i) • Φ =
    Φ ⊞₂ stableGLToRenaming _ evenEmbedding (subgroupZMod_13 p j i) • Φ := by
  have f := finrankIdentityEqSubmoduleSubfield_4 (p := p) (j := j) i
  have b₂ : column (subgroupZMod_12 p j i) (2 * i + 2) = basisVec (2 * i + 2) := (finrankIdentityEqSubmoduleSubfield_3 i).2.2 _ (by omega) (by omega)
  have b₃ : column (subgroupZMod_12 p j i) (2 * i + 3) = basisVec (2 * i + 3) := (finrankIdentityEqSubmoduleSubfield_3 i).2.2 _ (by omega) (by omega)
  have iterateAttributeLe := hΦ.move h hG (subgroupZMod_7 p j i * subgroupZMod_13 p j i)
  have maxInProof_6 := hΦ.move h hG (subgroupZMod_13 p j i)
  rw [f.1, f.2.1] at iterateAttributeLe
  rw [(finrankIdentityEqSubmoduleSubfield_2 i).1, (finrankIdentityEqSubmoduleSubfield_2 i).2.1] at maxInProof_6
  have hd : Disjoint ({0, 1} : Finset ℕ) {2 * i + 2, 2 * i + 3} := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    omega
  have xA :=
    prodMapInProof.aevalIdentity_2 h hG (coePairImagePairEq (f.1.trans (finrankIdentityEqSubmoduleSubfield_3 i).1.symm) (f.2.1.trans (finrankIdentityEqSubmoduleSubfield_3 i).2.1.symm)) iterateAttributeLe.1
  have xC := prodMapInProof.aevalIdentity_2 h hG (coePairImagePairEq ((finrankIdentityEqSubmoduleSubfield_2 i).1.trans b₂.symm) ((finrankIdentityEqSubmoduleSubfield_2 i).2.1.trans b₃.symm)) maxInProof_6.1
  have hAevalIdentityIdentity_6 := prodMapInProof.aevalIdentity_2 h hG (g' := 1) (coePairImagePairEq (finrankIdentityEqSubmoduleSubfield_2 i).1 (finrankIdentityEqSubmoduleSubfield_2 i).2.1) maxInProof_6.1
  have s₄ : submoduleAddSubmonoid 1 ({0, 1} ∪ {2 * i + 2, 2 * i + 3}) =
      submoduleAddSubmonoid (subgroupZMod_12 p j i) ({0, 1} ∪ {2 * i + 2, 2 * i + 3}) := by
    have m := fun l (hl : l ∈ ({0, 1} ∪ {2 * i + 2, 2 * i + 3} : Finset ℕ)) => aevalIdentityIffValuationBound (subgroupZMod_12 p j i) hl
    have m₁ := fun l (hl : l ∈ ({0, 1} ∪ {2 * i + 2, 2 * i + 3} : Finset ℕ)) =>
      aevalIdentityIffValuationBound (1 : stableGLModPow p j) hl
    refine rangeEqAeval (fun l hl => ?_) (fun l hl => ?_) <;>
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hl <;>
      rcases hl with (rfl | rfl) | (rfl | rfl)
    · have := sub_mem (m 0 (by simp)) (m (2 * i + 2) (by simp))
      rwa [(finrankIdentityEqSubmoduleSubfield_3 i).1, b₂, add_sub_cancel_right] at this
    · have := sub_mem (m 1 (by simp)) (m (2 * i + 3) (by simp))
      rwa [(finrankIdentityEqSubmoduleSubfield_3 i).2.1, b₃, add_sub_cancel_right] at this
    · exact (show basisVec (2 * i + 2) ∈ _ from b₂ ▸ m (2 * i + 2) (by simp))
    · exact (show basisVec (2 * i + 3) ∈ _ from b₃ ▸ m (2 * i + 3) (by simp))
    · rw [(finrankIdentityEqSubmoduleSubfield_3 i).1]
      exact add_mem (m₁ 0 (by simp)) (m₁ (2 * i + 2) (by simp))
    · rw [(finrankIdentityEqSubmoduleSubfield_3 i).2.1]
      exact add_mem (m₁ 1 (by simp)) (m₁ (2 * i + 3) (by simp))
    · rw [b₂]
      exact m₁ _ (by simp)
    · rw [b₃]
      exact m₁ _ (by simp)
  apply dist_eq_zero.1
  rw [← (distIdentity_9 h hG O.T (prodMapInProof.uMembership (prodMapInProof.box h hG hd xA xC))
      (prodMapInProof.uMembership (prodMapInProof.aevalIdentity_2 h hG s₄ (prodMapInProof.box h hG hd hΦ.isUnitComap hAevalIdentityIdentity_6)))).1,
    (distIdentity_9 h hG O.T (prodMapInProof.uMembership xA) (prodMapInProof.uMembership xC)).2.1,
    (distIdentity_9 h hG O.T (prodMapInProof.uMembership hΦ.isUnitComap) (prodMapInProof.uMembership hAevalIdentityIdentity_6)).2.1,
    show O.T.embed.mapFiltration _ = _ from iterateAttributeLe.2.1, show O.T.embed.mapFiltration _ = _ from maxInProof_6.2.1,
    show O.T.embed.mapFiltration _ = _ from hΦ.grImpl,
    addIdentity_83 h hG i,
    dist_self]

omit h hG in
private theorem submoduleZModIdentity_26 {γ : mixedRenamingGroup} {I : Finset MixedAlphabetIndex} (hγ : Renaming γ.1 I) {l : ℕ}
    (hl : oneLeMulOfOneLeOfOneLe_2 p j l ∉ I)
    (ω : MixedSampleSpace) : evenForm (basisVec l : VectorModPow p j) (γ.1 ω) = evenForm (basisVec l) ω := by
  have := (coordIff (powBoundInProof_21 p j) (evenEmbedding l) (γ.1 ω) ω).2 (iffSubmoduleValuationBound.1 (hγ.1 ω) _ hl)
  rw [← submoduleZModEqCoord] at this
  exact this
theorem subfieldInProof_3.aevalEqU (hΦ : subfieldInProof_3 O u Φ) : IsFixedByStabilizer (submoduleZMod_9 p j 0 1) Φ := by
  intro γ hγ
  have hvImpl : ∀ ω, submoduleZMod_9 p j 0 1 (γ.1 ω) = submoduleZMod_9 p j 0 1 ω := fun ω => by
    simpa using (congrFun hγ (γ.1 ω)).symm
  obtain ⟨J, hJImpl⟩ := γ.2
  obtain ⟨m, hm⟩ := atTopIdentity (p := p) (j := j) (J ∪ flatInProof p j 0 1)
  have hLeRflIdentity_20 := hm m le_rfl
  have signIdentity := Finset.disjoint_union_right.1 hLeRflIdentity_20
  have f := finrankIdentityEqSubmoduleSubfield_4 (p := p) (j := j) m
  have mem₂ : oneLeMulOfOneLeOfOneLe_2 p j (2 * m + 2) ∈ flatInProof p j (2 * m + 2) (2 * m + 3) := by simp [flatInProof]
  have hFlatIdentity_3 : oneLeMulOfOneLeOfOneLe_2 p j (2 * m + 3) ∈ flatInProof p j (2 * m + 2) (2 * m + 3) := by simp [flatInProof]
  have hRenaming : ∀ (δ : mixedRenamingGroup) (I : Finset MixedAlphabetIndex), Renaming δ.1 I →
      Disjoint (flatInProof p j (2 * m + 2) (2 * m + 3)) I →
      ∀ (g : stableGLModPow p j) {y : W.M.F}, (matrixZModSubgroupZMod_2 g 0 1).subringInProof_3 y →
      (matrixZModSubgroupZMod_2 g 0 1).evalEqFderiv = outsidePartition (flatInProof p j (2 * m + 2) (2 * m + 3)) →
      (∀ ω, evenForm (column g 0) (δ.1 ω) = evenForm (column g 0) ω) → (∀ ω, evenForm (column g 1) (δ.1 ω) = evenForm (column g 1) ω) →
      δ • y = y := by
    intro δ I hδ hd g y hy hc e₀ e₁
    refine yIdentity_8 hy (fun ω => ?_) (fun a b hab => ?_)
    · have e := submoduleZModFinrankIdentity_5 g (zero_ne_one (α := ℕ))
      rw [FamElimInrDepNilData.Is] at e
      rw [← e]
      show pairVariables (evenForm (column g 0)) (evenForm (column g 1)) (δ.1 ω) = pairVariables (evenForm (column g 0)) (evenForm (column g 1)) ω
      simp only [pairVariables, e₀, e₁]
    · rw [hc] at hab ⊢
      exact disjointRight hδ hd hab
  have w₂ := submoduleZModIdentity_26 hJImpl (fun h => Finset.disjoint_left.1 signIdentity.1 mem₂ h)
  have w₃ := submoduleZModIdentity_26 hJImpl (fun h => Finset.disjoint_left.1 signIdentity.1 hFlatIdentity_3 h)
  have zIdentity_18 : γ • stableGLToRenaming _ evenEmbedding (subgroupZMod_7 p j m * subgroupZMod_13 p j m) • Φ = stableGLToRenaming _ evenEmbedding (subgroupZMod_7 p j m * subgroupZMod_13 p j m) • Φ :=
    hRenaming γ J hJImpl signIdentity.1 _ (hΦ.move h hG _).2.2
      (subgroupPowBoundEq ⟨by omega, by omega⟩ f.2.2.1 f.2.2.2.1 f.2.2.2.2)
      (fun ω => by
        rw [f.1, submoduleZModIdentity_23]
        exact congrArg₂ (· + ·) (congrArg Prod.fst (hvImpl ω)) (w₂ ω))
      (fun ω => by
        rw [f.2.1, submoduleZModIdentity_23]
        exact congrArg₂ (· + ·) (congrArg Prod.snd (hvImpl ω)) (w₃ ω))
  have hSubgroupZModIdentity_3 := subgroupPowBoundEq (g := subgroupZMod_13 p j m) ⟨by omega, by omega⟩ (finrankIdentityEqSubmoduleSubfield_2 m).2.2.1 (finrankIdentityEqSubmoduleSubfield_2 m).2.2.2.1
    (finrankIdentityEqSubmoduleSubfield_2 m).2.2.2.2
  have hLtSuccSelfIdentity : RenamingDisjointCondition (flatInProof p j (2 * m + 2) (2 * m + 3)) (stableGLToRenaming _ evenEmbedding (subgroupZMod_13 p j m) • Φ) :=
    fun δ I hδ hd =>
    hRenaming δ I hδ hd _ (hΦ.move h hG _).2.2 hSubgroupZModIdentity_3
      (fun ω => by
        rw [(finrankIdentityEqSubmoduleSubfield_2 m).1]
        exact submoduleZModIdentity_26 hδ (fun h => Finset.disjoint_left.1 hd mem₂ h) ω)
      (fun ω => by
        rw [(finrankIdentityEqSubmoduleSubfield_2 m).2.1]
        exact submoduleZModIdentity_26 hδ (fun h => Finset.disjoint_left.1 hd hFlatIdentity_3 h) ω)
  have isCartanSubalgebraEqC : γ • stableGLToRenaming _ evenEmbedding (subgroupZMod_13 p j m) • Φ = stableGLToRenaming _ evenEmbedding (subgroupZMod_13 p j m) • Φ :=
    hLtSuccSelfIdentity γ J hJImpl signIdentity.1
  have fl := hΦ.flat h hG m
  have e : γ • Φ ⊞₂ stableGLToRenaming _ evenEmbedding (subgroupZMod_13 p j m) • Φ = Φ ⊞₂ stableGLToRenaming _ evenEmbedding (subgroupZMod_13 p j m) • Φ := by
    have := congrArg (γ • ·) fl
    simp only [isometrySmulLipschitzWithEq, zIdentity_18, isCartanSubalgebraEqC] at this
    rw [← this, fl]
  have hFlatIdentity_4 : StepIntegrableCondition W (flatInProof p j (2 * m + 2) (2 * m + 3)) (γ • Φ) :=
    ((hΦ.on.mono (Finset.subset_union_right (s₁ := J))).renaming (renamingInProof_5 hJImpl _)).existsMvPolynomialAeval hLeRflIdentity_20
  have := (distIdentity_21 (B := FamElimInrDepNilData.cardLeMul _) ((subfieldInProof_3.topInProof_2 hΦ).g _) (subringIff.2 hLtSuccSelfIdentity) (iffInvOneOneSmul.2 hFlatIdentity_4)
    (iffInvOneOneSmul.2 (hΦ.on.existsMvPolynomialAeval signIdentity.2))).1
  rw [boxMidIdentityEq _ (γ • Φ), boxMidIdentityEq _ Φ, e, dist_self] at this
  exact dist_eq_zero.1 this.symm
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.LevelLift
