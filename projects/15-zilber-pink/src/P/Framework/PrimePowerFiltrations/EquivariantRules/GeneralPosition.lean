module

public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.LevelLift
open RadialMetricAction IsCompleteCAT0
variable {K : Type} [Field K] {W : GaussianGeometry K} {Γ Δ Θ : Type}

theorem equivOfBijective [Fintype Γ] [Fintype Δ] {E : MixedSampleSpace → Γ} (h : IsUniformLocal E) {f : Γ → Δ}
    (hf : Function.Bijective f) :
    IsUniformLocal (f ∘ E) :=
  h.comp (uniqueApplySymmApply (Equiv.ofBijective f hf))
theorem dependsOnGt (Z : MixedSampleSpace → Γ) (f : Γ → Δ) : IsDeterminedBy (f ∘ Z) Z :=
  ExportDependsOnTheory.dependsOnGt Z f
theorem submoduleInjective (Z : MixedSampleSpace → Γ) (Z' : MixedSampleSpace → Δ) : IsDeterminedBy Z (pairVariables Z Z') :=
  ExportDependsOnTheory.submoduleInjective Z Z'
theorem submoduleInjective_2 (Z : MixedSampleSpace → Γ) (Z' : MixedSampleSpace → Δ) : IsDeterminedBy Z' (pairVariables Z Z') :=
  ExportDependsOnTheory.submoduleInjective_2 Z Z'
theorem setoidEqIff {B : FamElimInrDepNilData} {Z : MixedSampleSpace → Γ} (h : B.Is Z) {f : Γ → Δ} (hf : Function.Injective f) :
    B.Is (f ∘ Z) := by
  rw [FamElimInrDepNilData.Is, ← h]
  exact Setoid.ext fun _ _ => hf.eq_iff
theorem submoduleSubmoduleMatrix {B : FamElimInrDepNilData} {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : B.Is Z) (h' : IsDeterminedBy Z' Z) :
    B.SetoidKerCondition Z' := by
  rw [FamElimInrDepNilData.SetoidKerCondition, ← h]
  exact setoidBound_2 h'
theorem subringInProof_29 {B : FamElimInrDepNilData} {Z : MixedSampleSpace → Γ} (h : B.Is Z) {y : W.M.F} (hy : IsFixedByStabilizer Z y) : B.subringInProof_3 y :=
  hy.on h.ge
structure GeneralPositionImpl [Fintype Γ] (I : Finset MixedAlphabetIndex) (e : MixedSampleSpace → Γ) : Prop where
  valuationIdentity_2 : IsUniformLocal e
  is : (FamElimInrDepNilData.cardLeMul I).Is e

namespace GeneralPositionImpl
variable [Fintype Γ] [Fintype Δ] {I J : Finset MixedAlphabetIndex} {e : MixedSampleSpace → Γ} {w : MixedSampleSpace → Δ}
theorem mvPolynomialEqZero (h : GeneralPositionImpl I e) : DependsOn e (I : Set MixedAlphabetIndex) :=
  ExportDependsOnTheory.dependsOnInProof_2 h.is
theorem pEqZero (h : GeneralPositionImpl I e) (h' : GeneralPositionImpl J w) (hd : Disjoint I J) : Indep e w :=
  indepInProof h.mvPolynomialEqZero h'.mvPolynomialEqZero hd
theorem evalEqZero (h : GeneralPositionImpl I e) (h' : GeneralPositionImpl J w) (hd : Disjoint I J) : GeneralPositionImpl (I ∪ J) (pairVariables e w) :=
  ⟨indepIff.2 ⟨h.valuationIdentity_2, h'.valuationIdentity_2, h.pEqZero h' hd⟩, by
    rw [ExportDependsOnTheory.setoidIff, setoidIdentity_9, ExportDependsOnTheory.setoidIff.1 h.is,
      ExportDependsOnTheory.setoidIff.1 h'.is, valuationBoundIdentity_3]⟩
theorem bijectiveGtSmoothCurve (h : GeneralPositionImpl I e) {f : Γ → Δ} (hf : Function.Bijective f) : GeneralPositionImpl I (f ∘ e) :=
  ⟨equivOfBijective h.valuationIdentity_2 hf, setoidEqIff h.is hf.injective⟩
theorem renamingZIdentity (h : GeneralPositionImpl I e) {y : W.M.F} (hy : IsFixedByStabilizer e y) : RenamingDisjointCondition I y :=
  hy.renamingZIdentity h.mvPolynomialEqZero
theorem unionIdentity (h' : GeneralPositionImpl J w) (hd : Disjoint I J) : negCoordinateFiltration W I = entropyFiltration W w ⊞₂ negCoordinateFiltration W (I ∪ J) := by
  rw [ArithmeticProofFramework.ResidueGeometry.unionIdentity hd]
  show W.F _ ⊞₂ _ = W.F _ ⊞₂ _
  rw [ExportDependsOnTheory.setoidIff.1 h'.is]
  rfl
end GeneralPositionImpl

private theorem setoidKer_5 {S : Finset MixedAlphabetIndex} {z : MixedSampleSpace → Γ} (hz : (FamElimInrDepNilData.cardLeMul S).Is z) {g : mixedRenamingGroup}
    (hg : moveVar g z = z) : (FamElimInrDepNilData.mk g S).Is z := by
  show Setoid.ker z = SamplePartition.move g.1 (coordinatePartition S)
  rw [← ExportDependsOnTheory.setoidIff.1 hz, ← setoidEqElimInr, hg]

private theorem locIdentity_33 [Fintype Δ] {S₁ S₂ S : Finset MixedAlphabetIndex} (hd : Disjoint S₁ S₂)
    (hS : S₁ ∪ S₂ = S) {g : mixedRenamingGroup} (hg : Renaming g.1 S) {z : MixedSampleSpace → Δ} (hz : GeneralPositionImpl S₂ z) :
    (FamElimInrDepNilData.mk g S₁).existsCharZeroIsAlgClosed W = entropyFiltration W (moveVar g z) ⊞₂ negCoordinateFiltration W S := by
  have hn : g • negCoordinateFiltration W S = negCoordinateFiltration W S :=
    (FamElimInrDepNilData.subIdentityBackEq (B := ⟨g, S⟩) (B' := FamElimInrDepNilData.cardLeMul S) hg.valuationBoundIdentity.2).trans (one_smul _ _)
  show g • negCoordinateFiltration W S₁ = _
  rw [hz.unionIdentity hd, hS, isometrySmulLipschitzWithEq, locIdentity g hz.valuationIdentity_2.1, hn]

private theorem chartImpl [Fintype Δ] {S : Finset MixedAlphabetIndex} {Z : MixedSampleSpace → Δ} (h : GeneralPositionImpl S Z) (F : Δ ≃ Δ) :
    ∃ g : mixedRenamingGroup, Renaming g.1 S ∧ moveVar g Z = F ∘ Z :=
  ResidueGeometry.conj h.mvPolynomialEqZero (ExportDependsOnTheory.dependsOnInProof_3 h.mvPolynomialEqZero (ExportDependsOnTheory.dependsOnGt Z F))
    (ExportDependsOnTheory.bothInProof h.valuationIdentity_2 (h.valuationIdentity_2.comp (uniqueApplySymmApply F)))

variable [W.IsDense]

theorem elimHzEq {B : FamElimInrDepNilData} {z : MixedSampleSpace → Γ} {z' : MixedSampleSpace → Δ} (h : Indep z z') (hz : B.SetoidKerCondition z)
    (hz' : B.SetoidKerCondition z') :
    entropyFiltration W z ⊞₂ (entropyFiltration W z' ⊞₂ B.existsCharZeroIsAlgClosed W) = entropyFiltration W (pairVariables z z') ⊞₂ B.existsCharZeroIsAlgClosed W := by
  rw [(entropyFiltration_pair_and_orthogonal_of_indep h).1, RadialMetricAction.IdealIndRenameBindData.elimInProof (topEqZero B) (topInProof_4 ((submoduleMatrix_3 h.1).on hz)).symm
    (topInProof_4 ((submoduleMatrix_3 h.2.1).on hz')).symm]
theorem boxIdentityElimEq {B : FamElimInrDepNilData} {x y : W.M.F} (hx : B.subringInProof_3 x) (hy : B.subringInProof_3 y) (θ : ℝ≥0) :
    x ⊞₂ θ • (y ⊞₂ B.existsCharZeroIsAlgClosed W) = (x ⊞₂ θ • y) ⊞₂ θ • B.existsCharZeroIsAlgClosed W := by
  rw [boxIdentity]
  exact (RadialMetricAction.IdealIndRenameBindData.elimInProof (RadialMetricAction.valueEqZero_12 (topEqZero B) θ) ((topInProof_4 hx).symm.stepCondition θ)
    (((topInProof_4 hy).symm.smul θ).stepCondition θ)).symm
variable [Fintype Γ] [AddCommGroup Γ]
structure SubmoduleSumNegDisjointData (θ : ℝ≥0) (M P : (MixedSampleSpace → Γ) → W.M.F) : Prop where
  powBoundInProof_57 : IsCenteredEquivariant M
  instProperSpaceMatrix : IsCenteredEquivariant P
  sum : ∀ e, IsUniformLocal e → P e ⊞₂ M e = θ • entropyFiltration W e
  le : Le M fun e => θ • entropyFiltration W e
  neg : ∀ e, IsUniformLocal e → M (fun ω => -e ω) = M e

def generalPosition_2 (W : GaussianGeometry K) (I : Finset MixedAlphabetIndex) (e w : MixedSampleSpace → Γ) : W.M.F :=
  entropyFiltration W (fun ω => e ω + w ω) ⊞₂ negCoordinateFiltration W I

variable {θ : ℝ≥0} {M P : (MixedSampleSpace → Γ) → W.M.F} {I J J' : Finset MixedAlphabetIndex} {e w w' : MixedSampleSpace → Γ}

omit [W.IsDense] in
private theorem unionGtAdd (he : GeneralPositionImpl I e) (hw : GeneralPositionImpl J w) (hd : Disjoint I J) :
    RenamingDisjointCondition (I ∪ J) (entropyFiltration W fun ω => e ω + w ω) :=
  have f := ExportDependsOnTheory.dependsOnGt (pairVariables e w) fun p : Γ × Γ => p.1 + p.2
  (he.evalEqZero hw hd).renamingZIdentity ((submoduleMatrix_3 ((he.evalEqZero hw hd).valuationIdentity_2.1.rootSharpMordellConjecture f)).mono f)

private theorem unionIdentity_19 (he : GeneralPositionImpl I e) (hw : GeneralPositionImpl J w) (hw' : GeneralPositionImpl J' w') (hd : Disjoint I J)
    (hd' : Disjoint I J') (hJImpl : Disjoint J J') {g : mixedRenamingGroup} (hg : Renaming g.1 (J ∪ J' ∪ I))
    (ge : moveVar g e = fun ω => e ω + w ω + w' ω) (hLocIdentity_35 : moveVar g w' = w') :
    (FamElimInrDepNilData.mk g J).existsCharZeroIsAlgClosed W = generalPosition_2 W (I ∪ J) e w := by
  have h₂ : Disjoint (I ∪ J) J' := Finset.disjoint_union_left.2 ⟨hd', hJImpl⟩
  rw [locIdentity_33 (Finset.disjoint_union_right.2 ⟨hd.symm, hJImpl⟩) (by ext; simp; tauto) hg
    (he.evalEqZero hw' hd')]
  show entropyFiltration W (pairVariables (moveVar g e) (moveVar g w')) ⊞₂ _ = _
  rw [ge, hLocIdentity_35, generalPosition_2, GeneralPositionImpl.unionIdentity hw' h₂, show I ∪ J ∪ J' = J ∪ J' ∪ I by ext; simp; tauto,
    ← RadialMetricAction.IdealIndRenameBindData.elimInProof (evalIffSmul_4 (submoduleSize_3 _))
      (evalIffSmul_2 (submoduleSize_3 _) ((unionGtAdd he hw hd).mono ?_).comapBound).symm
      (evalIffSmul_2 (submoduleSize_3 _) ((hw'.renamingZIdentity (submoduleMatrix_3 hw'.valuationIdentity_2.1)).mono ?_).comapBound).symm,
    ← (entropyFiltration_pair_and_orthogonal_of_indep (((he.evalEqZero hw hd).pEqZero hw' h₂).mono
      (ExportDependsOnTheory.dependsOnGt _ fun p : Γ × Γ => p.1 + p.2) (ExportDependsOnTheory.submoduleInjectiveSubmodule _))).1]
  · congr 1
    exact leAntisymmSetoidBoundEq (ExportDependsOnTheory.dependsOnGt (pairVariables _ w') fun p : Γ × Γ => (p.1 + p.2, p.2))
      fun x y h => by
        simp only [pairVariables, Prod.mk.injEq] at h ⊢
        exact ⟨by simpa [h.2] using h.1, h.2⟩
  all_goals intro x hx; simp at hx ⊢; tauto

omit [W.IsDense] in
private theorem edgesEq (he : GeneralPositionImpl I e) (hw : GeneralPositionImpl J w) (hd : Disjoint I J) :
    ∃ B : FamElimInrDepNilData, B.Is e ∧ B.existsCharZeroIsAlgClosed W = generalPosition_2 W (I ∪ J) e w := by
  obtain ⟨g, hg, h⟩ := chartImpl (he.evalEqZero hw hd) (Equiv.prodShear (Equiv.refl Γ) Equiv.addLeft)
  exact ⟨_, setoidKer_5 he.is (congrArg (Prod.fst ∘ ·) h),
    (locIdentity_33 hd rfl hg hw).trans
      (congrArg (entropyFiltration W · ⊞₂ negCoordinateFiltration W (I ∪ J)) (congrArg (Prod.snd ∘ ·) h))⟩

omit [W.IsDense] in
theorem unionIdentity_3 (he : GeneralPositionImpl I e) (hw : GeneralPositionImpl J w) (hd : Disjoint I J) :
    (∃ B : FamElimInrDepNilData, B.Is e ∧ B.existsCharZeroIsAlgClosed W = generalPosition_2 W (I ∪ J) e w) ∧
      ∃ B : FamElimInrDepNilData, B.Is w ∧ B.existsCharZeroIsAlgClosed W = generalPosition_2 W (I ∪ J) e w := by
  refine ⟨edgesEq he hw hd, ?_⟩
  simpa only [generalPosition_2, add_comm (w _), Finset.union_comm J I] using edgesEq (W := W) hw he hd.symm
omit [W.IsDense] in
theorem isClosedBox (he : GeneralPositionImpl I e) (hw : GeneralPositionImpl J w) (hd : Disjoint I J) :
    RenamingDisjointCondition (I ∪ J) (generalPosition_2 W (I ∪ J) e w) :=
  (isClosedInProof (I ∪ J)).1.box _ (unionGtAdd he hw hd) _ (moveIdentity_4 (PartitionPath.submoduleCondition_2 le_top))
theorem SubmoduleSumNegDisjointData.swap (h : SubmoduleSumNegDisjointData θ M P) (he : GeneralPositionImpl I e) (hw : GeneralPositionImpl J w) (hd : Disjoint I J) :
    M e ⊞₂ θ • generalPosition_2 W (I ∪ J) e w = M w ⊞₂ θ • generalPosition_2 W (I ∪ J) e w := by
  have k := h.le (fun ω => -e ω) (fun ω => e ω + w ω) ((he.evalEqZero hw hd).valuationIdentity_2.comp
    (uniqueApplySymmApply (Equiv.prodShear (Equiv.neg Γ) Equiv.addLeft)))
  simp only [neg_add_cancel_left, h.neg e he.valuationIdentity_2] at k
  unfold generalPosition_2
  rw [← oneSmulDisjointEq, boxIdentityElimEq
    (subringIff.2 ((he.renamingZIdentity (h.powBoundInProof_57.eqv.aevalEqU he.valuationIdentity_2)).mono Finset.subset_union_left))
    (subringIff.2 (unionGtAdd he hw hd)), boxIdentityElimEq
    (subringIff.2 ((hw.renamingZIdentity (h.powBoundInProof_57.eqv.aevalEqU hw.valuationIdentity_2)).mono Finset.subset_union_right))
    (subringIff.2 (unionGtAdd he hw hd)), ← k]
theorem SubmoduleSumNegDisjointData.topInProof (h : SubmoduleSumNegDisjointData θ M P) (hw : IsUniformLocal w) {B : FamElimInrDepNilData} (hB : B.Is w) :
    (M w ⊞₂ θ • B.existsCharZeroIsAlgClosed W) ⊞₂ P w = 0 ∧ IsPolarToInvariants (M w ⊞₂ θ • B.existsCharZeroIsAlgClosed W) ∧ B.subringInProof_3 (M w ⊞₂ θ • B.existsCharZeroIsAlgClosed W) := by
  have hopImpl := RadialMetricAction.valueEqZero_12 (topEqZero (W := W) B) θ
  have mulIdentity_396 := (h.powBoundInProof_57.eqv.aevalEqU hw).on hB.ge
  have h₀ : (M w ⊞₂ θ • B.existsCharZeroIsAlgClosed W) ⊞₂ P w = 0 := by
    rw [boxMidIdentityEq _ (P w), ← RadialMetricAction.IdealIndRenameBindData.elimInProof hopImpl
      ((topInProof_4 ((h.instProperSpaceMatrix.eqv.aevalEqU hw).on hB.ge)).symm.stepCondition θ) ((topInProof_4 mulIdentity_396).symm.stepCondition θ),
      h.sum w hw, ← hB.top (W := W), boxMidIdentityEq, hopImpl]
  refine ⟨h₀, fun p hp => ?_,
    (subringIsClosed B).1.box _ mulIdentity_396 _ ((subringIsClosed B).1.smul θ _ (FamElimInrDepNilData.subringTop B).2)⟩
  simpa [h₀, matrixIdentity p, (h.instProperSpaceMatrix.isCentered w hw).matrixEqZero_10 ((h.instProperSpaceMatrix.eqv.aevalEqU hw).monoSubsetUnionLeft hw.1) hp] using
    matrixBound p (M w ⊞₂ θ • B.existsCharZeroIsAlgClosed W) (P w)
theorem SubmoduleSumNegDisjointData.supportIdentity (h : SubmoduleSumNegDisjointData θ M P) (he : GeneralPositionImpl I e) (hw : GeneralPositionImpl J w) (hw' : GeneralPositionImpl J' w')
    (hd : Disjoint I J) (hd' : Disjoint I J') (hJImpl : Disjoint J J') :
    conePairing (M e ⊞₂ θ • generalPosition_2 W (I ∪ J') e w') (M e ⊞₂ θ • generalPosition_2 W (I ∪ J) e w) = 0 ∧
      conePairing (M e ⊞₂ θ • generalPosition_2 W (I ∪ J') e w') (P w) = 0 := by
  obtain ⟨g, hg, hc⟩ := chartImpl ((hw.evalEqZero hw' hJImpl).evalEqZero he (Finset.disjoint_union_left.2
    ⟨hd.symm, hd'.symm⟩)) (Equiv.prodShear (Equiv.refl _) fun p : Γ × Γ =>
      (Equiv.addRight p.1).trans (Equiv.addRight p.2))
  have ge : moveVar g e = fun ω => e ω + w ω + w' ω := congrArg (Prod.snd ∘ ·) hc
  have subInProof_6 : moveVar g w = w := congrArg (Prod.fst ∘ Prod.fst ∘ ·) hc
  have hLocIdentity_35 : moveVar g w' = w' := congrArg (Prod.snd ∘ Prod.fst ∘ ·) hc
  rw [h.swap he hw hd, h.swap he hw' hd', ← unionIdentity_19 he hw hw' hd hd' hJImpl hg ge hLocIdentity_35,
    ← unionIdentity_19 he hw' hw hd' hd hJImpl.symm (Finset.union_comm J J' ▸ hg)
      (ge.trans (funext fun ω => add_right_comm _ _ _)) subInProof_6]
  have o := h.topInProof hw.valuationIdentity_2 (setoidKer_5 hw.is subInProof_6)
  have o' := h.topInProof hw'.valuationIdentity_2 (setoidKer_5 hw'.is hLocIdentity_35)
  have sp := (arithmeticCondition_8 g hJImpl).symm
  exact ⟨matrixEqZero_8 o'.2.1 o'.2.2 (sp.subringIffSubmoduleMatrix o.2.2),
    matrixEqZero_8 o'.2.1 o'.2.2 (sp.subringIffSubmoduleMatrix ((h.instProperSpaceMatrix.eqv.aevalEqU hw.valuationIdentity_2).on (setoidKer_5 hw.is subInProof_6).ge))⟩
theorem SubmoduleSumNegDisjointData.grpOver (h : SubmoduleSumNegDisjointData θ M P) (he : GeneralPositionImpl I e) {J : ℕ → Finset MixedAlphabetIndex} {w : ℕ → MixedSampleSpace → Γ}
    (hw : ∀ i, GeneralPositionImpl (J i) (w i)) (hd : ∀ i, Disjoint I (J i))
    (hJImpl : ∀ i i', i ≠ i' → Disjoint (J i) (J i'))
    {ξ : W.M.F} (hξ : IsFixedByStabilizer e ξ) (hip : θ * conePairing ξ (entropyFiltration W e) ≤ conePairing ξ (M e)) (n : ℕ) :
    radius (grpOver (fun i => (ξ ⊞₂ M e) ⊞₂ θ • generalPosition_2 W (I ∪ J i) e (w i)) n) ^ 2 ≤
            radius ξ ^ 2 + radius (P e) ^ 2 / (n + 1) ∧
      dist (grpOver (fun i => (ξ ⊞₂ M e) ⊞₂ θ • generalPosition_2 W (I ∪ J i) e (w i)) n) ξ ^ 2 ≤
        radius (P e) ^ 2 / (n + 1) := by
  have ihInProof_2 : ∀ i, (M e ⊞₂ θ • generalPosition_2 W (I ∪ J i) e (w i)) ⊞₂ P (w i) = 0 := fun i => by
    obtain ⟨B, hB, hn⟩ := (unionIdentity_3 (W := W) he (hw i) (hd i)).2
    rw [h.swap he (hw i) (hd i), ← hn]
    exact (h.topInProof (hw i).valuationIdentity_2 hB).1
  have hP : ∀ i, conePairing ξ (P (w i)) = 0 := fun i => (matrixIdentity _ _).trans (matrixEqZero_3
    (he.pEqZero (hw i) (hd i)).symm (h.instProperSpaceMatrix.isCentered _ (hw i).valuationIdentity_2) (h.instProperSpaceMatrix.eqv.aevalEqU (hw i).valuationIdentity_2) hξ)
  have hm : ∀ i, (ξ ⊞₂ M e) ⊞₂ θ • generalPosition_2 W (I ∪ J i) e (w i) =
      ξ ⊞₂ (M e ⊞₂ θ • generalPosition_2 W (I ∪ J i) e (w i)) ∧
        0 ≤ conePairing ξ (M e ⊞₂ θ • generalPosition_2 W (I ∪ J i) e (w i)) := fun i => by
    obtain ⟨B, hB, hn⟩ := (unionIdentity_3 (W := W) he (hw i) (hd i)).1
    have hopImpl := RadialMetricAction.valueEqZero_12 (topEqZero (W := W) B) θ
    have hTopIdentity_45 := (topInProof_4 (hξ.on hB.ge)).symm.stepCondition θ
    have pM := (topInProof_4 ((h.powBoundInProof_57.eqv.aevalEqU he.valuationIdentity_2).on hB.ge)).symm.stepCondition θ
    have e₁ := hTopIdentity_45.symm
    rw [RadialMetricAction.IdealIndRenameBindData, matrixIdentity_2, hB.top] at e₁
    rw [← hn, RadialMetricAction.IdealIndRenameBindData.matrixBound hopImpl pM hTopIdentity_45]
    exact ⟨RadialMetricAction.IdealIndRenameBindData.elimInProof hopImpl hTopIdentity_45 pM, by linarith⟩
  rw [funext fun i => (hm i).1]
  refine grpOverLeDist (P := fun i => P (w i)) ihInProof_2 (fun i => ⟨le_antisymm ?_ (hm i).2, hP i⟩)
    (fun i i' hNeInProof => h.supportIdentity he (hw i) (hw i') (hd i) (hd i') (hJImpl i i' (Ne.symm hNeInProof)))
    (fun i => ?_) n
  · have h₁ := matrixBound ξ (M e ⊞₂ θ • generalPosition_2 W (I ∪ J i) e (w i)) (P (w i))
    rw [ihInProof_2 i, hP i, matrixEqZero] at h₁
    linarith
  · obtain ⟨g, hg⟩ := conj' he.valuationIdentity_2.1 (hw i).valuationIdentity_2.1
      (ExportDependsOnTheory.bothInProof he.valuationIdentity_2 (hw i).valuationIdentity_2)
    rw [← (RadialMetricAction.matrixIdentity_21 (ihInProof_2 i)).1, ← hg, ← h.instProperSpaceMatrix.eqv g e he.valuationIdentity_2, radius, radius,
      ← dist_smul g (P e) 0, valueEqZero_4]
end ArithmeticProofFramework.ResidueGeometry.LevelLift
