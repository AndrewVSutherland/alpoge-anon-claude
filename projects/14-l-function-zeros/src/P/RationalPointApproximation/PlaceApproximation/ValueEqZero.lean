module

public import P.RationalPointApproximation.PlaceApproximation.IndepCondition
public import P.RationalPointApproximation.PlaceApproximation.ZModIdentity
public import P.RationalPointApproximation.PlaceApproximation.MatrixIdentity
public import P.RationalPointApproximation.PlaceApproximation.DisjointBiUnionLeftDisjoint
public import P.RationalPointApproximation.PlaceApproximation.IsRatExt
public import P.RationalPointApproximation.StepIntegrals.IntegralIdentityEqBoundedDegree
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.InlBound
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.ExactModel
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

@[expose] public section

noncomputable section

namespace ArtinLSeries.PlaceApproximation.IsGaloisREqTheory

open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field ArtinLSeries.PlaceApproximation.ClosedImpl
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : SubmoduleMaskElimMaskData L} {p : valuationSubringInProof L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

private theorem stepInProof_20 {J : Finset MixedAlphabetIndex} {x : h.W.M.F} (hx : RenamingDisjointCondition J x) (a : ℝ) :
    RenamingDisjointCondition J (L2Filtration.ofLatticeElement (x.step a)) := by
  intro g I' hg hd
  have e : h.W.actFiltration g x = x := hx g I' hg hd
  show h.W.actFiltration g (L2Filtration.ofLatticeElement (x.step a)) = L2Filtration.ofLatticeElement (x.step a)
  refine L2Filtration.ext (funext fun b => ?_)
  rw [GaussianGeometry.stepEqAct, L2Filtration.stepEqBot_2]
  split_ifs
  · simp
  · rw [← GaussianGeometry.stepEqAct, e]
  · simp

private theorem unfoldInProof_27 {J : Finset MixedAlphabetIndex} {w : h.W.M.F} (hw : RenamingDisjointCondition J w) : RenamingDisjointCondition J w.shiftByNegFirstMoment := by
  intro g I' hg hd
  have e : h.W.actFiltration g w = w := hw g I' hg hd
  show h.W.actFiltration g w.shiftByNegFirstMoment = w.shiftByNegFirstMoment
  unfold L2Filtration.shiftByNegFirstMoment
  rw [GaussianGeometry.natAbsIdentity_3, e]

private theorem unfoldPlaceEq_3 (n : (h.detEqFromCols p).T.toLatticeSystem.X) (z : h.W.M.F) :
    mvPolynomialEqLam (h.detEqFromCols p) n z.shiftByNegFirstMoment = mvPolynomialEqLam (h.detEqFromCols p) n z := by
  unfold mvPolynomialEqLam
  split_ifs with hb
  · simp only [GeometryPlace.isUnitIffEval, L2Filtration.midEq (ZeroFreeHalfPlane.Field.IntegralNonposBasicTheory.matrixIdentity_7 h.toExt)]
  · rfl

private theorem existsNilCons_5 (l : List h.W.M.F) (hl : ∀ x ∈ l, ∃ I : Finset MixedAlphabetIndex, RenamingDisjointCondition I x) :
    ∃ J₀ : Finset MixedAlphabetIndex, ∀ x ∈ l, RenamingDisjointCondition J₀ x := by
  classical
  induction l with
  | nil => exact ⟨∅, by simp⟩
  | cons a l ih =>
    obtain ⟨I, hI⟩ := hl a (by simp)
    obtain ⟨J, hJImpl⟩ := ih (fun x hx => hl x (by simp [hx]))
    refine ⟨I ∪ J, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hI.mono Finset.subset_union_left
    · exact (hJImpl x hx).mono Finset.subset_union_right

theorem matrixBound_142 (U : IndepCondition h p ℓ A ρ o) (i : ι) {J : Finset MixedAlphabetIndex} (hJImpl : Disjoint U.I₀ J)
    {x : h.W.M.F} (hx : RenamingDisjointCondition J x) (a : ℝ) :
    conePairing (U.s.toExtInProof_2.polynomialIdentity (U.hMap_8 i).1).shiftByNegFirstMoment (L2Filtration.ofLatticeElement (U.s.toExtInProof_2.res.red (x.step a))).shiftByNegFirstMoment ≤ U.e := by
  have hm1 := ZeroFreeHalfPlane.Field.IntegralNonposBasicTheory.matrixIdentity_7 h.toExt
  rw [← ArtinLSeries.LamDenseIsDenseLamData.matrixIdentity_336 U.s.toExtInProof_2.res (U.hMap_8 i).1 (x.step a)]
  have hvImpl : U.s.toExtInProof_2.integralIdentity (U.s.toExtInProof_2.isUnitIffEval (L2Filtration.ofLatticeElement (x.step a))) = 0 := ZeroFreeHalfPlane.Field.QuantitativeImpl.LeTopExfalsoTheory.integralIdentityEqZero_2 _ _
  change U.s.toExtInProof_2.b (U.hMap_8 i).1 (U.s.toExtInProof_2.isUnitIffEval (L2Filtration.ofLatticeElement (x.step a))) ≤ U.e
  rw [U.s.toExtEqPairCondition (U.hMap_8 i).1 hvImpl, U.s.toExtEqInl]
  obtain ⟨J₀, hJ₀⟩ := existsNilCons_5 U.s.logDetEqMax (fun z hz => let ⟨I', _, hI'⟩ := U.s.signIdentity z hz; ⟨I', hI'⟩)
  obtain ⟨σ, hToExt_14, hyyInProof, labOfApply, hfarImpl, -, hSigEqMulLeMulOfNonnegRight⟩ := existsSubgroupEquivInl U.s J₀ hJ₀ hJImpl
  have hind : RenamingDisjointCondition J (L2Filtration.ofLatticeElement (x.step a)) := stepInProof_20 hx a
  have e1 := ArtinLSeries.PlaceApproximation.DistTriangleDistCommTheory.pairConditionIdentity_2 U.s σ hToExt_14 ((inlInProof_7 h.toExt).φ (U.hMap_8 i).1) ((inlInProof_7 h.toExt).φ (L2Filtration.ofLatticeElement (x.step a)))
  rw [hyyInProof _ (U.overLine i).1] at e1
  obtain ⟨g0Impl, hg0⟩ := (inlInProof_7 h.toExt).spec J
  have hφ : (inlInProof_7 h.toExt).φ (L2Filtration.ofLatticeElement (x.step a)) = g0Impl • L2Filtration.ofLatticeElement (x.step a) := hg0 _ hind
  have hI1 : StepCondition (L2Filtration.ofLatticeElement (x.step a)) 1 := by
    refine ⟨by rw [L2Filtration.stepEqBot_2, if_pos (by norm_num)], fun b hb => ?_⟩
    rw [L2Filtration.stepEqBot_2, if_neg (by linarith), if_neg (by linarith)]
  have extInProof_6 : StepCondition (σ • (inlInProof_7 h.toExt).φ (L2Filtration.ofLatticeElement (x.step a))) 1 := by
    rw [hφ, GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.arithmeticActionLeftMulMatrix]
    exact ZeroFreeHalfPlane.Field.IntegralNonposBasicTheory.stepCondition_9 h.toExt σ (ZeroFreeHalfPlane.Field.IntegralNonposBasicTheory.stepCondition_9 h.toExt g0Impl hI1)
  have hToExtEqBy : radius (σ • (inlInProof_7 h.toExt).φ (L2Filtration.ofLatticeElement (x.step a))) ≤ 1 := by
    rw [hφ, ArtinLSeries.LamDenseIsDenseLamData.PeelDisjointOfSubsetRightTheory.distSmulHgEq, ArtinLSeries.LamDenseIsDenseLamData.PeelDisjointOfSubsetRightTheory.distSmulHgEq]
    exact ArithmeticProofFramework.ResidueGeometry.ExpectSumCommExpectConstTheory.oneBound_3 hm1 _
  have hA : (σ • (inlInProof_7 h.toExt).φ (L2Filtration.ofLatticeElement (x.step a))).shiftByNegFirstMoment ∈ artinLSeries_12 h.toExt U.r' := by
    refine ⟨L2Filtration.valueEqZero_13 hm1 _, ⟨_, extInProof_6.natAbsInProof _⟩, ?_, labOfApply, hfarImpl, unfoldInProof_27 (hSigEqMulLeMulOfNonnegRight _ hind)⟩
    exact (L2Filtration.rBound_2 hm1 _).trans (hToExtEqBy.trans U.one_le)
  have hμ : (PairCondition.subInProof_54 (h.detEqFromCols p)).R U.s.mvPolynomialEqAeval (σ • (inlInProof_7 h.toExt).φ (L2Filtration.ofLatticeElement (x.step a))).shiftByNegFirstMoment ∈
      (PairCondition.subInProof_54 (h.detEqFromCols p)).relationGt (artinLSeries_12 h.toExt U.r') U.s.mvPolynomialEqAeval 2 :=
    Or.inl (Or.inr ⟨U.s.mvPolynomialEqAeval, Set.mem_singleton _, _, hA, rfl⟩)
  have key := U.intermediateFieldAlgebraicNumbers.subBound_2 _ hμ _ (U.mem i).1
  have houseCoeff : (PairCondition.subInProof_54 (h.detEqFromCols p)).R U.s.mvPolynomialEqAeval (σ • (inlInProof_7 h.toExt).φ (L2Filtration.ofLatticeElement (x.step a))).shiftByNegFirstMoment =
      (PairCondition.subInProof_54 (h.detEqFromCols p)).R U.s.mvPolynomialEqAeval (σ • (inlInProof_7 h.toExt).φ (L2Filtration.ofLatticeElement (x.step a))) :=
    unfoldPlaceEq_3 _ _
  rw [houseCoeff, e1] at key
  exact key

theorem valueEqZero_491 (U : IndepCondition h p ℓ A ρ o) (i : ι) : (U.hMap_8 i).1.firstMoment = 0 := by
  have hc : ((inlInProof_7 h.toExt).φ (U.hMap_8 i).1).firstMoment = 0 := (U.polynomialMvPolynomial_10.1 _ (U.mem i).1).1
  obtain ⟨g0Impl, hg0⟩ := (inlInProof_7 h.toExt).spec U.I₀
  rw [hg0 _ (U.overLine i).1, GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.subgroupEquivMatrixEq] at hc
  exact hc

end ArtinLSeries.PlaceApproximation.IsGaloisREqTheory
