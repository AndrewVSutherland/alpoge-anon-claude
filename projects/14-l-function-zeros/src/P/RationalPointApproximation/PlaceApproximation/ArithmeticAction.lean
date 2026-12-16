module

public import P.GaloisGaussianGeometry.GaloisExtensionGeometry.Length
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.SurjectiveEqIdeal
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

@[expose] public section

noncomputable section

namespace ArtinLSeries.PlaceApproximation

open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field ArtinLSeries.PlaceApproximation.ClosedImpl
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MvPolynomialSmallAevalIsLeftData

variable {h : SubmoduleMaskElimMaskData L} {p : valuationSubringInProof L} (s : MvPolynomialSmallAevalIsLeftData h p)

def detEqFromCols : PairCondition L (𝓞 L) h.W.M p.1.P p.1.isPrimeIffEval :=
  ((h.detEqFromCols p).isTranscendenceBasisInProof s.mvPolynomialEqAeval.pt.1 s.elimMemRange.2).comp (renameEqCoeff (denseInProof_6 h.toExt))
    (artinLSeries_27 (denseInProof_6 h.toExt))

def arithmeticActionImpl : s.detEqFromCols.T.Action (renamingGroup MixedAlphabetIndex) := appMem_2 s.elimMemRange.2 (h.aevalEqValuationSubring p) supIdentity s.aevalEqU

theorem actIdentity_2 (g : renamingGroup MixedAlphabetIndex) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) :
    s.arithmeticActionImpl.app g (s.detEqFromCols.grpOver S) = s.detEqFromCols.grpOver ((h.W.act.hom g).app κ S) := by
  have hΛ := s.elimMemRange.2
  have hcp : (renameEqCoeff (denseInProof_6 h.toExt)).app κ ((h.W.act.hom g).app κ S) =
      (h.W.act.hom (supIdentity g)).app κ ((renameEqCoeff (denseInProof_6 h.toExt)).app κ S) :=
    (appEqAct_2 h.W (denseInProof_6 h.toExt)).choose_spec.2.2 g S
  show (h.aevalEqValuationSubring p).app (supIdentity g) (subInProof_104 hΛ ((h.detEqFromCols p).grpOver ((renameEqCoeff (denseInProof_6 h.toExt)).app κ S))) =
    subInProof_104 hΛ ((h.detEqFromCols p).grpOver ((renameEqCoeff (denseInProof_6 h.toExt)).app κ ((h.W.act.hom g).app κ S)))
  rw [hcp, ← h.actIdentity_2 p (supIdentity g)]
  have hX : (h.detEqFromCols p).grpOver ((renameEqCoeff (denseInProof_6 h.toExt)).app κ S) ∈ (h.detEqFromCols p).T.C κ :=
    ((h.detEqFromCols p).hGrpOverIdentity _).1.1
  unfold subInProof_104
  rw [(h.aevalEqValuationSubring p).degreeOfLeN (supIdentity g) ((h.detEqFromCols p).T.L_le_C κ (subUnivIdentityMem hΛ κ)) ((h.detEqFromCols p).T.scale_mem_C _ _ hX),
    (h.aevalEqValuationSubring p).scale (supIdentity g) _ _ hX, appIdentity_55 hΛ (h.aevalEqValuationSubring p) (s.aevalEqU g) κ]

theorem appEqLogIdeal (g : renamingGroup MixedAlphabetIndex) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) :
    ∀ S ∈ s.detEqFromCols.T.C κ, s.arithmeticActionImpl.app g (s.detEqFromCols.optionEquivLeftEqAeval_3 t S) = s.detEqFromCols.optionEquivLeftEqAeval_3 t (s.arithmeticActionImpl.app g S) := by
  intro S hS
  exact h.appEqLogIdeal p (supIdentity g) t S hS

theorem subgroupEquivEqApp : ∃ (R : FiniteMassSubmoduleSystem.{0} (AlgebraicClosureZMod p.1.P)) (Z : DepSubalgebraEndDegreeDepData s.detEqFromCols p.1.ι R) (constantSizeCInProof : FiniteMassSubmoduleSystem.ClosedAppSubAppData (renamingGroup MixedAlphabetIndex) R),
    ∀ (g : renamingGroup MixedAlphabetIndex) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ),
      Z.red ((h.W.act.hom g).app κ S) = (constantSizeCInProof.hom g).app κ (Z.red S) := by
  haveI : p.1.isPrimeIffEval.IsMaximal := (ringHomKer_2 (p.1.P : ℕ) p.1.ι).1
  exact bNeMvPolynomial s.detEqFromCols p.1.ι rfl s.arithmeticActionImpl (⟨h.W.act, h.W.rank_act⟩ : FiniteMassSubmoduleSystem.ClosedAppSubAppData (renamingGroup MixedAlphabetIndex) h.W.M)
    s.actIdentity_2 s.appEqLogIdeal

def existsMvPolynomialAeval (y : h.W.M.F) : ℝ := (h.surjectiveIffValuation p).b ((inlInProof_7 h.toExt).φ y.shiftByNegFirstMoment) s.mvPolynomialEqAeval

namespace DenseUnivLinkTheory

theorem yIdentity_85 {y : h.W.M.F} (hy : y.firstMoment = 0) : y.shiftByNegFirstMoment = y := by
  unfold L2Filtration.shiftByNegFirstMoment
  rw [hy, neg_zero, L2Filtration.natAbsEqX]

theorem inlIdentity_121 (y : h.W.M.F) (c : ℝ) :
    (inlInProof_7 h.toExt).φ (y.shift c) = ((inlInProof_7 h.toExt).φ y).shift c :=
  L2Filtration.xEqY_3 dense_univ fun a _ => by
    simp only [inlInProof_7, coneInProof_23, FiniteMassSubmoduleSystem.coneEqApp, L2Filtration.natAbsEqStep]

theorem inlIdentity_120 (y : h.W.M.F) (n : (h.surjectiveIffValuation p).T.toLatticeSystem.X) :
    (h.surjectiveIffValuation p).b ((inlInProof_7 h.toExt).φ y.shiftByNegFirstMoment) n = (h.surjectiveIffValuation p).b ((inlInProof_7 h.toExt).φ y) n := by
  have e : y.shiftByNegFirstMoment = y.shift (-y.firstMoment) := rfl
  rw [e, inlIdentity_121]
  have := (h.surjectiveIffValuation p).natAbsEqMul 1 (-y.firstMoment) ((inlInProof_7 h.toExt).φ y) n
  simpa using this

theorem integralIdentityEqZero_7 {n : s.detEqFromCols.surjectiveIffValuation.T.toLatticeSystem.X} (hn : s.detEqFromCols.surjectiveIffValuation.integralIdentity n = 0) :
    (h.surjectiveIffValuation p).integralIdentity (algebraicIndependentEqZero s.elimMemRange.2 n) = 0 := by
  have hΛ : (h.detEqFromCols p).T.toLatticeSystem.logIndex s.mvPolynomialEqAeval.pt.1 = 0 := s.elimMemRange.1
  have e : ((h.detEqFromCols p).T.isTranscendenceBasisInProof s.mvPolynomialEqAeval.pt.1 s.elimMemRange.2).toLatticeSystem.logIndex n.pt.1 = 0 := hn
  rw [integralIdentityIdentity_12 s.elimMemRange.2 n.pt.2, hΛ] at e
  have ht : (algebraicIndependentEqZero s.elimMemRange.2 n).pt.1 = n.pt.1 := subtypeEqInProof s.elimMemRange.2 n
  show (h.detEqFromCols p).T.toLatticeSystem.logIndex (algebraicIndependentEqZero s.elimMemRange.2 n).pt.1 = 0
  calc (h.detEqFromCols p).T.toLatticeSystem.logIndex (algebraicIndependentEqZero s.elimMemRange.2 n).pt.1 = (h.detEqFromCols p).T.toLatticeSystem.logIndex n.pt.1 :=
        congrArg _ ht
    _ = 0 := by simpa using e

theorem inlIdentity_95 (y : h.W.M.F) {n : s.detEqFromCols.surjectiveIffValuation.T.toLatticeSystem.X} (hn : s.detEqFromCols.surjectiveIffValuation.integralIdentity n = 0) :
    s.detEqFromCols.surjectiveIffValuation.b y n = (h.surjectiveIffValuation p).b ((inlInProof_7 h.toExt).φ y) (algebraicIndependentEqZero s.elimMemRange.2 n) -
      (h.surjectiveIffValuation p).b ((inlInProof_7 h.toExt).φ y) s.mvPolynomialEqAeval := by
  have e1 := coneIdentity_54 ((h.detEqFromCols p).isTranscendenceBasisInProof s.mvPolynomialEqAeval.pt.1 s.elimMemRange.2) (renameEqCoeff (denseInProof_6 h.toExt))
    (artinLSeries_27 (denseInProof_6 h.toExt)) y n
  have e2 := subIdentity_89 s.elimMemRange.2 s.elimMemRange.1 ((inlInProof_7 h.toExt).φ y) (integralIdentityEqZero_7 s hn)
  have e3Impl : (algebraicIndependentEqZero s.elimMemRange.2).symm (algebraicIndependentEqZero s.elimMemRange.2 n) = n := (algebraicIndependentEqZero s.elimMemRange.2).symm_apply_apply n
  refine e1.trans (Eq.trans ?_ e2)
  exact congrArg (((h.detEqFromCols p).isTranscendenceBasisInProof s.mvPolynomialEqAeval.pt.1 s.elimMemRange.2).surjectiveIffValuation.b ((inlInProof_7 h.toExt).φ y)) e3Impl.symm

end DenseUnivLinkTheory

theorem aevalNeIdeal : ∀ x x' : PartitionPath MixedAlphabetIndex, x.IsFinitelySupportedFiltration → x'.IsFinitelySupportedFiltration → L2Filtration.IsOpposite (h.W.F x) (h.W.F x') →
    ∀ n : s.detEqFromCols.surjectiveIffValuation.T.toLatticeSystem.X, s.detEqFromCols.surjectiveIffValuation.integralIdentity n = 0 →
      s.detEqFromCols.surjectiveIffValuation.b (h.W.F x) n + s.detEqFromCols.surjectiveIffValuation.b (h.W.F x') n ≤ 0 := by
  intro x x' hx hx' ihInProof_2 n hn
  rw [DenseUnivLinkTheory.inlIdentity_95 s _ hn, DenseUnivLinkTheory.inlIdentity_95 s _ hn]
  have h1 := inlNonpos (h := h) (p := p) hx hx' ihInProof_2 _ (DenseUnivLinkTheory.integralIdentityEqZero_7 s hn)
  have h2 := s.inlNonneg hx hx' ihInProof_2
  linarith

theorem unfoldInlEq (g : renamingGroup MixedAlphabetIndex) (y : h.W.M.F) : s.existsMvPolynomialAeval (g • y) = s.existsMvPolynomialAeval y := by
  have e1 : (g • y).shiftByNegFirstMoment = g • y.shiftByNegFirstMoment := by
    rw [GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.arithmeticActionLeftMulMatrix]
    unfold L2Filtration.shiftByNegFirstMoment
    rw [h.W.natAbsIdentity_3, h.W.subgroupEquivMatrixEq]
  have e2 : (inlInProof_7 h.toExt).φ (g • y.shiftByNegFirstMoment) = supIdentity g • (inlInProof_7 h.toExt).φ y.shiftByNegFirstMoment :=
    coneEqSupIdentity _ g y.shiftByNegFirstMoment
  have hfix : (h.aevalEqValuationSubring p).shiftBoundSubtype (supIdentity g) s.mvPolynomialEqAeval = s.mvPolynomialEqAeval := L2Point.ext (Subtype.ext (s.aevalEqU g))
  have := SubmoduleMaskElimMaskData.sumCongrEq h p (supIdentity g) ((inlInProof_7 h.toExt).φ y.shiftByNegFirstMoment) s.mvPolynomialEqAeval
  rw [hfix] at this
  unfold existsMvPolynomialAeval
  rw [e1, e2, GaussianGeometry.arithmeticActionLeftMulMatrix]
  exact this

theorem distUnfold_2 (y y' : h.W.M.F) (hy : y.firstMoment = 0) (hy' : y'.firstMoment = 0) :
    |s.existsMvPolynomialAeval y - s.existsMvPolynomialAeval y'| ≤ dist y y' * s.lengthInProof := by
  unfold existsMvPolynomialAeval
  rw [DenseUnivLinkTheory.yIdentity_85 hy, DenseUnivLinkTheory.yIdentity_85 hy']
  set a := (inlInProof_7 h.toExt).φ y
  set a' := (inlInProof_7 h.toExt).φ y'
  have hl := ((h.surjectiveIffValuation p).integralIdentityIdentity a a').2.2.2.2 s.mvPolynomialEqAeval L2Point.o s.elimMemRange.1 (h.surjectiveIffValuation p).integralIdentityEqZero
  simp only [GeometryPlace.valueEqZero_16, sub_zero] at hl
  have hiso : dist a a' = dist y y' := by
    show dist (coneInProof_23 _ y) (coneInProof_23 _ y') = dist y y'
    exact (FiniteMassSubmoduleSystem.isometryCone _ (fun A => artinLSeries_27 (denseInProof_6 h.toExt) Unit A)).dist_eq y y'
  have hc : dist a.shiftByNegFirstMoment a'.shiftByNegFirstMoment ≤ dist y y' := by
    have e := L2Filtration.distIdentity_12 (h.surjectiveIffValuation p).totalRank_eq_one a a'
    rw [hiso] at e
    nlinarith [dist_nonneg (x := a.shiftByNegFirstMoment) (y := a'.shiftByNegFirstMoment), dist_nonneg (x := y) (y := y'),
      sq_nonneg (a.firstMoment - a'.firstMoment)]
  have hd : dist s.mvPolynomialEqAeval L2Point.o ≤ s.lengthInProof := s.distLeAdd_17
  calc _ ≤ dist a.shiftByNegFirstMoment a'.shiftByNegFirstMoment * dist s.mvPolynomialEqAeval L2Point.o := hl
    _ ≤ dist y y' * s.lengthInProof :=
      mul_le_mul hc hd dist_nonneg dist_nonneg

theorem valueNeZero_57 : s.existsMvPolynomialAeval 0 = 0 := by
  have e : (inlInProof_7 h.toExt).φ (0 : h.W.M.F) = 0 :=
    FiniteMassSubmoduleSystem.coneEqZero _ (fun A => artinLSeries_27 (denseInProof_6 h.toExt) Unit A)
  have h0 : (h.surjectiveIffValuation p).b ((inlInProof_7 h.toExt).φ 0) s.mvPolynomialEqAeval = 0 := by
    rw [e]
    exact valueEqZero_221 s.elimMemRange.1
  exact (DenseUnivLinkTheory.inlIdentity_120 (p := p) 0 s.mvPolynomialEqAeval).trans h0

theorem placeCondition_4 (y : h.W.M.F) (hy : y.firstMoment = 0) : -(radius (polynomialIff y) * s.lengthInProof) ≤ s.existsMvPolynomialAeval y := by
  unfold existsMvPolynomialAeval
  rw [DenseUnivLinkTheory.yIdentity_85 hy]
  exact s.polynomialIffLeInl hy

theorem unfoldMatrixIdentityEq (y : h.W.M.F) : s.existsMvPolynomialAeval y = s.existsMvPolynomialAeval y.shiftByNegFirstMoment := by
  unfold existsMvPolynomialAeval
  rw [L2Filtration.midEq (h.surjectiveIffValuation p).totalRank_eq_one]

theorem integralIdentityIdentity_2 : ∀ n' : s.detEqFromCols.surjectiveIffValuation.T.toLatticeSystem.X, s.detEqFromCols.surjectiveIffValuation.integralIdentity n' = 0 →
    ∃ n : (h.surjectiveIffValuation p).T.toLatticeSystem.X, (h.surjectiveIffValuation p).integralIdentity n = 0 ∧
      ∀ y : h.W.M.F, (h.surjectiveIffValuation p).b ((inlInProof_7 h.toExt).φ y) n = s.existsMvPolynomialAeval y + s.detEqFromCols.surjectiveIffValuation.b y n' := by
  intro n' hn'
  refine ⟨algebraicIndependentEqZero s.elimMemRange.2 n', DenseUnivLinkTheory.integralIdentityEqZero_7 s hn', fun y => ?_⟩
  have ho : s.existsMvPolynomialAeval y = (h.surjectiveIffValuation p).b ((inlInProof_7 h.toExt).φ y) s.mvPolynomialEqAeval := DenseUnivLinkTheory.inlIdentity_120 (p := p) y s.mvPolynomialEqAeval
  rw [DenseUnivLinkTheory.inlIdentity_95 s y hn', ho]
  ring

def toExtInProof_2 : LamDenseIsDenseLamData h (inlInProof_7 h.toExt) p where
  detEqFromCols := s.detEqFromCols
  R := s.subgroupEquivEqApp.choose
  res := s.subgroupEquivEqApp.choose_spec.choose
  aevalEqValuationSubring := s.arithmeticActionImpl
  actIdentity_2 := s.actIdentity_2
  appEqLogIdeal := s.appEqLogIdeal
  elimPos_3 := s.subgroupEquivEqApp.choose_spec.choose_spec.choose
  polynomialIdentityEqFinrankBound := s.subgroupEquivEqApp.choose_spec.choose_spec.choose_spec
  line := s.aevalNeIdeal
  len := s.lengthInProof
  expNonneg := s.expNonneg
  off := s.existsMvPolynomialAeval
  unfoldInlEq := s.unfoldInlEq
  distUnfold_2 := s.distUnfold_2
  valueNeZero_57 := s.valueNeZero_57
  placeCondition_4 := s.placeCondition_4
  unfoldMatrixIdentityEq := s.unfoldMatrixIdentityEq
  link := s.integralIdentityIdentity_2

theorem toExtIdentity_2 : s.toExtInProof_2.len = s.lengthInProof := rfl

theorem toExtIdentity_4 : s.toExtInProof_2.detEqFromCols = s.detEqFromCols := rfl

theorem toExtEqInl (z : h.W.M.F) :
    algebraicIndependentEqZero s.elimMemRange.2 (s.toExtInProof_2.isUnitIffEval z) = mvPolynomialEqLam (h.detEqFromCols p) s.mvPolynomialEqAeval ((inlInProof_7 h.toExt).φ z) := by
  rw [unfoldDifPosEq s.elimMemRange.2]
  exact congrArg (algebraicIndependentEqZero s.elimMemRange.2) (coneIdentity_35 ((h.detEqFromCols p).isTranscendenceBasisInProof s.mvPolynomialEqAeval.pt.1 s.elimMemRange.2)
    (renameEqCoeff (denseInProof_6 h.toExt)) (artinLSeries_27 (denseInProof_6 h.toExt)) z)

theorem toExtEqPairCondition (y : h.W.M.F) {m : s.toExtInProof_2.X} (hm : s.toExtInProof_2.integralIdentity m = 0) :
    s.toExtInProof_2.b y m = (PairCondition.subInProof_54 (h.detEqFromCols p)).mvPolynomialInProof_4 s.mvPolynomialEqAeval ((inlInProof_7 h.toExt).φ y) (algebraicIndependentEqZero s.elimMemRange.2 m) := by
  exact DenseUnivLinkTheory.inlIdentity_95 s y hm

end MvPolynomialSmallAevalIsLeftData

end ArtinLSeries.PlaceApproximation
