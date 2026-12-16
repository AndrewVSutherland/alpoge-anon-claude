module

public import P.RationalPointApproximation.PlaceApproximation.IndepCondition
public import P.RationalPointApproximation.PlaceApproximation.IntermediateFieldGt
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.AppStep
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.ExactModel
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Action
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

@[expose] public section

noncomputable section

namespace ArtinLSeries.PlaceApproximation

open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field ArtinLSeries.PlaceApproximation.ClosedImpl
open scoped NNReal NumberField

namespace BlockNormLeTheory

section Cone

variable {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X]

theorem distIdentity_141 (x : X) : radius x = dist 0 x := by
  have e := distIdentity_4 (0 : X) x
  rw [xIdentity] at e
  exact e.symm

theorem distBound_15 (x y : X) : radius x ≤ radius y + dist x y := by
  rw [distIdentity_141, distIdentity_141]
  linarith [dist_triangle (0 : X) y x, dist_comm x y]

theorem spanLeCard (x y : X) : radius (x ⊞₂ y) ≤ radius x + radius y := by
  have e := distBound x y 0 0
  rw [xIdentity, dist_comm (x ⊞₂ y), ← distIdentity_141, dist_comm x, dist_comm y, ← distIdentity_141,
    ← distIdentity_141] at e
  exact e

end Cone

section padicAlgCl_25

variable {𝔏 : Type*} [CompleteRankLattice 𝔏] {X : Type*} [MetricSpace X] (S : MetricSpaceStepConditionConcaveOn 𝔏 X)

theorem mvPolynomialLeDist {n m : X} (hn : n ∈ S.Z) (hm : m ∈ S.Z) {y y' : L2Filtration 𝔏} (hy : CardFilterCondition y)
    (hy' : CardFilterCondition y') : |S.mvPolynomialInProof_4 n y m - S.mvPolynomialInProof_4 n y' m| ≤ dist y y' * dist m n := by
  have e := S.subLeDist_3 m hm n hn y y' hy hy'
  have h1 : S.mvPolynomialInProof_4 n y m - S.mvPolynomialInProof_4 n y' m = (S.b y m - S.b y' m) - (S.b y n - S.b y' n) := by
    unfold MetricSpaceStepConditionConcaveOn.mvPolynomialInProof_4; ring
  rw [h1]
  exact e

theorem mvPolynomialDist {n m m' : X} (hm : m ∈ S.Z) (hm' : m' ∈ S.Z) {y : L2Filtration 𝔏} (hy : CardFilterCondition y) :
    |S.mvPolynomialInProof_4 n y m - S.mvPolynomialInProof_4 n y m'| ≤ radius y * dist m m' := by
  have e := S.subLeDist_3 m hm m' hm' y 0 hy L2Filtration.valueEqZero_6
  rw [S.boundedDegreeMvPolynomial_7 m hm, S.boundedDegreeMvPolynomial_7 m' hm'] at e
  have h1 : S.mvPolynomialInProof_4 n y m - S.mvPolynomialInProof_4 n y m' = (S.b y m - 0) - (S.b y m' - 0) := by
    unfold MetricSpaceStepConditionConcaveOn.mvPolynomialInProof_4; ring
  rw [h1, distIdentity_141, dist_comm 0 y]
  exact e

end padicAlgCl_25

section Ext

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : Ext L}

theorem indepConditionEq (g : renamingGroup MixedAlphabetIndex) (x y : h.W.M.F) : g • (x ⊞₂ y) = g • x ⊞₂ g • y := by
  simp only [GaussianGeometry.arithmeticActionLeftMulMatrix]
  exact h.W.subgroupEquivNatAbsEq_2 g x y

theorem indepConditionEq_2 (g : renamingGroup MixedAlphabetIndex) (x : h.W.M.F) : (g • x).firstMoment = x.firstMoment := by
  simp only [GaussianGeometry.arithmeticActionLeftMulMatrix]
  exact h.W.subgroupEquivMatrixEq g x

theorem distIdentity_99 (g : renamingGroup MixedAlphabetIndex) (x y : h.W.M.F) : dist (g • x) (g • y) = dist x y :=
  (h.W.isometryInProof_2 g).dist_eq x y

theorem valueEqZero_778 (g : renamingGroup MixedAlphabetIndex) : g • (0 : h.W.M.F) = 0 := by
  rw [GaussianGeometry.arithmeticActionLeftMulMatrix]
  exact h.W.existsFilter g

theorem distSmulHgEq (g : renamingGroup MixedAlphabetIndex) (x : h.W.M.F) : radius (g • x) = radius x := by
  rw [distIdentity_141, distIdentity_141]
  conv_lhs => rw [← valueEqZero_778 g]
  exact distIdentity_99 g 0 x

theorem stepCondition_22 (g : renamingGroup MixedAlphabetIndex) {y : h.W.M.F} {R : ℝ} (hy : StepCondition y R) : StepCondition (g • y) R :=
  ⟨by rw [GaussianGeometry.arithmeticActionLeftMulMatrix, h.W.stepEqAct, hy.1]; simp,
    fun a ha => by rw [GaussianGeometry.arithmeticActionLeftMulMatrix, h.W.stepEqAct, hy.2 a ha]; simp⟩

theorem indepCondition_8 {K : Finset MixedAlphabetIndex} {x : h.W.M.F} (hx : RenamingDisjointCondition K x) (c : ℝ≥0) :
    RenamingDisjointCondition K (c • x) := by
  intro g I' hg hd
  have e := hx g I' hg hd
  rw [GaussianGeometry.arithmeticActionLeftMulMatrix] at e ⊢
  rw [GaussianGeometry.subgroupEquivNatAbsEq, e]

theorem unfoldEqInProof_48 (g : renamingGroup MixedAlphabetIndex) (x : h.W.M.F) : g • x.shiftByNegFirstMoment = (g • x).shiftByNegFirstMoment := by
  simp only [GaussianGeometry.arithmeticActionLeftMulMatrix]
  unfold L2Filtration.shiftByNegFirstMoment
  rw [h.W.natAbsIdentity_3, h.W.subgroupEquivMatrixEq]

theorem actIdentity_17 (g : renamingGroup MixedAlphabetIndex) (S : h.W.M.Sub Unit) :
    g • L2Filtration.ofLatticeElement S = L2Filtration.ofLatticeElement ((h.W.act.hom g).app Unit S) := by
  rw [GaussianGeometry.arithmeticActionLeftMulMatrix]
  exact coneEqApp_2 (h.W.act.hom g) (h.W.rank_act g Unit) S

theorem stepIdentity_100 (g : renamingGroup MixedAlphabetIndex) (x : h.W.M.F) (a : ℝ) :
    g • (L2Filtration.ofLatticeElement (x.step a)).shiftByNegFirstMoment = (L2Filtration.ofLatticeElement ((g • x).step a)).shiftByNegFirstMoment := by
  rw [unfoldEqInProof_48, actIdentity_17, GaussianGeometry.arithmeticActionLeftMulMatrix _ g x, h.W.stepEqAct]

theorem stepInProof_17 {J : Finset MixedAlphabetIndex} {x : h.W.M.F} (hx : RenamingDisjointCondition J x) (a : ℝ) :
    RenamingDisjointCondition J (L2Filtration.ofLatticeElement (x.step a)).shiftByNegFirstMoment := by
  intro g I' hg hd
  rw [stepIdentity_100, hx g I' hg hd]

theorem subMassLe (S : h.W.M.Sub Unit) : radius (L2Filtration.ofLatticeElement S).shiftByNegFirstMoment ≤ 1 / 2 := by
  have hm : totalRank (h.W.M.Sub Unit) = 1 := h.W.mass
  have e1 := L2Filtration.powIdentity_3 hm (L2Filtration.ofLatticeElement S)
  have e2 : radius (L2Filtration.ofLatticeElement S) ^ 2 = (L2Filtration.ofLatticeElement S).firstMoment := by rw [L2Filtration.powIdentity_5, L2Filtration.matrixIdentityEq]
  have h0 := valueNonneg (L2Filtration.ofLatticeElement S).shiftByNegFirstMoment
  nlinarith [sq_nonneg ((L2Filtration.ofLatticeElement S).firstMoment - 1 / 2)]

theorem spaceNeZero : ∀ l : List h.W.M.F, (∀ z ∈ l, ∃ I : Finset MixedAlphabetIndex, RenamingDisjointCondition I z) →
    ∃ J : Finset MixedAlphabetIndex, ∀ z ∈ l, RenamingDisjointCondition J z
  | [], _ => ⟨∅, by simp⟩
  | a :: l, hl => by
    obtain ⟨I, hI⟩ := hl a (by simp)
    obtain ⟨J, hJImpl⟩ := spaceNeZero l (fun z hz => hl z (by simp [hz]))
    refine ⟨I ∪ J, fun z hz => ?_⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hI.mono Finset.subset_union_left
    · exact (hJImpl z hz).mono Finset.subset_union_right

theorem inlIdentity_37 (x y : h.W.M.F) : (inlInProof_7 h).φ (x ⊞₂ y) = (inlInProof_7 h).φ x ⊞₂ (inlInProof_7 h).φ y :=
  FiniteMassSubmoduleSystem.coneIdentity (renameEqCoeff (denseInProof_6 h)) (fun A => artinLSeries_27 (denseInProof_6 h) Unit A) x y

theorem distIdentity_88 (x y : h.W.M.F) : dist ((inlInProof_7 h).φ x) ((inlInProof_7 h).φ y) = dist x y :=
  (FiniteMassSubmoduleSystem.isometryCone (renameEqCoeff (denseInProof_6 h)) (fun A => artinLSeries_27 (denseInProof_6 h) Unit A)).dist_eq x y

theorem aevalIffIdentity_8 : (inlInProof_7 h).φ 0 = 0 :=
  FiniteMassSubmoduleSystem.coneEqZero (renameEqCoeff (denseInProof_6 h)) (fun A => artinLSeries_27 (denseInProof_6 h) Unit A)

theorem inlIdentity_48 (x : h.W.M.F) : ((inlInProof_7 h).φ x).firstMoment = x.firstMoment := by
  have e := FiniteMassSubmoduleSystem.coneIdentity_3 (renameEqCoeff (denseInProof_6 h)) (fun A => artinLSeries_27 (denseInProof_6 h) Unit A) x
  unfold L2Filtration.firstMoment
  exact congrArg (fun μ => ∫ a, a ∂μ) e

theorem inlIdentity_42 (x : h.W.M.F) : radius ((inlInProof_7 h).φ x) = radius x := by
  rw [distIdentity_141, distIdentity_141]
  conv_lhs => rw [← aevalIffIdentity_8 (h := h)]
  exact distIdentity_88 0 x

end Ext

section Block

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : SubmoduleMaskElimMaskData L} {p : valuationSubringInProof L}

def inrIdentity (h : SubmoduleMaskElimMaskData L) : FiniteMassSubmoduleSystem.ClosedAppSubAppData (renamingGroup MixedAlphabetIndex) h.W.M := ⟨h.W.act, h.W.rank_act⟩

theorem pairConditionIdentity {Λ : (h.detEqFromCols p).T.toLatticeSystem.X} (σ : renamingGroup MixedAlphabetIndex) (hσ : (h.aevalEqValuationSubring p).shiftBoundSubtype σ Λ = Λ)
    (Y X : h.W.M.F) :
    (PairCondition.subInProof_54 (h.detEqFromCols p)).mvPolynomialInProof_4 Λ (σ • Y) ((PairCondition.subInProof_54 (h.detEqFromCols p)).R Λ (σ • X)) =
      (PairCondition.subInProof_54 (h.detEqFromCols p)).mvPolynomialInProof_4 Λ Y ((PairCondition.subInProof_54 (h.detEqFromCols p)).R Λ X) := by
  have hR : (PairCondition.subInProof_54 (h.detEqFromCols p)).R Λ (σ • X) =
      (h.aevalEqValuationSubring p).shiftBoundSubtype σ ((PairCondition.subInProof_54 (h.detEqFromCols p)).R Λ X) := by
    show mvPolynomialEqLam (h.detEqFromCols p) Λ (σ • X) = (h.aevalEqValuationSubring p).shiftBoundSubtype σ (mvPolynomialEqLam (h.detEqFromCols p) Λ X)
    rw [hnAppEq (h.detEqFromCols p) (h.aevalEqValuationSubring p) (inrIdentity h) (h.actIdentity_2 p) σ Λ X, hσ]
    rfl
  have hb : ∀ n, (PairCondition.subInProof_54 (h.detEqFromCols p)).b (σ • Y) ((h.aevalEqValuationSubring p).shiftBoundSubtype σ n) =
      (PairCondition.subInProof_54 (h.detEqFromCols p)).b Y n := fun n => SubmoduleMaskElimMaskData.sumCongrEq h p σ Y n
  have hPairConditionIdentity : (PairCondition.subInProof_54 (h.detEqFromCols p)).b (σ • Y) Λ = (PairCondition.subInProof_54 (h.detEqFromCols p)).b Y Λ := by
    have e := hb Λ
    rwa [hσ] at e
  unfold MetricSpaceStepConditionConcaveOn.mvPolynomialInProof_4
  rw [hR, hb, hPairConditionIdentity]

theorem toExtEqPairCondition_2 (s : MvPolynomialSmallAevalIsLeftData h p) (Y X : h.W.M.F) :
    s.toExtInProof_2.b Y (s.toExtInProof_2.isUnitIffEval X) = (PairCondition.subInProof_54 (h.detEqFromCols p)).mvPolynomialInProof_4 s.mvPolynomialEqAeval ((inlInProof_7 h.toExt).φ Y)
      ((PairCondition.subInProof_54 (h.detEqFromCols p)).R s.mvPolynomialEqAeval ((inlInProof_7 h.toExt).φ X)) := by
  have hvImpl : s.toExtInProof_2.integralIdentity (s.toExtInProof_2.isUnitIffEval X) = 0 := by
    show s.toExtInProof_2.surjectiveIffValuation.integralIdentity (s.toExtInProof_2.surjectiveIffValuation.realizeFiltration X.shiftByNegFirstMoment) = 0
    have hm : totalRank (h.W.M.Sub Unit) = 1 := h.W.mass
    rw [GeometryPlace.integralIdentityIdentity_8, L2Filtration.valueEqZero_13 hm]
  rw [s.toExtEqPairCondition Y hvImpl, s.toExtEqInl X]
  rfl

theorem toExtIdentity_5 (s : MvPolynomialSmallAevalIsLeftData h p) (X : h.W.M.F) : s.toExtInProof_2.isUnitIffEval X = s.toExtInProof_2.isUnitIffEval X.shiftByNegFirstMoment := by
  have hm : totalRank (h.W.M.Sub Unit) = 1 := h.W.mass
  show s.toExtInProof_2.surjectiveIffValuation.realizeFiltration X.shiftByNegFirstMoment = s.toExtInProof_2.surjectiveIffValuation.realizeFiltration X.shiftByNegFirstMoment.shiftByNegFirstMoment
  rw [L2Filtration.midEq hm]

end Block

end BlockNormLeTheory

namespace ToExtBlockTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : SubmoduleMaskElimMaskData L} {p : valuationSubringInProof L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

theorem polynomialIdentity_2 (U : IndepCondition h p ℓ A ρ o) (hρ : 1 ≤ ρ) {c : ℝ}
    (hc : (ρ + U.θ + U.r) ^ 2 / (2 * U.t) + 4 * U.ε +
      5 * U.r * √(U.r' + 1) * (U.e + 2 * U.κ) ^ (1 / 4 : ℝ) + U.κ +
      (U.r + 2 * (ρ + U.θ)) * √(2 * (U.e + U.κ)) + 9 * U.θ * (ρ + U.θ + 1) ≤ c) :
    ∀ y u : h.W.M.F, (y, u) ∈ SingleLieSubalgebraCases h.toExt ℓ o → ∀ z v : h.W.M.F, MatrixDerivationCondition h.toExt ρ z →
      OrderDualCondition h.toExt {y} {z, v} → ∀ a : ℝ,
        U.s.toExtInProof_2.b (y ⊞₂ z) (U.s.toExtInProof_2.isUnitIffEval (L2Filtration.ofLatticeElement (v.step a))) ≤
          U.s.toExtInProof_2.b z (U.s.toExtInProof_2.isUnitIffEval (L2Filtration.ofLatticeElement (v.step a))) + c := by
  intro y u hyuImpl z v hz hap a
  obtain ⟨hy0, -, i, g, hyg, -⟩ := hyuImpl
  obtain ⟨k, I, J, hJImpl, -, hA, hB⟩ := finsuppIdentity h.toExt hap g⁻¹ U.I₀
  obtain ⟨uInProof_2, -⟩ := hA y (by simp)
  have hLogLeZ_2 : RenamingDisjointCondition J (k • z) := hB z (by simp)
  have hkv : RenamingDisjointCondition J (k • v) := hB v (by simp)
  have hm : totalRank (h.W.M.Sub Unit) = 1 := h.W.mass
  have kInProof : 0 ≤ ρ := by linarith
  have hValuePos_26 : 0 ≤ U.θ := U.hValuePos_15.le
  have hAevalIdentity_4 : ∀ Y X : h.W.M.F,
      U.s.toExtInProof_2.b (k • Y) (U.s.toExtInProof_2.isUnitIffEval (k • X)) = U.s.toExtInProof_2.b Y (U.s.toExtInProof_2.isUnitIffEval X) := fun Y X => by
    rw [ArtinLSeries.LamDenseIsDenseLamData.artinLSeriesEq, ArtinLSeries.LamDenseIsDenseLamData.sumCongrEq]
  rw [BlockNormLeTheory.toExtIdentity_5 U.s (L2Filtration.ofLatticeElement (v.step a)), ← hAevalIdentity_4 (y ⊞₂ z), ← hAevalIdentity_4 z,
    BlockNormLeTheory.indepConditionEq, BlockNormLeTheory.stepIdentity_100, BlockNormLeTheory.toExtEqPairCondition_2,
    BlockNormLeTheory.toExtEqPairCondition_2, BlockNormLeTheory.inlIdentity_37]
  have hz1Impl : (k • z).firstMoment = 0 := by rw [BlockNormLeTheory.indepConditionEq_2]; exact hz.1
  have liftInProof : RenamingDisjointCondition J (L2Filtration.ofLatticeElement ((k • v).step a)).shiftByNegFirstMoment := BlockNormLeTheory.stepInProof_17 hkv a
  have cW : (L2Filtration.ofLatticeElement ((k • v).step a)).shiftByNegFirstMoment.firstMoment = 0 := L2Filtration.valueEqZero_13 hm _
  have nW : radius (L2Filtration.ofLatticeElement ((k • v).step a)).shiftByNegFirstMoment ≤ 1 / 2 := BlockNormLeTheory.subMassLe _
  obtain ⟨z₂, hDistBoundToExt_7, hDistBoundToExt_8, hDistBoundToExt_2, hDistBoundToExt_6⟩ := distBound_29 h.toExt hz1Impl hLogLeZ_2 U.hValuePos_15
  obtain ⟨w₂, hDistBoundToExt_4, hDistBoundToExt_3, hDistBoundToExt_5, hDistBoundToExt⟩ := distBound_29 h.toExt cW liftInProof U.hValuePos_15
  obtain ⟨J₀, hJ₀⟩ := BlockNormLeTheory.spaceNeZero U.s.logDetEqMax
    (fun z hz => (U.s.signIdentity z hz).imp fun _ hI => hI.2)
  obtain ⟨σ, hToExt_14, hToExt_15, labOfApply, hfarImpl, -, hSigEqMulLeMulOfNonnegRight⟩ := existsSubgroupEquivInl U.s J₀ hJ₀ hJImpl.symm
  obtain ⟨minSqrt, hgJ⟩ := (inlInProof_7 h.toExt).spec J
  have signIdentity : ∀ x : h.W.M.F, RenamingDisjointCondition J x → CardFilterCondition x → StepConditionCondition x → radius x ≤ ρ + U.θ →
      CardFilterCondition (σ • (inlInProof_7 h.toExt).φ x) ∧ StepConditionCondition (σ • (inlInProof_7 h.toExt).φ x) ∧
        radius (σ • (inlInProof_7 h.toExt).φ x) ≤ ρ + U.θ ∧
        ∀ c : ℝ≥0, c * (ρ + U.θ) ≤ U.r' → c • (σ • (inlInProof_7 h.toExt).φ x) ∈ artinLSeries_12 h.toExt U.r' := by
    intro x hxJ hxc hxb hxn
    obtain ⟨a, ha⟩ := hxb
    have ofRealIdentity : CardFilterCondition (σ • (inlInProof_7 h.toExt).φ x) := by
      show (σ • (inlInProof_7 h.toExt).φ x).firstMoment = 0
      rw [BlockNormLeTheory.indepConditionEq_2, BlockNormLeTheory.inlIdentity_48]
      exact hxc
    have powBoundCastInjective : StepCondition (σ • (inlInProof_7 h.toExt).φ x) a := by
      refine BlockNormLeTheory.stepCondition_22 σ ?_
      rw [hgJ x hxJ]
      exact BlockNormLeTheory.stepCondition_22 minSqrt ha
    have casesZero : radius (σ • (inlInProof_7 h.toExt).φ x) ≤ ρ + U.θ := by
      rw [BlockNormLeTheory.distSmulHgEq, BlockNormLeTheory.inlIdentity_42]
      exact hxn
    refine ⟨ofRealIdentity, ⟨a, powBoundCastInjective⟩, casesZero, fun c hc => ⟨MetricSpaceStepConditionConcaveOn.unfoldMulIdentity ofRealIdentity c, ⟨c * a, powBoundCastInjective.smul c⟩, ?_, labOfApply,
      hfarImpl, BlockNormLeTheory.indepCondition_8 (hSigEqMulLeMulOfNonnegRight x hxJ) c⟩⟩
    rw [RadialMetricAction.valuationIdentity_3]
    exact (mul_le_mul_of_nonneg_left casesZero c.2).trans hc
  have hAddEqBy_51 : radius z₂ ≤ ρ + U.θ := by
    linarith [BlockNormLeTheory.distBound_15 z₂ (k • z), BlockNormLeTheory.distSmulHgEq k z, hz.2,
      dist_comm z₂ (k • z)]
  have hAddEqBy_55 : radius w₂ ≤ ρ + U.θ := by
    linarith [BlockNormLeTheory.distBound_15 w₂ (L2Filtration.ofLatticeElement ((k • v).step a)).shiftByNegFirstMoment,
      dist_comm w₂ (L2Filtration.ofLatticeElement ((k • v).step a)).shiftByNegFirstMoment]
  obtain ⟨hSignIdentity_4, hSignIdentity_6, hSignIdentity_3, hSignIdentity⟩ := signIdentity z₂ hDistBoundToExt_2 hDistBoundToExt_7 hDistBoundToExt_8 hAddEqBy_51
  obtain ⟨hSignIdentity_5, -, hSignIdentity_7, hSignIdentity_2⟩ := signIdentity w₂ hDistBoundToExt_5 hDistBoundToExt_4 hDistBoundToExt_3 hAddEqBy_55
  have honeImpl : ((1 : ℝ≥0) : ℝ) * (ρ + U.θ) ≤ U.r' := by
    have h1 : (1 : ℝ) ≤ A := by exact_mod_cast U.rBound_4
    rw [NNReal.coe_one, one_mul]
    nlinarith [U.powBoundInProof_5]
  have hp : ((inlInProof_7 h.toExt).φ (U.hMap_8 i).1, (1 : ℝ≥0) • (0 : h.W.M.F)) ∈ U.PrImpl := by
    rw [one_smul]; exact (U.mem i).2.2.2
  have hst := MetricSpaceStepConditionConcaveOn.DerivationIntermediateFieldCondition.intermediateFieldGt (PairCondition.subInProof_54 (h.detEqFromCols p)) U.s.elimMemRange U.intermediateFieldAlgebraicNumbers U.polynomialMvPolynomial_10 U.adm
    (ρ := ρ + U.θ) hp L2Filtration.valueEqZero_6 hSignIdentity_4 hSignIdentity_6 hSignIdentity_3 hSignIdentity_5 hSignIdentity_7 (hSignIdentity_2 1 honeImpl) U.valuePos_5
    (hSignIdentity U.t U.wLeV) U.addLeLog U.hValueNonneg_3
  have hR0Impl : (PairCondition.subInProof_54 (h.detEqFromCols p)).R U.s.mvPolynomialEqAeval ((1 : ℝ≥0) • (0 : h.W.M.F)) = U.s.mvPolynomialEqAeval := by
    rw [one_smul]; exact (PairCondition.subInProof_54 (h.detEqFromCols p)).matrixEqZero_22 _ U.s.elimMemRange
  have hg0 : (PairCondition.subInProof_54 (h.detEqFromCols p)).mvPolynomialInProof_4 U.s.mvPolynomialEqAeval ((inlInProof_7 h.toExt).φ (U.hMap_8 i).1) U.s.mvPolynomialEqAeval = 0 := by
    unfold MetricSpaceStepConditionConcaveOn.mvPolynomialInProof_4; ring
  rw [hR0Impl, hg0, one_smul, xIdentity, NNReal.coe_one, one_mul] at hst
  have hInlIdentity_34 : σ • (inlInProof_7 h.toExt).φ (U.hMap_8 i).1 = (inlInProof_7 h.toExt).φ (U.hMap_8 i).1 :=
    hToExt_15 _ (U.overLine i).1
  have e1 : (inlInProof_7 h.toExt).φ (U.hMap_8 i).1 ⊞₂ σ • (inlInProof_7 h.toExt).φ z₂ =
      σ • ((inlInProof_7 h.toExt).φ (U.hMap_8 i).1 ⊞₂ (inlInProof_7 h.toExt).φ z₂) := by
    rw [BlockNormLeTheory.indepConditionEq, hInlIdentity_34]
  rw [e1, BlockNormLeTheory.pairConditionIdentity σ hToExt_14, BlockNormLeTheory.pairConditionIdentity σ hToExt_14] at hst

  have hHZInclusionIdentity : U.s.mvPolynomialEqAeval ∈ (PairCondition.subInProof_54 (h.detEqFromCols p)).Z := (PairCondition.subInProof_54 (h.detEqFromCols p)).hZInclusion U.s.elimMemRange
  have hHxIdentity_4 : ∀ {x x' : h.W.M.F}, CardFilterCondition x → CardFilterCondition x' → CardFilterCondition (x ⊞₂ x') := fun hx hx' => by
    unfold CardFilterCondition at *
    rw [L2Filtration.addIdentity, hx, hx', add_zero]
  have twoInProof_2 : ∀ {x : h.W.M.F}, x.firstMoment = 0 → CardFilterCondition ((inlInProof_7 h.toExt).φ x) := fun hx => by
    show ((inlInProof_7 h.toExt).φ _).firstMoment = 0
    rw [BlockNormLeTheory.inlIdentity_48]; exact hx
  have hInlEqMem_2 : CardFilterCondition ((inlInProof_7 h.toExt).φ (U.hMap_8 i).1) := (U.polynomialMvPolynomial_10.1 _ (U.mem i).1).1
  have hInlIdentity_72 : CardFilterCondition ((inlInProof_7 h.toExt).φ (k • y)) := twoInProof_2 (by rw [BlockNormLeTheory.indepConditionEq_2]; exact hy0)
  have hInlIdentity_58 : CardFilterCondition ((inlInProof_7 h.toExt).φ (k • z)) := twoInProof_2 hz1Impl
  have hInlIdentity_73 : CardFilterCondition ((inlInProof_7 h.toExt).φ z₂) := twoInProof_2 hDistBoundToExt_7
  have hInlIdentity_75 : CardFilterCondition ((inlInProof_7 h.toExt).φ (L2Filtration.ofLatticeElement ((k • v).step a)).shiftByNegFirstMoment) := twoInProof_2 cW
  have hInlIdentity_63 : CardFilterCondition ((inlInProof_7 h.toExt).φ w₂) := twoInProof_2 hDistBoundToExt_4
  have hM := (PairCondition.subInProof_54 (h.detEqFromCols p)).hZMembership _ U.s.elimMemRange _ hInlIdentity_75
  have hM₂ := (PairCondition.subInProof_54 (h.detEqFromCols p)).hZMembership _ U.s.elimMemRange _ hInlIdentity_63
  have matrixInProof_35 : dist ((PairCondition.subInProof_54 (h.detEqFromCols p)).R U.s.mvPolynomialEqAeval
      ((inlInProof_7 h.toExt).φ (L2Filtration.ofLatticeElement ((k • v).step a)).shiftByNegFirstMoment)) U.s.mvPolynomialEqAeval ≤ 1 / 2 := by
    rw [(PairCondition.subInProof_54 (h.detEqFromCols p)).hDistIdentity_4 _ U.s.elimMemRange _ hInlIdentity_75, BlockNormLeTheory.inlIdentity_42]
    exact nW
  have hDistBound_22 : dist ((PairCondition.subInProof_54 (h.detEqFromCols p)).R U.s.mvPolynomialEqAeval ((inlInProof_7 h.toExt).φ w₂)) U.s.mvPolynomialEqAeval ≤
      1 / 2 + U.θ := by
    rw [(PairCondition.subInProof_54 (h.detEqFromCols p)).hDistIdentity_4 _ U.s.elimMemRange _ hInlIdentity_63, BlockNormLeTheory.inlIdentity_42]
    linarith [BlockNormLeTheory.distBound_15 w₂ (L2Filtration.ofLatticeElement ((k • v).step a)).shiftByNegFirstMoment,
      dist_comm w₂ (L2Filtration.ofLatticeElement ((k • v).step a)).shiftByNegFirstMoment]
  have hDistPairCondition : dist ((PairCondition.subInProof_54 (h.detEqFromCols p)).R U.s.mvPolynomialEqAeval
      ((inlInProof_7 h.toExt).φ (L2Filtration.ofLatticeElement ((k • v).step a)).shiftByNegFirstMoment))
      ((PairCondition.subInProof_54 (h.detEqFromCols p)).R U.s.mvPolynomialEqAeval ((inlInProof_7 h.toExt).φ w₂)) ≤ U.θ :=
    ((PairCondition.subInProof_54 (h.detEqFromCols p)).hDistBound_6 _ U.s.elimMemRange _ _ hInlIdentity_75 hInlIdentity_63).trans
      (by rw [BlockNormLeTheory.distIdentity_88]; exact hDistBoundToExt)
  have detLaw : dist ((inlInProof_7 h.toExt).φ (k • y)) ((inlInProof_7 h.toExt).φ (U.hMap_8 i).1) ≤ U.θ := by
    rw [BlockNormLeTheory.distIdentity_88, uInProof_2, ← BlockNormLeTheory.distIdentity_99 g, smul_inv_smul]
    have h1 : dist y (g • (ℓ i).1) ≤ o := hyg
    have h3 : dist (g • (ℓ i).1) (g • (U.hMap_8 i).1) = dist (U.hMap_8 i).1 (ℓ i).1 := by
      rw [BlockNormLeTheory.distIdentity_99, dist_comm]
    linarith [dist_triangle y (g • (ℓ i).1) (g • (U.hMap_8 i).1), (U.isOpenMemTarget i).1]
  have derivationInProof_3 : dist ((inlInProof_7 h.toExt).φ (k • z)) ((inlInProof_7 h.toExt).φ z₂) ≤ U.θ :=
    (BlockNormLeTheory.distIdentity_88 _ _).trans_le hDistBoundToExt_6
  have hInlEqBy_7 : radius ((inlInProof_7 h.toExt).φ (U.hMap_8 i).1) ≤ ρ := by
    rw [BlockNormLeTheory.inlIdentity_42]; exact (U.norm_le i).1
  have hInlEqBy_8 : radius ((inlInProof_7 h.toExt).φ (k • z)) ≤ ρ := by
    rw [BlockNormLeTheory.inlIdentity_42, BlockNormLeTheory.distSmulHgEq]; exact hz.2
  have hInlEqInlIdentity : radius ((inlInProof_7 h.toExt).φ z₂) ≤ ρ + U.θ := (BlockNormLeTheory.inlIdentity_42 _).trans_le hAddEqBy_51
  have mulBoundInProof := (BlockNormLeTheory.mvPolynomialLeDist (PairCondition.subInProof_54 (h.detEqFromCols p)) hHZInclusionIdentity hM (hHxIdentity_4 hInlIdentity_72 hInlIdentity_58)
    (hHxIdentity_4 hInlEqMem_2 hInlIdentity_73)).trans (mul_le_mul ((distBound _ _ _ _).trans (add_le_add detLaw derivationInProof_3)) matrixInProof_35
      dist_nonneg (by linarith))
  have constantCoeffEqAdd := (BlockNormLeTheory.mvPolynomialDist (PairCondition.subInProof_54 (h.detEqFromCols p)) (n := U.s.mvPolynomialEqAeval) hM hM₂
    (hHxIdentity_4 hInlEqMem_2 hInlIdentity_73)).trans (mul_le_mul ((BlockNormLeTheory.spanLeCard _ _).trans (add_le_add hInlEqBy_7 hInlEqInlIdentity))
      hDistPairCondition dist_nonneg (by linarith))
  have sc := (BlockNormLeTheory.mvPolynomialLeDist (PairCondition.subInProof_54 (h.detEqFromCols p)) hHZInclusionIdentity hM₂ hInlIdentity_73 hInlIdentity_58).trans
    (mul_le_mul ((dist_comm _ _).le.trans derivationInProof_3) hDistBound_22 dist_nonneg hValuePos_26)
  have sd := (BlockNormLeTheory.mvPolynomialDist (PairCondition.subInProof_54 (h.detEqFromCols p)) (n := U.s.mvPolynomialEqAeval) hM₂ hM
    hInlIdentity_58).trans (mul_le_mul hInlEqBy_8 ((dist_comm _ _).le.trans hDistPairCondition) dist_nonneg kInProof)
  have key : (U.θ + U.θ) * (1 / 2) + (ρ + (ρ + U.θ)) * U.θ + U.θ * (1 / 2 + U.θ) + ρ * U.θ ≤
      9 * U.θ * (ρ + U.θ + 1) := by
    nlinarith [mul_nonneg hValuePos_26 kInProof, mul_nonneg hValuePos_26 hValuePos_26]
  linarith [(abs_le.1 mulBoundInProof).1, (abs_le.1 mulBoundInProof).2, (abs_le.1 constantCoeffEqAdd).1, (abs_le.1 constantCoeffEqAdd).2, (abs_le.1 sc).1,
    (abs_le.1 sc).2, (abs_le.1 sd).1, (abs_le.1 sd).2]

end ToExtBlockTheory
end ArtinLSeries.PlaceApproximation
