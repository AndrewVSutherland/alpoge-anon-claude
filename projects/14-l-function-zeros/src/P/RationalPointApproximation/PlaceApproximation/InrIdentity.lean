module

public import P.RationalPointApproximation.PlaceApproximation.IndepCondition
public import P.RationalPointApproximation.PlaceApproximation.IntermediateFieldGt
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.AppStep
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.ExactModel
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

@[expose] public section

noncomputable section

namespace ArtinLSeries.PlaceApproximation

open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field ArtinLSeries.PlaceApproximation.ClosedImpl
open scoped NNReal NumberField

namespace BlockNormLeTheory_2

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

theorem mvPolynomialBound_32 {Λ : X} (hΛ : Λ ∈ S.BsImpl) {A : ℝ≥0} {ρ θ E : ℝ} (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ)
    {y z u w y' z' u' w' : L2Filtration 𝔏} (subIffAsIdeal : CardFilterCondition y) (zeroLocusGt : CardFilterCondition z) (isUnitComap : CardFilterCondition u)
    (padicIntDistinct : CardFilterCondition w) (upTop_2 : CardFilterCondition y') (toExtInProof_25 : CardFilterCondition z') (toExtInProof_23 : CardFilterCondition u') (toExtInProof_22 : CardFilterCondition w')
    (valueEqZero_14 : dist y y' ≤ θ) (totalDegreeEqElim : dist z z' ≤ θ) (du : dist u u' ≤ θ) (mulIdentity_9 : dist w w' ≤ θ)
    (ny : radius y' ≤ ρ) (maxBound_2 : radius u' ≤ ρ) (nz : radius z ≤ ρ) (minAnalyticAt : radius w ≤ ρ)
    (h' : S.mvPolynomialInProof_4 Λ (y' ⊞₂ z') (S.R Λ (A • (u' ⊞₂ w'))) ≤
      S.mvPolynomialInProof_4 Λ y' (S.R Λ (A • u')) + S.mvPolynomialInProof_4 Λ z' (S.R Λ (A • (u' ⊞₂ w'))) + E) :
    S.mvPolynomialInProof_4 Λ (y ⊞₂ z) (S.R Λ (A • (u ⊞₂ w))) ≤
      S.mvPolynomialInProof_4 Λ y (S.R Λ (A • u)) + S.mvPolynomialInProof_4 Λ z (S.R Λ (A • (u ⊞₂ w))) +
        (E + A * θ * (20 * ρ + 10 * θ)) := by
  have hZImpl : Λ ∈ S.Z := S.hZInclusion hΛ
  have cbImpl : ∀ {a b : L2Filtration 𝔏}, CardFilterCondition a → CardFilterCondition b → CardFilterCondition (a ⊞₂ b) := fun ha hb => by
    unfold CardFilterCondition at *
    rw [L2Filtration.addIdentity, ha, hb, add_zero]
  have cs : ∀ {a : L2Filtration 𝔏}, CardFilterCondition a → CardFilterCondition (A • a) := fun ha => MetricSpaceStepConditionConcaveOn.unfoldMulIdentity ha A
  have mem : ∀ {a : L2Filtration 𝔏}, CardFilterCondition a → S.R Λ a ∈ S.Z := fun ha => S.hZMembership Λ hΛ _ ha
  have selfInProof : ∀ {a : L2Filtration 𝔏}, CardFilterCondition a → dist (S.R Λ (A • a)) Λ = A * radius a := fun ha => by
    rw [S.hDistIdentity_4 Λ hΛ _ (cs ha), RadialMetricAction.valuationIdentity_3]
  have hToExt_10 : ∀ {a b : L2Filtration 𝔏}, CardFilterCondition a → CardFilterCondition b →
      dist (S.R Λ (A • a)) (S.R Λ (A • b)) ≤ A * dist a b := fun ha hb => by
    rw [← RadialMetricAction.distIdentity]
    exact S.hDistBound_6 Λ hΛ _ _ (cs ha) (cs hb)
  have hAuxBnd : (0 : ℝ) ≤ A := A.2
  have hAddEqDistBound : radius y ≤ ρ + θ := by linarith [distBound_15 y y']
  have hCover : radius z' ≤ ρ + θ := by linarith [distBound_15 z' z, dist_comm z z']
  have hAddEqBy_180 : radius (u ⊞₂ w) ≤ 2 * ρ + θ := by
    linarith [spanLeCard u w, distBound_15 u u']
  have hAddEqBy_108 : radius (u' ⊞₂ w') ≤ 2 * ρ + θ := by
    linarith [spanLeCard u' w', distBound_15 w' w, dist_comm w w']
  have hAddIdentity_247 : radius (y' ⊞₂ z') ≤ 2 * ρ + θ := by linarith [spanLeCard y' z']
  have hDistEqDistBound : dist (y ⊞₂ z) (y' ⊞₂ z') ≤ 2 * θ := by linarith [distBound y z y' z']
  have hDistEqDistBound_2 : dist (u ⊞₂ w) (u' ⊞₂ w') ≤ 2 * θ := by linarith [distBound u w u' w']
  have singleIdentity := mvPolynomialLeDist S hZImpl (mem (cs (cbImpl isUnitComap padicIntDistinct))) (cbImpl subIffAsIdeal zeroLocusGt) (cbImpl upTop_2 toExtInProof_25)
  rw [selfInProof (cbImpl isUnitComap padicIntDistinct)] at singleIdentity
  have hSingleIdentityIdentity := singleIdentity.trans (mul_le_mul hDistEqDistBound (mul_le_mul_of_nonneg_left hAddEqBy_180 hAuxBnd)
    (mul_nonneg hAuxBnd (valueNonneg _)) (by linarith))
  have evalIdentity := mvPolynomialDist S (n := Λ) (mem (cs (cbImpl isUnitComap padicIntDistinct))) (mem (cs (cbImpl toExtInProof_23 toExtInProof_22))) (cbImpl upTop_2 toExtInProof_25)
  have hBEqFieldSimp := evalIdentity.trans (mul_le_mul hAddIdentity_247 ((hToExt_10 (cbImpl isUnitComap padicIntDistinct) (cbImpl toExtInProof_23 toExtInProof_22)).trans
    (mul_le_mul_of_nonneg_left hDistEqDistBound_2 hAuxBnd)) dist_nonneg (by linarith))
  have polynomialEqMvPolynomial := mvPolynomialLeDist S hZImpl (mem (cs toExtInProof_23)) upTop_2 subIffAsIdeal
  rw [selfInProof toExtInProof_23] at polynomialEqMvPolynomial
  have hMulLeMulIdentity_15 := polynomialEqMvPolynomial.trans (mul_le_mul ((dist_comm y' y).trans_le valueEqZero_14) (mul_le_mul_of_nonneg_left maxBound_2 hAuxBnd)
    (mul_nonneg hAuxBnd (valueNonneg _)) hθ)
  have mvPolynomialInProof_20 := mvPolynomialDist S (n := Λ) (mem (cs toExtInProof_23)) (mem (cs isUnitComap)) subIffAsIdeal
  have hMvPolynomialIdentity_138 := mvPolynomialInProof_20.trans (mul_le_mul hAddEqDistBound ((hToExt_10 toExtInProof_23 isUnitComap).trans
    (mul_le_mul_of_nonneg_left ((dist_comm u' u).trans_le du) hAuxBnd)) dist_nonneg (by linarith))
  have efImpl := mvPolynomialLeDist S hZImpl (mem (cs (cbImpl toExtInProof_23 toExtInProof_22))) toExtInProof_25 zeroLocusGt
  rw [selfInProof (cbImpl toExtInProof_23 toExtInProof_22)] at efImpl
  have hMulLeMulIdentity_13 := efImpl.trans (mul_le_mul ((dist_comm z' z).trans_le totalDegreeEqElim) (mul_le_mul_of_nonneg_left hAddEqBy_108 hAuxBnd)
    (mul_nonneg hAuxBnd (valueNonneg _)) hθ)
  have eg := mvPolynomialDist S (n := Λ) (mem (cs (cbImpl toExtInProof_23 toExtInProof_22))) (mem (cs (cbImpl isUnitComap padicIntDistinct))) zeroLocusGt
  have hMulLeMulIdentity_19 := eg.trans (mul_le_mul nz ((hToExt_10 (cbImpl toExtInProof_23 toExtInProof_22) (cbImpl isUnitComap padicIntDistinct)).trans
    (mul_le_mul_of_nonneg_left ((dist_comm _ _).trans_le hDistEqDistBound_2) hAuxBnd)) dist_nonneg hρ)
  have hfin : 2 * θ * (A * (2 * ρ + θ)) + (2 * ρ + θ) * (A * (2 * θ)) + θ * (A * ρ) +
      (ρ + θ) * (A * θ) + θ * (A * (2 * ρ + θ)) + ρ * (A * (2 * θ)) ≤
      A * θ * (20 * ρ + 10 * θ) := by
    nlinarith [mul_nonneg (mul_nonneg hAuxBnd hθ) hρ, mul_nonneg (mul_nonneg hAuxBnd hθ) hθ]
  linarith [(abs_sub_le_iff.1 hSingleIdentityIdentity).1, (abs_sub_le_iff.1 hBEqFieldSimp).1, (abs_sub_le_iff.1 hMulLeMulIdentity_15).1,
    (abs_sub_le_iff.1 hMvPolynomialIdentity_138).1, (abs_sub_le_iff.1 hMulLeMulIdentity_13).1, (abs_sub_le_iff.1 hMulLeMulIdentity_19).1]

end padicAlgCl_25
section Ext

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : Ext L}

theorem indepConditionEq (g : renamingGroup MixedAlphabetIndex) (x y : h.W.M.F) : g • (x ⊞₂ y) = g • x ⊞₂ g • y := by
  simp only [GaussianGeometry.arithmeticActionLeftMulMatrix]
  exact h.W.subgroupEquivNatAbsEq_2 g x y

theorem indepConditionEq_6 (g : renamingGroup MixedAlphabetIndex) (t : ℝ≥0) (x : h.W.M.F) : g • (t • x) = t • (g • x) := by
  simp only [GaussianGeometry.arithmeticActionLeftMulMatrix]
  exact h.W.subgroupEquivNatAbsEq g t x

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

theorem inlIdentity_97 (t : ℝ≥0) (x : h.W.M.F) : (inlInProof_7 h).φ (t • x) = t • (inlInProof_7 h).φ x :=
  FiniteMassSubmoduleSystem.coneIdentity_2 (renameEqCoeff (denseInProof_6 h)) (fun A => artinLSeries_27 (denseInProof_6 h) Unit A) t x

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

end Block
end BlockNormLeTheory_2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : SubmoduleMaskElimMaskData L} {p : valuationSubringInProof L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

namespace IndepCondition

theorem intermediateFieldGt (U : IndepCondition h p ℓ A ρ o) {γ : ℝ}
    (hγ : (A * (ρ + U.θ) + U.r) ^ 2 / (2 * U.t) + 4 * U.ε +
      5 * U.r * √(U.r' + 1) * (U.e + 2 * U.κ) ^ (1 / 4 : ℝ) + U.κ +
      (U.r + 2 * (ρ + U.θ)) * √(2 * (U.e + U.κ)) + A * U.θ * (20 * ρ + 10 * U.θ) ≤ A * γ) :
    ∀ y u : h.W.M.F, (y, u) ∈ SingleLieSubalgebraCases h.toExt ℓ o → ∀ z w : h.W.M.F, MatrixDerivationCondition h.toExt ρ z →
      MatrixDerivationCondition h.toExt ρ w → OrderDualCondition h.toExt {y, u} {z, w} →
        U.s.toExtInProof_2.b (y ⊞₂ z) (U.s.toExtInProof_2.isUnitIffEval (A • (u ⊞₂ w))) ≤
          U.s.toExtInProof_2.b y (U.s.toExtInProof_2.isUnitIffEval (A • u)) + U.s.toExtInProof_2.b z (U.s.toExtInProof_2.isUnitIffEval (A • (u ⊞₂ w))) + A * γ := by
  intro y u hyuImpl z w hz hw hap
  obtain ⟨hy0, hu0, i, g, hyg, hugImpl⟩ := hyuImpl
  obtain ⟨k, I, J, hJImpl, -, hA, hB⟩ := finsuppIdentity h.toExt hap g⁻¹ U.I₀
  obtain ⟨uInProof_2, -⟩ := hA y (by simp)
  obtain ⟨hku, -⟩ := hA u (by simp)
  have hLogLeZ_2 : RenamingDisjointCondition J (k • z) := hB z (by simp)
  have complexInProof_8 : RenamingDisjointCondition J (k • w) := hB w (by simp)
  have kInProof : 0 ≤ ρ := (valueNonneg z).trans hz.2
  have hValuePos_26 : 0 ≤ U.θ := U.hValuePos_15.le
  have hAevalIdentity_4 : ∀ Y X : h.W.M.F,
      U.s.toExtInProof_2.b (k • Y) (U.s.toExtInProof_2.isUnitIffEval (k • X)) = U.s.toExtInProof_2.b Y (U.s.toExtInProof_2.isUnitIffEval X) := fun Y X => by
    rw [ArtinLSeries.LamDenseIsDenseLamData.artinLSeriesEq, ArtinLSeries.LamDenseIsDenseLamData.sumCongrEq]
  rw [← hAevalIdentity_4 (y ⊞₂ z), ← hAevalIdentity_4 y, ← hAevalIdentity_4 z]
  simp only [BlockNormLeTheory_2.indepConditionEq, BlockNormLeTheory_2.indepConditionEq_6]
  rw [BlockNormLeTheory_2.toExtEqPairCondition_2, BlockNormLeTheory_2.toExtEqPairCondition_2, BlockNormLeTheory_2.toExtEqPairCondition_2]
  simp only [BlockNormLeTheory_2.inlIdentity_37, BlockNormLeTheory_2.inlIdentity_97]
  have hz1Impl : (k • z).firstMoment = 0 := by rw [BlockNormLeTheory_2.indepConditionEq_2]; exact hz.1
  have hw1 : (k • w).firstMoment = 0 := by rw [BlockNormLeTheory_2.indepConditionEq_2]; exact hw.1
  obtain ⟨z₂, hDistBoundToExt_7, hDistBoundToExt_8, hDistBoundToExt_2, hDistBoundToExt_6⟩ := distBound_29 h.toExt hz1Impl hLogLeZ_2 U.hValuePos_15
  obtain ⟨w₂, hDistBoundToExt_4, hDistBoundToExt_3, hDistBoundToExt_5, hDistBoundToExt⟩ := distBound_29 h.toExt hw1 complexInProof_8 U.hValuePos_15
  obtain ⟨J₀, hJ₀⟩ := BlockNormLeTheory_2.spaceNeZero U.s.logDetEqMax (fun z hz => (U.s.signIdentity z hz).imp fun _ hI => hI.2)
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
      rw [BlockNormLeTheory_2.indepConditionEq_2, BlockNormLeTheory_2.inlIdentity_48]
      exact hxc
    have powBoundCastInjective : StepCondition (σ • (inlInProof_7 h.toExt).φ x) a := by
      refine BlockNormLeTheory_2.stepCondition_22 σ ?_
      rw [hgJ x hxJ]
      exact BlockNormLeTheory_2.stepCondition_22 minSqrt ha
    have casesZero : radius (σ • (inlInProof_7 h.toExt).φ x) ≤ ρ + U.θ := by
      rw [BlockNormLeTheory_2.distSmulHgEq, BlockNormLeTheory_2.inlIdentity_42]
      exact hxn
    refine ⟨ofRealIdentity, ⟨a, powBoundCastInjective⟩, casesZero, fun c hc => ⟨MetricSpaceStepConditionConcaveOn.unfoldMulIdentity ofRealIdentity c, ⟨c * a, powBoundCastInjective.smul c⟩, ?_, labOfApply,
      hfarImpl, BlockNormLeTheory_2.indepCondition_8 (hSigEqMulLeMulOfNonnegRight x hxJ) c⟩⟩
    rw [RadialMetricAction.valuationIdentity_3]
    exact (mul_le_mul_of_nonneg_left casesZero c.2).trans hc
  have hAddEqBy_51 : radius z₂ ≤ ρ + U.θ := by
    linarith [BlockNormLeTheory_2.distBound_15 z₂ (k • z), BlockNormLeTheory_2.distSmulHgEq k z, hz.2, dist_comm z₂ (k • z)]
  have hAddEqBy_55 : radius w₂ ≤ ρ + U.θ := by
    linarith [BlockNormLeTheory_2.distBound_15 w₂ (k • w), BlockNormLeTheory_2.distSmulHgEq k w, hw.2, dist_comm w₂ (k • w)]
  obtain ⟨hSignIdentity_4, hSignIdentity_6, hSignIdentity_3, hSignIdentity⟩ := signIdentity z₂ hDistBoundToExt_2 hDistBoundToExt_7 hDistBoundToExt_8 hAddEqBy_51
  obtain ⟨hSignIdentity_5, -, hSignIdentity_7, hSignIdentity_2⟩ := signIdentity w₂ hDistBoundToExt_5 hDistBoundToExt_4 hDistBoundToExt_3 hAddEqBy_55
  have hInlEqMem : CardFilterCondition ((inlInProof_7 h.toExt).φ (U.hMap_8 i).1) := (U.polynomialMvPolynomial_10.1 _ (U.mem i).1).1
  have hToSubringEqGenBound : CardFilterCondition ((inlInProof_7 h.toExt).φ (U.hMap_8 i).2) := by
    have e := (U.polynomialMvPolynomial_10.1 _ (U.mem i).2.1).1
    unfold CardFilterCondition at e ⊢
    rw [L2Filtration.mulIdentity_2] at e
    have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast U.rBound_4
    have hA0Impl : (A : ℝ) ≠ 0 := by linarith
    exact (mul_eq_zero.1 e).resolve_left hA0Impl
  have hst := MetricSpaceStepConditionConcaveOn.DerivationIntermediateFieldCondition.intermediateFieldGt (PairCondition.subInProof_54 (h.detEqFromCols p)) U.s.elimMemRange U.intermediateFieldAlgebraicNumbers U.polynomialMvPolynomial_10 U.adm
    (ρ := ρ + U.θ) (U.mem i).2.2.1 hToSubringEqGenBound hSignIdentity_4 hSignIdentity_6 hSignIdentity_3 hSignIdentity_5 hSignIdentity_7 (hSignIdentity_2 A U.powBoundInProof_5) U.valuePos_5
    (hSignIdentity U.t U.wLeV) U.addLeLog U.hValueNonneg_3
  have hInlIdentity_34 : σ • (inlInProof_7 h.toExt).φ (U.hMap_8 i).1 = (inlInProof_7 h.toExt).φ (U.hMap_8 i).1 :=
    hToExt_15 _ (U.overLine i).1
  have hInlIdentity_76 : σ • (inlInProof_7 h.toExt).φ (U.hMap_8 i).2 = (inlInProof_7 h.toExt).φ (U.hMap_8 i).2 :=
    hToExt_15 _ (U.overLine i).2
  have e1 : (inlInProof_7 h.toExt).φ (U.hMap_8 i).1 ⊞₂ σ • (inlInProof_7 h.toExt).φ z₂ =
      σ • ((inlInProof_7 h.toExt).φ (U.hMap_8 i).1 ⊞₂ (inlInProof_7 h.toExt).φ z₂) := by
    rw [BlockNormLeTheory_2.indepConditionEq, hInlIdentity_34]
  have e2 : A • ((inlInProof_7 h.toExt).φ (U.hMap_8 i).2 ⊞₂ σ • (inlInProof_7 h.toExt).φ w₂) =
      σ • (A • ((inlInProof_7 h.toExt).φ (U.hMap_8 i).2 ⊞₂ (inlInProof_7 h.toExt).φ w₂)) := by
    rw [BlockNormLeTheory_2.indepConditionEq_6, BlockNormLeTheory_2.indepConditionEq, hInlIdentity_76]
  rw [e1, e2, BlockNormLeTheory_2.pairConditionIdentity σ hToExt_14, BlockNormLeTheory_2.pairConditionIdentity σ hToExt_14] at hst
  have toXInProof : ∀ x : h.W.M.F, x.firstMoment = 0 → CardFilterCondition ((inlInProof_7 h.toExt).φ (k • x)) := fun x hx => by
    show ((inlInProof_7 h.toExt).φ (k • x)).firstMoment = 0
    rw [BlockNormLeTheory_2.inlIdentity_48, BlockNormLeTheory_2.indepConditionEq_2]
    exact hx
  have mvPolynomialBound : ∀ x : h.W.M.F, CardFilterCondition x → CardFilterCondition ((inlInProof_7 h.toExt).φ x) := fun x hx => by
    show ((inlInProof_7 h.toExt).φ x).firstMoment = 0
    rw [BlockNormLeTheory_2.inlIdentity_48]
    exact hx
  have detLaw : dist ((inlInProof_7 h.toExt).φ (k • y)) ((inlInProof_7 h.toExt).φ (U.hMap_8 i).1) ≤ U.θ := by
    rw [BlockNormLeTheory_2.distIdentity_88, uInProof_2]
    have e : dist (g⁻¹ • y) (ℓ i).1 = dist y (g • (ℓ i).1) := by
      rw [← BlockNormLeTheory_2.distIdentity_99 g, smul_inv_smul]
    linarith [dist_triangle (g⁻¹ • y) (ℓ i).1 (U.hMap_8 i).1, (U.isOpenMemTarget i).1, dist_comm (ℓ i).1 (U.hMap_8 i).1]
  have logDetGt : dist ((inlInProof_7 h.toExt).φ (k • u)) ((inlInProof_7 h.toExt).φ (U.hMap_8 i).2) ≤ U.θ := by
    rw [BlockNormLeTheory_2.distIdentity_88, hku]
    have e : dist (g⁻¹ • u) (ℓ i).2 = dist u (g • (ℓ i).2) := by
      rw [← BlockNormLeTheory_2.distIdentity_99 g, smul_inv_smul]
    linarith [dist_triangle (g⁻¹ • u) (ℓ i).2 (U.hMap_8 i).2, (U.isOpenMemTarget i).2, dist_comm (ℓ i).2 (U.hMap_8 i).2]
  have derivationInProof_3 : dist ((inlInProof_7 h.toExt).φ (k • z)) ((inlInProof_7 h.toExt).φ z₂) ≤ U.θ := by
    rw [BlockNormLeTheory_2.distIdentity_88]; exact hDistBoundToExt_6
  have weierstrassCurve_3 : dist ((inlInProof_7 h.toExt).φ (k • w)) ((inlInProof_7 h.toExt).φ w₂) ≤ U.θ := by
    rw [BlockNormLeTheory_2.distIdentity_88]; exact hDistBoundToExt
  have oneLeMulOfOneLeOfOneLe : radius ((inlInProof_7 h.toExt).φ (U.hMap_8 i).1) ≤ ρ := by
    rw [BlockNormLeTheory_2.inlIdentity_42]; exact (U.norm_le i).1
  have instIsUltrametricDistMatrix : radius ((inlInProof_7 h.toExt).φ (U.hMap_8 i).2) ≤ ρ := by
    rw [BlockNormLeTheory_2.inlIdentity_42]; exact (U.norm_le i).2
  have hInlEqBy_3 : radius ((inlInProof_7 h.toExt).φ (k • z)) ≤ ρ := by
    rw [BlockNormLeTheory_2.inlIdentity_42, BlockNormLeTheory_2.distSmulHgEq]; exact hz.2
  have nW : radius ((inlInProof_7 h.toExt).φ (k • w)) ≤ ρ := by
    rw [BlockNormLeTheory_2.inlIdentity_42, BlockNormLeTheory_2.distSmulHgEq]; exact hw.2
  have ht := BlockNormLeTheory_2.mvPolynomialBound_32 (PairCondition.subInProof_54 (h.detEqFromCols p)) U.s.elimMemRange kInProof hValuePos_26 (toXInProof y hy0) (toXInProof z hz.1)
    (toXInProof u hu0) (toXInProof w hw.1) hInlEqMem (mvPolynomialBound z₂ hDistBoundToExt_7) hToSubringEqGenBound (mvPolynomialBound w₂ hDistBoundToExt_4) detLaw derivationInProof_3 logDetGt weierstrassCurve_3 oneLeMulOfOneLeOfOneLe instIsUltrametricDistMatrix hInlEqBy_3 nW hst
  linarith [ht, hγ]

end IndepCondition
end ArtinLSeries.PlaceApproximation
