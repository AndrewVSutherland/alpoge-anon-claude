module

public import P.RationalPointApproximation.PlaceApproximation.IndepCondition
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.AppStep
public import P.GaloisGeometryBaseChange.ResidueStepBounds.StepCondition

@[expose] public section

noncomputable section

namespace ArtinLSeries.PlaceApproximation.DistTriangleDistCommTheory

open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field ArtinLSeries.PlaceApproximation ArtinLSeries.PlaceApproximation.ClosedImpl
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem toExtInProof_8 {h : Ext L} {I : Finset MixedAlphabetIndex} {x : h.W.M.F} (c : ℝ≥0) (hx : RenamingDisjointCondition I x) :
    RenamingDisjointCondition I (c • x) := by
  intro g I' hg hd
  have e : h.W.actFiltration g x = x := hx g I' hg hd
  show h.W.actFiltration g (c • x) = c • x
  rw [h.W.subgroupEquivNatAbsEq, e]

theorem monoLeftSubsetUnionLeft {h : Ext L} {I : Finset MixedAlphabetIndex} {x x' : h.W.M.F} (hx : RenamingDisjointCondition I x)
    (hx' : RenamingDisjointCondition I x') : RenamingDisjointCondition I (x ⊞₂ x') := by
  intro g I' hg hd
  have e : h.W.actFiltration g x = x := hx g I' hg hd
  have e' : h.W.actFiltration g x' = x' := hx' g I' hg hd
  show h.W.actFiltration g (x ⊞₂ x') = x ⊞₂ x'
  rw [h.W.subgroupEquivNatAbsEq_2, e, e']

theorem distIdentity_185 {h : Ext L} (g : renamingGroup MixedAlphabetIndex) (x x' : h.W.M.F) : dist (g • x) (g • x') = dist x x' :=
  (h.W.isometryInProof_2 g).dist_eq x x'

theorem distExistsFilterEq {h : Ext L} (g : renamingGroup MixedAlphabetIndex) (x : h.W.M.F) : radius (g • x) = radius x := by
  show dist (h.W.actFiltration g x) 0 = dist x 0
  calc dist (h.W.actFiltration g x) 0 = dist (h.W.actFiltration g x) (h.W.actFiltration g 0) := by rw [h.W.existsFilter]
    _ = dist x 0 := (h.W.isometryInProof_2 g).dist_eq x 0

theorem artinLSeriesEq_11 {h : Ext L} (g : renamingGroup MixedAlphabetIndex) (x : h.W.M.F) : (g • x).firstMoment = x.firstMoment := h.W.subgroupEquivMatrixEq g x

theorem artinLSeriesEq_6 {h : Ext L} (g : renamingGroup MixedAlphabetIndex) (c : ℝ≥0) (a b : h.W.M.F) :
    g • (c • (a ⊞₂ b)) = c • (g • a ⊞₂ g • b) := by
  show h.W.actFiltration g (c • (a ⊞₂ b)) = c • (h.W.actFiltration g a ⊞₂ h.W.actFiltration g b)
  rw [h.W.subgroupEquivNatAbsEq, h.W.subgroupEquivNatAbsEq_2]

theorem artinLSeriesEq_15 {h : Ext L} (g : renamingGroup MixedAlphabetIndex) (c : ℝ≥0) (a : h.W.M.F) : g • (c • a) = c • (g • a) :=
  h.W.subgroupEquivNatAbsEq g c a

theorem existsNilCons_3 {h : Ext L} (l : List h.W.M.F) (H : ∀ x ∈ l, ∃ I : Finset MixedAlphabetIndex, RenamingDisjointCondition I x) :
    ∃ J₀ : Finset MixedAlphabetIndex, ∀ x ∈ l, RenamingDisjointCondition J₀ x := by
  induction l with
  | nil => exact ⟨∅, fun x hx => by simp at hx⟩
  | cons a l ih =>
    obtain ⟨Ia, ha⟩ := H a (by simp)
    obtain ⟨J₀, hJImpl⟩ := ih fun x hx => H x (by simp [hx])
    refine ⟨Ia ∪ J₀, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ha.mono Finset.subset_union_left
    · exact (hJImpl x hx).mono Finset.subset_union_right

theorem pairConditionIdentity_2 {h : SubmoduleMaskElimMaskData L} {p : valuationSubringInProof L} (s : MvPolynomialSmallAevalIsLeftData h p) (σ : renamingGroup MixedAlphabetIndex)
    (hσ : (h.aevalEqValuationSubring p).shiftBoundSubtype σ s.mvPolynomialEqAeval = s.mvPolynomialEqAeval) (Y X : h.W.M.F) :
    (PairCondition.subInProof_54 (h.detEqFromCols p)).mvPolynomialInProof_4 s.mvPolynomialEqAeval (σ • Y) ((PairCondition.subInProof_54 (h.detEqFromCols p)).R s.mvPolynomialEqAeval (σ • X)) =
      (PairCondition.subInProof_54 (h.detEqFromCols p)).mvPolynomialInProof_4 s.mvPolynomialEqAeval Y ((PairCondition.subInProof_54 (h.detEqFromCols p)).R s.mvPolynomialEqAeval X) := by
  have logInProof_154 : (h.aevalEqValuationSubring p).shiftBoundSubtype σ (mvPolynomialEqLam (h.detEqFromCols p) s.mvPolynomialEqAeval X) = mvPolynomialEqLam (h.detEqFromCols p) s.mvPolynomialEqAeval (h.W.actFiltration σ X) := by
    rw [hnAppEq (h.detEqFromCols p) (h.aevalEqValuationSubring p) (⟨h.W.act, h.W.rank_act⟩ : FiniteMassSubmoduleSystem.ClosedAppSubAppData (renamingGroup MixedAlphabetIndex) h.W.M)
      (h.actIdentity_2 p) σ s.mvPolynomialEqAeval X, hσ] <;> rfl
  have e1 := TendstoOrderLeOfForallPosLeAddTheory.sumCongrEq h p σ Y (mvPolynomialEqLam (h.detEqFromCols p) s.mvPolynomialEqAeval X)
  have e2 := TendstoOrderLeOfForallPosLeAddTheory.sumCongrEq h p σ Y s.mvPolynomialEqAeval
  rw [logInProof_154] at e1
  rw [hσ] at e2
  show (h.surjectiveIffValuation p).b (h.W.actFiltration σ Y) (mvPolynomialEqLam (h.detEqFromCols p) s.mvPolynomialEqAeval (h.W.actFiltration σ X)) - (h.surjectiveIffValuation p).b (h.W.actFiltration σ Y) s.mvPolynomialEqAeval =
    (h.surjectiveIffValuation p).b Y (mvPolynomialEqLam (h.detEqFromCols p) s.mvPolynomialEqAeval X) - (h.surjectiveIffValuation p).b Y s.mvPolynomialEqAeval
  rw [e1, e2]

theorem zModIdentity_3 {h : SubmoduleMaskElimMaskData L} {p : valuationSubringInProof L} {ι : Type} {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0}
    {ρ o : ℝ} (U : IndepCondition h p ℓ A ρ o) {y u : h.W.M.F} (hyuImpl : (y, u) ∈ SingleLieSubalgebraCases h.toExt ℓ o)
    {z w : h.W.M.F} (hz : MatrixDerivationCondition h.toExt ρ z) (hw : MatrixDerivationCondition h.toExt ρ w)
    (hap : OrderDualCondition h.toExt {u} {z, w}) :
    ∃ (i : ι) (u₁ z₁ w₁ : h.W.M.F) (J : Finset MixedAlphabetIndex), AtTopHQCondition J ∧ RenamingDisjointCondition J z₁ ∧ RenamingDisjointCondition J w₁ ∧
      CardFilterCondition u₁ ∧ CardFilterCondition z₁ ∧ CardFilterCondition w₁ ∧ radius z₁ ≤ ρ ∧ radius w₁ ≤ ρ ∧
      dist u₁ ((inlInProof_7 h.toExt).φ (U.hMap_8 i).2) ≤ U.θ ∧ radius ((inlInProof_7 h.toExt).φ (U.hMap_8 i).2) ≤ ρ ∧
      U.s.toExtInProof_2.b z (U.s.toExtInProof_2.isUnitIffEval (A • (u ⊞₂ w))) - U.s.toExtInProof_2.b z (U.s.toExtInProof_2.isUnitIffEval (A • w)) =
        (PairCondition.subInProof_54 (h.detEqFromCols p)).mvPolynomialInProof_4 U.s.mvPolynomialEqAeval z₁ ((PairCondition.subInProof_54 (h.detEqFromCols p)).R U.s.mvPolynomialEqAeval (A • (u₁ ⊞₂ w₁))) -
          (PairCondition.subInProof_54 (h.detEqFromCols p)).mvPolynomialInProof_4 U.s.mvPolynomialEqAeval z₁ ((PairCondition.subInProof_54 (h.detEqFromCols p)).R U.s.mvPolynomialEqAeval (A • w₁)) := by
  obtain ⟨-, hu0, i, g, -, hdu⟩ := hyuImpl
  have hValueEqZero_27 : u.firstMoment = 0 := hu0
  have hExteriorPowerGt : dist u (g • (ℓ i).2) ≤ o := hdu
  obtain ⟨k, I, J, hJ0Impl, -, hkA, hKLePow⟩ := finsuppIdentity h.toExt hap g⁻¹ U.I₀
  have hku := hkA u (Set.mem_singleton u)
  have hLogLeZ_2 : RenamingDisjointCondition J (k • z) := hKLePow z (by simp)
  have complexInProof_8 : RenamingDisjointCondition J (k • w) := hKLePow w (by simp)
  obtain ⟨g1, hg1⟩ := (inlInProof_7 h.toExt).spec (I ∪ J ∪ U.I₀)
  have frameInProof_97 : I ⊆ I ∪ J ∪ U.I₀ := Finset.subset_union_left.trans Finset.subset_union_left
  have hInrIdentity_4 : J ⊆ I ∪ J ∪ U.I₀ := Finset.subset_union_right.trans Finset.subset_union_left
  have s0 : U.I₀ ⊆ I ∪ J ∪ U.I₀ := Finset.subset_union_right
  have hRingHomEqBy : (inlInProof_7 h.toExt).φ (k • u) = g1 • (k • u) := hg1 _ (hku.2.mono frameInProof_97)
  have expInProof_152 : (inlInProof_7 h.toExt).φ (k • z) = g1 • (k • z) := hg1 _ (hLogLeZ_2.mono hInrIdentity_4)
  have hφw : (inlInProof_7 h.toExt).φ (k • w) = g1 • (k • w) := hg1 _ (complexInProof_8.mono hInrIdentity_4)
  have hInlEqOverLine : (inlInProof_7 h.toExt).φ (U.hMap_8 i).2 = g1 • (U.hMap_8 i).2 := hg1 _ ((U.overLine i).2.mono s0)
  have hφ1 : (inlInProof_7 h.toExt).φ (A • (k • u ⊞₂ k • w)) =
      A • ((inlInProof_7 h.toExt).φ (k • u) ⊞₂ (inlInProof_7 h.toExt).φ (k • w)) := by
    rw [hg1 _ (toExtInProof_8 A (monoLeftSubsetUnionLeft (hku.2.mono frameInProof_97) (complexInProof_8.mono hInrIdentity_4))), hRingHomEqBy, hφw, artinLSeriesEq_6]
  have hφ2 : (inlInProof_7 h.toExt).φ (A • (k • w)) = A • (inlInProof_7 h.toExt).φ (k • w) := by
    rw [hg1 _ (toExtInProof_8 A (complexInProof_8.mono hInrIdentity_4)), hφw, artinLSeriesEq_15]
  obtain ⟨J₀, hJ₀⟩ := existsNilCons_3 U.s.logDetEqMax fun x hx => (U.s.signIdentity x hx).imp fun _ hI => hI.2
  obtain ⟨σ, hPtIdentity, hToExt_15, labOfApply, hfarImpl, -, hSigEqMulLeMulOfNonnegRight⟩ := existsSubgroupEquivInl U.s J₀ hJ₀ hJ0Impl.symm
  have hσ := pairConditionIdentity_2 U.s σ hPtIdentity
  have hk : ∀ x, U.s.toExtInProof_2.b z (U.s.toExtInProof_2.isUnitIffEval x) = U.s.toExtInProof_2.b (k • z) (U.s.toExtInProof_2.isUnitIffEval (k • x)) := by
    intro x
    rw [ArtinLSeries.LamDenseIsDenseLamData.artinLSeriesEq, ArtinLSeries.LamDenseIsDenseLamData.sumCongrEq]
  have hB : ∀ x, U.s.toExtInProof_2.b (k • z) (U.s.toExtInProof_2.isUnitIffEval x) =
      (PairCondition.subInProof_54 (h.detEqFromCols p)).mvPolynomialInProof_4 U.s.mvPolynomialEqAeval ((inlInProof_7 h.toExt).φ (k • z))
        ((PairCondition.subInProof_54 (h.detEqFromCols p)).R U.s.mvPolynomialEqAeval ((inlInProof_7 h.toExt).φ x)) := by
    intro x
    rw [MvPolynomialSmallAevalIsLeftData.toExtEqPairCondition U.s (k • z) (m := U.s.toExtInProof_2.isUnitIffEval x) (U.s.toExtInProof_2.surjectiveIffValuation.integralIdentityIdentity x x).2.1,
      MvPolynomialSmallAevalIsLeftData.toExtEqInl] <;> rfl
  refine ⟨i, σ • (inlInProof_7 h.toExt).φ (k • u), σ • (inlInProof_7 h.toExt).φ (k • z),
    σ • (inlInProof_7 h.toExt).φ (k • w), labOfApply, hfarImpl, hSigEqMulLeMulOfNonnegRight _ hLogLeZ_2, hSigEqMulLeMulOfNonnegRight _ complexInProof_8, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (σ • (inlInProof_7 h.toExt).φ (k • u)).firstMoment = 0
    rw [hRingHomEqBy, artinLSeriesEq_11, artinLSeriesEq_11, artinLSeriesEq_11]
    exact hValueEqZero_27
  · show (σ • (inlInProof_7 h.toExt).φ (k • z)).firstMoment = 0
    rw [expInProof_152, artinLSeriesEq_11, artinLSeriesEq_11, artinLSeriesEq_11]
    exact hz.1
  · show (σ • (inlInProof_7 h.toExt).φ (k • w)).firstMoment = 0
    rw [hφw, artinLSeriesEq_11, artinLSeriesEq_11, artinLSeriesEq_11]
    exact hw.1
  · rw [expInProof_152, distExistsFilterEq, distExistsFilterEq, distExistsFilterEq]
    exact hz.2
  · rw [hφw, distExistsFilterEq, distExistsFilterEq, distExistsFilterEq]
    exact hw.2
  · rw [← hToExt_15 _ (U.overLine i).2, distIdentity_185, hRingHomEqBy, hInlEqOverLine, distIdentity_185, hku.1]
    have e : dist (g⁻¹ • u) (U.hMap_8 i).2 = dist u (g • (U.hMap_8 i).2) := by
      rw [← distIdentity_185 g, smul_inv_smul]
    rw [e]
    have t := dist_triangle u (g • (ℓ i).2) (g • (U.hMap_8 i).2)
    rw [distIdentity_185] at t
    have n2Impl := (U.isOpenMemTarget i).2
    rw [dist_comm] at n2Impl
    linarith
  · rw [hInlEqOverLine, distExistsFilterEq]
    exact (U.norm_le i).2
  · calc U.s.toExtInProof_2.b z (U.s.toExtInProof_2.isUnitIffEval (A • (u ⊞₂ w))) - U.s.toExtInProof_2.b z (U.s.toExtInProof_2.isUnitIffEval (A • w))
        = U.s.toExtInProof_2.b (k • z) (U.s.toExtInProof_2.isUnitIffEval (A • (k • u ⊞₂ k • w))) -
            U.s.toExtInProof_2.b (k • z) (U.s.toExtInProof_2.isUnitIffEval (A • (k • w))) := by
          rw [hk (A • (u ⊞₂ w)), hk (A • w), artinLSeriesEq_6 k A u w, artinLSeriesEq_15 k A w]
      _ = (PairCondition.subInProof_54 (h.detEqFromCols p)).mvPolynomialInProof_4 U.s.mvPolynomialEqAeval ((inlInProof_7 h.toExt).φ (k • z))
            ((PairCondition.subInProof_54 (h.detEqFromCols p)).R U.s.mvPolynomialEqAeval ((inlInProof_7 h.toExt).φ (A • (k • u ⊞₂ k • w)))) -
          (PairCondition.subInProof_54 (h.detEqFromCols p)).mvPolynomialInProof_4 U.s.mvPolynomialEqAeval ((inlInProof_7 h.toExt).φ (k • z))
            ((PairCondition.subInProof_54 (h.detEqFromCols p)).R U.s.mvPolynomialEqAeval ((inlInProof_7 h.toExt).φ (A • (k • w)))) := by
          rw [hB, hB]
      _ = (PairCondition.subInProof_54 (h.detEqFromCols p)).mvPolynomialInProof_4 U.s.mvPolynomialEqAeval ((inlInProof_7 h.toExt).φ (k • z))
            ((PairCondition.subInProof_54 (h.detEqFromCols p)).R U.s.mvPolynomialEqAeval
              (A • ((inlInProof_7 h.toExt).φ (k • u) ⊞₂ (inlInProof_7 h.toExt).φ (k • w)))) -
          (PairCondition.subInProof_54 (h.detEqFromCols p)).mvPolynomialInProof_4 U.s.mvPolynomialEqAeval ((inlInProof_7 h.toExt).φ (k • z))
            ((PairCondition.subInProof_54 (h.detEqFromCols p)).R U.s.mvPolynomialEqAeval (A • (inlInProof_7 h.toExt).φ (k • w))) := by
          rw [hφ1, hφ2]
      _ = _ := by
          rw [← artinLSeriesEq_6 σ A, ← artinLSeriesEq_15 σ A, hσ, hσ]

end ArtinLSeries.PlaceApproximation.DistTriangleDistCommTheory
