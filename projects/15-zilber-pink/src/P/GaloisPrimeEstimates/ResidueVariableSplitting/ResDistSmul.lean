module
public import P.GaloisReductionEstimates.RationalPointHeights.BoundedDegreeMembership
public import P.GaloisPrimeEstimates.ModulusChanges.AttachHS
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.GaloisReductionEstimates.FiltrationReduction.DistBound
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.ExactModel
import P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

theorem PairMemDomUpperData.IsHomogeneousSubalgebraCondition.smul {x : w.W.M.F} {R B e : ℝ} (h : w.IsHomogeneousSubalgebraCondition x R B e) (c : ℝ≥0) :
    w.IsHomogeneousSubalgebraCondition (c • x) (c * R) (c * B) (c * e) := by
  obtain ⟨y, hy, hd⟩ := h
  refine ⟨c • y, hy.smul c, ?_⟩
  rw [RadialMetricAction.distIdentity]
  exact mul_le_mul_of_nonneg_left hd c.coe_nonneg

theorem PairMemDomUpperData.IsHomogeneousSubalgebraCondition.g {x : w.W.M.F} {R B e : ℝ} (h : w.IsHomogeneousSubalgebraCondition x R B e) (g : mixedRenamingGroup) : w.IsHomogeneousSubalgebraCondition (g • x) R B e := by
  obtain ⟨y, hy, hd⟩ := h
  exact ⟨g • y, PairMemDomUpperData.IsRat.g w hy g, by rw [_root_.dist_smul]; exact hd⟩

theorem algebraMapInProof_25 {x : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) {N e : ℝ} (hN : 1 ≤ N) (he : 0 < e) (he1 : e ≤ 1)
    (hn : radius (w.W.F x) ≤ N) : w.IsHomogeneousSubalgebraCondition (w.W.F x) (10 * N ^ 2 / e) (w.algebraMapInProof * (N + 1)) e := by
  set z := w.W.F x
  have hz0Impl : z.firstMoment = 0 := (w.W.normIdentity hx).1
  have hm : totalRank (w.W.M.Sub Unit) = 1 := by rw [FiniteMassSubmoduleSystem.matrixEqRange]; exact w.W.mass
  have hAlgebraMapLeT : 0 ≤ w.algebraMapInProof := le_trans (by positivity) (PairMemDomUpperData.cardLeAlgebraMap w)
  have hδ : (0 : ℝ) < e / 4 := by positivity
  have inlInr : 0 < N := by linarith
  have hA0Impl : (0 : ℝ) ≤ 7 * N ^ 2 / e := by positivity
  set a : ℝ≥0 := ⟨7 * N ^ 2 / e, hA0Impl⟩
  have haR : (a : ℝ) = 7 * N ^ 2 / e := rfl
  have ha0 : (0 : ℝ≥0) < a := by
    rw [← NNReal.coe_pos, haR]; positivity
  set u := (z.discretize (e / 4) 0 hδ).truncate a
  obtain ⟨hfin, hD⟩ := w.algebraMapInProof_5.filterLocal x (e / 4) 0 hδ a hx
  have h1 : dist u (z.truncate a) ≤ e / 4 := by
    have hl := (L2Filtration.lipschitzWithGtLam a).dist_le_mul (z.discretize (e / 4) 0 hδ) z
    have hr := L2Filtration.distLeMul hδ (θ := 0) z
    rw [hm, Real.sqrt_one, mul_one] at hr
    simp only [NNReal.coe_one, one_mul] at hl
    calc dist u (z.truncate a) ≤ dist (z.discretize (e / 4) 0 hδ) z := hl
      _ = dist z (z.discretize (e / 4) 0 hδ) := dist_comm _ _
      _ ≤ e / 4 := hr
  have h2 : dist z (z.truncate a) ≤ 4 * e / 7 := by
    have hc := (lawGaussianReal (W := w.W) hx).distIdentity_15 hn ha0 (k := 2) (by norm_num)
    have hvImpl : (a : ℝ) ^ 2 * (2 * (2 : ℕ) * N ^ 2 / (a : ℝ) ^ 2) ^ 2 = (4 * e / 7) ^ 2 := by
      rw [haR]; field_simp; ring
    rw [hvImpl] at hc
    nlinarith [dist_nonneg (x := z) (y := z.truncate a)]
  have hdu : dist u z ≤ e / 4 + 4 * e / 7 := by
    calc dist u z ≤ dist u (z.truncate a) + dist (z.truncate a) z := dist_triangle _ _ _
      _ ≤ e / 4 + 4 * e / 7 := by rw [dist_comm (z.truncate a) z]; linarith
  obtain ⟨hc1, hc2Impl⟩ := distBound_2 hm u hz0Impl
  have hExpIdentity_2 : e ≤ 3 * N ^ 2 / e := by
    rw [le_div_iff₀ he]; nlinarith
  refine ⟨u.shiftByNegFirstMoment, (Ext.IsRat.isMaximalIffAlgebraMap hfin (stepCondition_2 a _)).mono ?_ ?_, ?_⟩
  · rw [haR]
    have : |u.firstMoment| ≤ e := by linarith
    have h10Impl : 7 * N ^ 2 / e + 3 * N ^ 2 / e = 10 * N ^ 2 / e := by ring
    linarith
  · have : radius z + e / 4 ≤ N + 1 := by linarith
    exact le_trans hD (mul_le_mul_of_nonneg_left this hAlgebraMapLeT)
  · linarith

theorem algebraMapInProof_9 {Γ : Type} {Z : MixedSampleSpace → Γ} (hZImpl : Loc Z) {N e : ℝ} (hN : 1 ≤ N) (he : 0 < e) (he1 : e ≤ 1)
    (hH : H Z ≤ N ^ 2) : w.IsHomogeneousSubalgebraCondition (entropyFiltration w.W Z) (10 * N ^ 2 / e) (w.algebraMapInProof * (N + 1)) e := by
  have hn : radius (entropyFiltration w.W Z) ≤ N := by
    have h2 := radius_sq_entropyFiltration_eq_entropy (W := w.W) hZImpl
    have h0 := valueNonneg (entropyFiltration w.W Z)
    nlinarith
  exact algebraMapInProof_25 w (setoidKer hZImpl) hN he he1 hn

theorem algebraMapInProof_14 (B : FamElimInrDepNilData) {N e : ℝ} (hN : 1 ≤ N) (he : 0 < e) (he1 : e ≤ 1)
    (hn : radius (B.existsCharZeroIsAlgClosed w.W) ≤ N) :
    w.IsHomogeneousSubalgebraCondition (B.existsCharZeroIsAlgClosed w.W) (10 * N ^ 2 / e) (w.algebraMapInProof * (N + 1)) e := by
  have hneg : B.existsCharZeroIsAlgClosed w.W = B.g • w.W.F (PartitionPath.negativeStep ⊤ B.I) := rfl
  have hg : radius (B.g • w.W.F (PartitionPath.negativeStep ⊤ B.I)) = radius (w.W.F (PartitionPath.negativeStep ⊤ B.I)) := by
    have h := _root_.dist_smul B.g (w.W.F (PartitionPath.negativeStep ⊤ B.I)) (0 : w.W.M.F)
    rw [valueEqZero_4] at h
    exact h
  have hn' : radius (w.W.F (PartitionPath.negativeStep ⊤ B.I)) ≤ N := by rw [← hg, ← hneg]; exact hn
  rw [hneg]
  exact PairMemDomUpperData.IsHomogeneousSubalgebraCondition.g w (algebraMapInProof_25 w (submoduleCondition B.I) hN he he1 hn') B.g

theorem resIdentity_21 (p : valuationSubringInProof L) {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, MixedSampleSpace → Γ j} (hZImpl : MutuallyIndependent Z)
    (hL : ∀ j, Loc (Z j)) (t : ι → ℝ≥0) : w.resInProof p (normLeBoundedContinuousFunction w.W Z t) = normLeBoundedContinuousFunction (w.A.res p.1.P) Z t := by
  classical
  set W := w.W
  set ζ := normLeBoundedContinuousFunction W Z t
  set μ := normLeBoundedContinuousFunction (w.A.res p.1.P) Z t
  have hKL : ∃ α : L, α ≠ 0 ∧ α ≠ 1 := ⟨2, two_ne_zero, by norm_num⟩
  have hKP : ∃ α : AlgebraicClosureZMod p.1.P, α ≠ 0 ∧ α ≠ 1 := by
    obtain ⟨α, hα⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (AlgebraicClosureZMod p.1.P))
    exact ⟨α, fun h => hα (by simp [h]), fun h => hα (by simp [h])⟩
  have logHeightInProof_10 : ∀ j, w.resInProof p (entropyFiltration W (Z j)) = entropyFiltration (w.A.res p.1.P) (Z j) := fun j =>
    SubmoduleMaskElimMaskData.resIdentity_8 w.toSubmoduleMaskElimMaskData p _ (setoidKer (hL j))
  have hnr : ∀ y : W.M.F, radius (w.resInProof p y) = radius y := fun y => (SubmoduleMaskElimMaskData.resIdentity_2 w.toSubmoduleMaskElimMaskData p y).2
  have hζ : radius ζ ^ 2 = ∑ j, (t j : ℝ) * t j * H (Z j) := by
    rw [← matrixEqPow]; exact matrixEqAdd W hKL hZImpl hL t t
  have hμ : radius μ ^ 2 = ∑ j, (t j : ℝ) * t j * H (Z j) := by
    rw [← matrixEqPow]; exact matrixEqAdd (w.A.res p.1.P) hKP hZImpl hL t t
  have hj : ∀ j, conePairing ζ (entropyFiltration W (Z j)) = t j * H (Z j) := by
    intro j
    have h := matrixEqAdd W hKL hZImpl hL t (Pi.single j 1)
    rw [singleIdentity_17, one_smul] at h
    rw [h, Finset.sum_eq_single j]
    · simp
    · intro i _ hi; simp [hi]
    · simp
  have hip : ∑ j, (t j : ℝ) * t j * H (Z j) ≤ conePairing (w.resInProof p ζ) μ := by
    calc ∑ j, (t j : ℝ) * t j * H (Z j) = ∑ j, (t j : ℝ) * conePairing ζ (entropyFiltration W (Z j)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hj]; ring
      _ ≤ ∑ j, (t j : ℝ) * conePairing (w.resInProof p ζ) (w.resInProof p (entropyFiltration W (Z j))) :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (DepSubalgebraEndDegreeDepData.matrixBound_4 (w.res p) _ _) (t j).coe_nonneg
      _ = ∑ j, conePairing (w.resInProof p ζ) (t j • entropyFiltration (w.A.res p.1.P) (Z j)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [logHeightInProof_10 j, matrixIdentity_2]
      _ ≤ conePairing (w.resInProof p ζ) μ := matrixBound_2 _ _ _
  have hd : dist (w.resInProof p ζ) μ ^ 2 ≤ 0 := by
    rw [RadialMetricAction.integrableOnEqIoi, hnr, hζ, hμ]; linarith
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := w.resInProof p ζ) (y := μ)])

end ZeroFreeHalfPlane.Field.QuantitativeImpl
