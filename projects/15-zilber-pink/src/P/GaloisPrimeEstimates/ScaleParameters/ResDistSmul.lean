module
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.NormLeBoundedContinuousFunction
public import P.GaloisPrimeEstimates.ScaleParameters.DistHS
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.ExactModel
import P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction

variable (w : PairMemDomUpperData)

theorem PairMemDomUpperData.IsHomogeneousSubalgebraCondition.smul {x : w.A.M.F} {R B e : ℝ} (h : w.IsHomogeneousSubalgebraCondition x R B e) (c : ℝ≥0) :
    w.IsHomogeneousSubalgebraCondition (c • x) (c * R) (c * B) (c * e) := by
  obtain ⟨y, hy, hd⟩ := h
  refine ⟨c • y, hy.smul w.bGt c, ?_⟩
  rw [RadialMetricAction.distIdentity]
  exact mul_le_mul_of_nonneg_left hd c.coe_nonneg

theorem PairMemDomUpperData.IsHomogeneousSubalgebraCondition.g {x : w.A.M.F} {R B e : ℝ} (h : w.IsHomogeneousSubalgebraCondition x R B e) (g : mixedRenamingGroup) : w.IsHomogeneousSubalgebraCondition (g • x) R B e := by
  obtain ⟨y, hy, hd⟩ := h
  exact ⟨g • y, hy.g w.bGt g, by rw [_root_.dist_smul]; exact hd⟩

theorem algebraMapInProof_25 {x : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) {N e : ℝ} (hN : 1 ≤ N) (he : 0 < e) (he1 : e ≤ 1)
    (hn : radius (w.A.F x) ≤ N) : w.IsHomogeneousSubalgebraCondition (w.A.F x) (10 * N ^ 2 / e) (2000 * (N + 1)) e := by
  set z := w.A.F x
  have hz0Impl : z.firstMoment = 0 := (w.A.toGaussianGeometry.normIdentity hx).1
  have hm : totalRank (w.A.M.Sub Unit) = 1 := subEqOne w.A
  have hδ : (0 : ℝ) < e / 4 := by positivity
  have inlInr : 0 < N := by linarith
  have hA0Impl : (0 : ℝ) ≤ 7 * N ^ 2 / e := by positivity
  set a : ℝ≥0 := ⟨7 * N ^ 2 / e, hA0Impl⟩
  have haR : (a : ℝ) = 7 * N ^ 2 / e := rfl
  have ha0 : (0 : ℝ≥0) < a := by
    rw [← NNReal.coe_pos, haR]; positivity
  set u := (z.discretize (e / 4) 0 hδ).truncate a
  obtain ⟨hfin, hD⟩ := w.bGt.filterLocal x (e / 4) 0 hδ a hx
  have h1 : dist u (z.truncate a) ≤ e / 4 := by
    have hl := (L2Filtration.lipschitzWithGtLam a).dist_le_mul (z.discretize (e / 4) 0 hδ) z
    have hr := L2Filtration.distLeMul hδ (θ := 0) z
    rw [hm, Real.sqrt_one, mul_one] at hr
    simp only [NNReal.coe_one, one_mul] at hl
    calc dist u (z.truncate a) ≤ dist (z.discretize (e / 4) 0 hδ) z := hl
      _ = dist z (z.discretize (e / 4) 0 hδ) := dist_comm _ _
      _ ≤ e / 4 := hr
  have h2 : dist z (z.truncate a) ≤ 4 * e / 7 := by
    have hc := (lawGaussianReal (W := w.A.toGaussianGeometry) hx).distIdentity_15 hn ha0 (k := 2) (by norm_num)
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
  refine ⟨u.shiftByNegFirstMoment, (IsRat.isMaximalIffAlgebraMap w.bGt hfin (stepCondition_2 a _)).mono ?_ ?_, ?_⟩
  · rw [haR]
    have : |u.firstMoment| ≤ e := by linarith
    have h10Impl : 7 * N ^ 2 / e + 3 * N ^ 2 / e = 10 * N ^ 2 / e := by ring
    linarith
  · have : radius z + e / 4 ≤ N + 1 := by linarith
    nlinarith
  · linarith

theorem algebraMapInProof_9 {Γ : Type} {Z : MixedSampleSpace → Γ} (hZImpl : Loc Z) {N e : ℝ} (hN : 1 ≤ N) (he : 0 < e) (he1 : e ≤ 1)
    (hH : H Z ≤ N ^ 2) : w.IsHomogeneousSubalgebraCondition (entropyFiltration w.A.toGaussianGeometry Z) (10 * N ^ 2 / e) (2000 * (N + 1)) e := by
  have hn : radius (entropyFiltration w.A.toGaussianGeometry Z) ≤ N := by
    have h2 := radius_sq_entropyFiltration_eq_entropy (W := w.A.toGaussianGeometry) hZImpl
    have h0 := valueNonneg (entropyFiltration w.A.toGaussianGeometry Z)
    nlinarith
  exact algebraMapInProof_25 w (setoidKer hZImpl) hN he he1 hn

theorem algebraMapInProof_14 (B : FamElimInrDepNilData) {N e : ℝ} (hN : 1 ≤ N) (he : 0 < e) (he1 : e ≤ 1)
    (hn : radius (B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) ≤ N) :
    w.IsHomogeneousSubalgebraCondition (B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) (10 * N ^ 2 / e) (2000 * (N + 1)) e := by
  have hneg : B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry = B.g • w.A.F (PartitionPath.negativeStep ⊤ B.I) := rfl
  have hg : radius (B.g • w.A.F (PartitionPath.negativeStep ⊤ B.I)) = radius (w.A.F (PartitionPath.negativeStep ⊤ B.I)) := by
    have h := _root_.dist_smul B.g (w.A.F (PartitionPath.negativeStep ⊤ B.I)) (0 : w.A.M.F)
    rw [valueEqZero_4] at h
    exact h
  have hn' : radius (w.A.F (PartitionPath.negativeStep ⊤ B.I)) ≤ N := by rw [← hg, ← hneg]; exact hn
  rw [hneg]
  exact PairMemDomUpperData.IsHomogeneousSubalgebraCondition.g w (algebraMapInProof_25 w (submoduleCondition B.I) hN he he1 hn') B.g

theorem resIdentity_25 (P : Nat.Primes) {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, MixedSampleSpace → Γ j} (hZImpl : MutuallyIndependent Z)
    (hL : ∀ j, Loc (Z j)) (t : ι → ℝ≥0) : w.A.reduceFiltration P (normLeBoundedContinuousFunction w.A.toGaussianGeometry Z t) = normLeBoundedContinuousFunction (w.A.res P) Z t := by
  classical
  set W := w.A.toGaussianGeometry
  set ζ := normLeBoundedContinuousFunction W Z t
  set μ := normLeBoundedContinuousFunction (w.A.res P) Z t
  have hKQ : ∃ α : ℚ, α ≠ 0 ∧ α ≠ 1 := ⟨2, by norm_num, by norm_num⟩
  have hKP : ∃ α : AlgebraicClosureZMod P, α ≠ 0 ∧ α ≠ 1 := by
    obtain ⟨α, hα⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (AlgebraicClosureZMod P))
    exact ⟨α, fun h => hα (by simp [h]), fun h => hα (by simp [h])⟩
  have hζ : radius ζ ^ 2 = ∑ j, (t j : ℝ) * t j * H (Z j) := by
    rw [← matrixEqPow]; exact matrixEqAdd W hKQ hZImpl hL t t
  have hμ : radius μ ^ 2 = ∑ j, (t j : ℝ) * t j * H (Z j) := by
    rw [← matrixEqPow]; exact matrixEqAdd (w.A.res P) hKP hZImpl hL t t
  have hj : ∀ j, conePairing ζ (entropyFiltration W (Z j)) = t j * H (Z j) := by
    intro j
    have h := matrixEqAdd W hKQ hZImpl hL t (Pi.single j 1)
    rw [singleIdentity_17, one_smul] at h
    rw [h, Finset.sum_eq_single j]
    · simp
    · intro i _ hi; simp [hi]
    · simp
  have hip : ∑ j, (t j : ℝ) * t j * H (Z j) ≤ conePairing (w.A.reduceFiltration P ζ) μ := by
    calc ∑ j, (t j : ℝ) * t j * H (Z j) = ∑ j, (t j : ℝ) * conePairing ζ (entropyFiltration W (Z j)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hj]; ring
      _ ≤ ∑ j, (t j : ℝ) * conePairing (w.A.reduceFiltration P ζ) (w.A.reduceFiltration P (entropyFiltration W (Z j))) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ArithmeticGaussianGeometry.matrixBound_4 P _ _) (t j).coe_nonneg
      _ = ∑ j, conePairing (w.A.reduceFiltration P ζ) (t j • entropyFiltration (w.A.res P) (Z j)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [resIdentity_4 P (hL j), matrixIdentity_2]
      _ ≤ conePairing (w.A.reduceFiltration P ζ) μ := matrixBound_2 _ _ _
  have hd : dist (w.A.reduceFiltration P ζ) μ ^ 2 ≤ 0 := by
    rw [RadialMetricAction.integrableOnEqIoi, ArithmeticGaussianGeometry.resIdentity_3, hζ, hμ]; linarith
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := w.A.reduceFiltration P ζ) (y := μ)])

end ZeroFreeHalfPlane
