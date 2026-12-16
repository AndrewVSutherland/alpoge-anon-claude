module
public import P.GaloisPrimeEstimates.ScaleParameters.DistHS
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.DivRightStep

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction

theorem unfoldTopUnique {L : Type} [CompleteRankLattice L] {y : L2Filtration L} {δ R S : ℝ} (h : StepLogCondition y δ R) (hRS : R ≤ S) :
    StepLogCondition y δ S := by
  unfold StepLogCondition at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, top_unique ?_, fun a ha => h3 a (lt_of_le_of_lt hRS ha)⟩
  rw [← h2]
  exact y.anti (neg_le_neg hRS)

theorem unfoldKey {L : Type} [CompleteRankLattice L] {δ : ℝ} (hδ : 0 < δ) : StepLogCondition (0 : L2Filtration L) δ 0 := by
  unfold StepLogCondition
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · have key : a ≤ 0 ↔ δ * ⌈a / δ⌉ ≤ 0 := by
      constructor
      · intro ha
        have : ⌈a / δ⌉ ≤ 0 := Int.ceil_le.2 (by simpa using div_nonpos_of_nonpos_of_nonneg ha hδ.le)
        exact mul_nonpos_of_nonneg_of_nonpos hδ.le (by exact_mod_cast this)
      · intro h
        have h' : (⌈a / δ⌉ : ℝ) ≤ 0 := by
          by_contra hc
          push_neg at hc
          linarith [mul_pos hδ hc]
        have : a / δ ≤ 0 := le_trans (Int.le_ceil _) h'
        by_contra ha
        push_neg at ha
        linarith [div_pos ha hδ]
    rw [L2Filtration.stepEqBot, L2Filtration.stepEqBot]
    by_cases ha : a ≤ 0
    · rw [if_pos ha, if_pos (key.1 ha)]
    · rw [if_neg ha, if_neg (fun h => ha (key.2 h))]
  · rw [L2Filtration.stepEqBot, if_pos (by norm_num)]
  · rw [L2Filtration.stepEqBot, if_neg (not_le.2 ha)]

variable (w : PairMemDomUpperData)

theorem PairMemDomUpperData.heightLeDist {x : w.A.M.F} {R B e δ : ℝ} (hx : w.IsHomogeneousSubalgebraCondition x R B e) (hδ : 0 < δ) :
    ∃ y : w.A.M.F, w.A.IsFiniteStepGenerated y ∧ StepLogCondition y δ (R + 2 * δ) ∧ w.d.D y ≤ B ∧ dist y x ≤ e + 2 * δ ∧
      |y.firstMoment| ≤ 2 * δ := by
  obtain ⟨y₀, hy₀, hd⟩ := hx
  obtain ⟨y, hf, hm, hD, hdy, spanUniv_33⟩ := hy₀.inlBound w.bGt hδ le_rfl
  refine ⟨y, hf, ?_, hD, ?_, spanUniv_33⟩
  · obtain ⟨h1, h2, h3⟩ := hm
    unfold StepLogCondition
    exact ⟨h1, h2, h3⟩
  · calc dist y x ≤ dist y y₀ + dist y₀ x := dist_triangle _ _ _
      _ ≤ 2 * δ + e := add_le_add hdy hd
      _ = e + 2 * δ := by ring

theorem PairMemDomUpperData.logBound_41 {y z : w.A.M.F} {δ S : ℝ} (hδ : 0 < δ) (hS : δ ≤ S) (xEqZero : w.A.IsFiniteStepGenerated y)
    (subringInProof_8 : w.A.IsFiniteStepGenerated z) (hy : StepLogCondition y δ S) (hz : StepLogCondition z δ S) :
    w.d.D (y ⊞₂ z) ≤ w.d.D y + w.d.D z + 2000 * S * Real.log (2 * S / δ) ∧
      (∀ s : Finset Nat.Primes, ∑ P ∈ s, w.A.scalarColumnImage P y z * Real.log P ≤
        w.d.D y + w.d.D z + 2000 * S * Real.log (2 * S / δ)) ∧
      ∀ P, dist (w.A.reduceFiltration P (y ⊞₂ z)) (w.A.reduceFiltration P y ⊞₂ w.A.reduceFiltration P z) ^ 2 ≤ 8 * S * w.A.scalarColumnImage P y z := by
  refine ⟨?_, ?_, fun P => (ArakelovDegree.distLeScalarColumnImage w.d hδ xEqZero subringInProof_8 hy hz P).1⟩
  · have h := ArakelovDegree.logBound_30 w.d (ArithmeticGaussianGeometry.CharZeroInjectiveCondition.triv w.A) w.bGt.box hδ hS xEqZero subringInProof_8 hy hz
    simpa only [ArakelovDegree.trivIdentity] using h
  · intro s
    have prodMulDistribHprod := w.bGt.box y z δ S hδ hS xEqZero subringInProof_8 hy hz
    have hsum := ArakelovDegree.summableGtLog_2 w.d hδ xEqZero subringInProof_8 hy hz
    have hD := ArakelovDegree.valueNonneg_4 w.d (xEqZero.box subringInProof_8)
    have differentiableOnEqExp : ∀ P : Nat.Primes, 0 ≤ Real.log P := fun P =>
      Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
    have h1 : ∑ P ∈ s, Real.log P * w.A.scalarColumnImage P y z ≤ ∑' P : Nat.Primes, Real.log P * w.A.scalarColumnImage P y z :=
      hsum.sum_le_tsum s (fun P _ => mul_nonneg (differentiableOnEqExp P) (ArithmeticGaussianGeometry.scalarColumnImageNonneg P y z))
    have h2 : ∑ P ∈ s, w.A.scalarColumnImage P y z * Real.log P = ∑ P ∈ s, Real.log P * w.A.scalarColumnImage P y z :=
      Finset.sum_congr rfl fun P _ => mul_comm _ _
    unfold ArakelovDegree.primesLog at prodMulDistribHprod
    linarith

end ZeroFreeHalfPlane
