module

public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.Const
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegralFinsetSumMeasureBotUnique

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits.TransIsBigOCeilLtAddOneTheory
open RadialMetricAction

section Lattice
variable {L : Type*} [CompleteRankLattice L]

private theorem natAbsBound_10 (x : L2Filtration L) {a b : ℝ≥0} {δ : ℝ} (h₁ : a - b ≤ δ) (h₂ : b - a ≤ δ) :
    x.truncate a ≤ (x.truncate b).shift δ := by
  intro c
  simp only [L2Filtration.natAbsEqStep, L2Filtration.stepIdentity]
  split_ifs <;> first
    | exact le_top | exact bot_le | (exfalso; linarith) | exact x.anti (by linarith)

theorem distLeSub (hm : totalRank L = 1) (x : L2Filtration L) (a b : ℝ≥0) :
    dist (x.truncate a) (x.truncate b) ≤ |(a : ℝ) - b| := by
  have e : (b : ℝ) - a ≤ |(a : ℝ) - b| := by rw [abs_sub_comm]; exact le_abs_self _
  have h := L2Filtration.distLeMul_4 (abs_nonneg _) (natAbsBound_10 x (le_abs_self _) e)
    (natAbsBound_10 x e (le_abs_self _))
  rwa [hm, Real.sqrt_one, mul_one] at h

theorem existsFilter_2 (a : ℝ≥0) : (0 : L2Filtration L).truncate a = 0 :=
  (L2Filtration.antiInProof.mono a.coe_nonneg).lamIdentity_2

theorem distIdentity_7 (hm : totalRank L = 1) (x : L2Filtration L) : dist x x.shiftByNegFirstMoment = |x.firstMoment| := by
  rw [dist_comm, L2Filtration.shiftByNegFirstMoment, L2Filtration.distIdentity_14 hm, abs_neg]

theorem subZeroLattice (hm : totalRank L = 1) {x : L2Filtration L} {r : ℝ} (h : x.LowStepFtopData r) (hr : 0 ≤ r) :
    |x.firstMoment| ≤ r := by
  have h₁ := L2Filtration.subLeDist_2 hm x 0
  rw [L2Filtration.valueEqZero_6, sub_zero] at h₁
  exact h₁.trans (h.filterLeB hr hm.le)

private theorem inlBoundEqStep_2 (x : L2Filtration L) (θ a : ℝ) :
    ((x.discretize 1 θ one_pos).shift (-θ)).step a = x.step (θ + ⌈a⌉) := by
  simp only [L2Filtration.natAbsEqStep, L2Filtration.inlBoundEqStep, sub_neg_eq_add, add_sub_cancel_right, div_one,
    one_mul]

end Lattice

section OnePointZModCondition
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {y : M.F} {ρ : ℕ}

theorem lowCeilLe (h : BinaryForms.IsIntegerStepWithin y ρ) (n : ℕ) : BinaryForms.IsIntegerStepWithin (y.truncate n) n := by
  refine BinaryForms.IsIntegerStepWithin.lowLeRfl (fun a => ?_) (by simpa using L2Filtration.lowIteEqLeft y n)
  have key : ∀ k : ℤ, a ≤ k ↔ (⌈a⌉ : ℝ) ≤ k := fun k => by rw [Int.cast_le, Int.ceil_le]
  have k₁ := key (-n)
  have k₂ := key n
  push_cast at k₁ k₂
  simp only [L2Filtration.stepIdentity, NNReal.coe_natCast, k₁, k₂, h.1 a]

theorem lamIdentity_2 (h : BinaryForms.IsIntegerStepWithin y ρ) : y.truncate ρ = y :=
  L2Filtration.LowStepFtopData.lamIdentity_2 (by rw [NNReal.coe_natCast]; exact h.existsComputableEffectiveCase)

theorem inlBoundOnePos {r : ℝ} (h : y.LowStepFtopData r) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) :
    BinaryForms.IsIntegerStepWithin ((y.discretize 1 θ one_pos).shift (-θ)) (⌈r⌉₊ + 1) := by
  have cN : ∀ n : ℕ, ⌈-(n : ℝ)⌉ = -(n : ℤ) ∧ ⌈(n : ℝ) + 1⌉ = (n : ℤ) + 1 := fun n =>
    ⟨by rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith,
      by rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith⟩
  have hr := Nat.le_ceil r
  obtain ⟨h₀, h₁⟩ := hθ
  refine ⟨fun a => by rw [inlBoundEqStep_2, inlBoundEqStep_2, Int.ceil_intCast], ?_, ?_⟩
  · rw [inlBoundEqStep_2, (cN _).1]
    exact h.low _ (by push_cast; linarith)
  · rw [inlBoundEqStep_2, (cN _).2]
    exact h.high _ (by push_cast; linarith)

theorem mapTopMapBot {A : GaussianGeometry K} {y : A.M.F} (h : BinaryForms.IsIntegerStepWithin y ρ) (g : renamingGroup MixedAlphabetIndex) :
    BinaryForms.IsIntegerStepWithin (A.actFiltration g y) ρ := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [GaussianGeometry.stepEqAct, GaussianGeometry.stepEqAct, h.1 a]
  · rw [GaussianGeometry.stepEqAct, h.2.1]; simp
  · rw [GaussianGeometry.stepEqAct, h.2.2]; simp
end OnePointZModCondition

section HyperbolicUniformPointsCondition
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {y z : A.M.F}

theorem matrixIdentity_7 (A : ArithmeticGaussianGeometry) : totalRank (A.M.Sub Unit) = 1 := A.mass

theorem natAbsIdentity_5 (y : A.M.F) (c : ℝ) : d.D (y.shift c) = d.D y := by
  unfold ArakelovDegree.D
  exact congrArg Neg.neg (integral_sub_right_eq_self (fun b => d.deg (y.step b)) c)

theorem existsAlgebraMapRange (xEqZero : A.IsFiniteStepGenerated y) (t : ℝ≥0) : ∃ y', A.IsFiniteStepGenerated y' ∧ d.D y' ≤ t * d.D y ∧
    dist y' (t • y) ≤ 2 ∧ ∀ ρ, BinaryForms.IsIntegerStepWithin y ρ → BinaryForms.IsIntegerStepWithin y' (⌈(t : ℝ) * ρ⌉₊ + 1) := by
  obtain ⟨θ, hθ, hD⟩ := d.mulIdentity_24 (xEqZero.smul t) one_pos
  refine ⟨_, ((xEqZero.smul t).inlBound θ one_pos).natAbsInProof (-θ), ?_, ?_,
    fun ρ h => inlBoundOnePos (h.existsComputableEffectiveCase.smul t) hθ⟩
  · rw [natAbsIdentity_5, ← d.natAbsEqMul_2 t 0 y, L2Filtration.natAbsEqX]; exact hD
  refine (L2Filtration.distLeMul_4 (by norm_num : (0 : ℝ) ≤ 2) (fun a => ?_) fun a => ?_).trans
    (by simp [matrixIdentity_7 A])
  · rw [inlBoundEqStep_2, L2Filtration.natAbsEqStep]; exact L2Filtration.anti _ (by linarith [Int.le_ceil a, hθ.1])
  · rw [L2Filtration.natAbsEqStep, inlBoundEqStep_2]
    exact L2Filtration.anti _ (by linarith [Int.ceil_lt_add_one (a - 2), hθ.2])

theorem distBound_29 {ρ : ℕ} (xEqZero : A.IsFiniteStepGenerated y) (hy : BinaryForms.IsIntegerStepWithin y ρ) (a : ℝ≥0) :
    ∃ y', A.IsFiniteStepGenerated y' ∧ d.D y' ≤ d.D y ∧ dist y' (y.truncate a).shiftByNegFirstMoment ≤ 2 ∧
      BinaryForms.IsIntegerStepWithin y' ⌈2 * (a : ℝ)⌉₊ := by
  have hm := matrixIdentity_7 A
  set n := ⌊(a : ℝ)⌋₊
  have hn₁ : (n : ℝ) ≤ a := Nat.floor_le a.coe_nonneg
  have hN : 2 * (a : ℝ) ≤ ⌈2 * (a : ℝ)⌉₊ := Nat.le_ceil _
  have hc := lowCeilLe hy n
  obtain ⟨m₁, m₂⟩ := abs_le.1 (subZeroLattice hm hc.existsComputableEffectiveCase n.cast_nonneg)
  set k := ⌊(y.truncate n).firstMoment⌋
  have hk₁ := Int.floor_le (y.truncate n).firstMoment
  have hk₂ := Int.lt_floor_add_one (y.truncate n).firstMoment
  have hk₃ : -(n : ℤ) ≤ k := Int.le_floor.2 (by push_cast; linarith)
  have hk₄ : -(n : ℝ) ≤ k := by exact_mod_cast hk₃
  refine ⟨(y.truncate n).shift (-k), (xEqZero.inlConditionLeDist n).natAbsInProof _, ?_, ?_, ?_⟩
  · rw [natAbsIdentity_5]; exact d.negLeNegIntegralMonoLe xEqZero n
  · have h₁ : dist ((y.truncate n).shift (-k)) (y.truncate n).shiftByNegFirstMoment ≤ 1 := by
      rw [← L2Filtration.natAbsIdentity_6 hm _ (-k), distIdentity_7 hm, L2Filtration.natAbsEqAdd, hm, abs_le]
      constructor <;> linarith
    have h₂ := (L2Filtration.distBound_2 hm _ _).trans (distLeSub hm y n a)
    rw [NNReal.coe_natCast, abs_sub_comm, abs_of_nonneg (by linarith)] at h₂
    linarith [dist_triangle ((y.truncate n).shift (-k)) (y.truncate n).shiftByNegFirstMoment (y.truncate a).shiftByNegFirstMoment,
      Nat.lt_floor_add_one (a : ℝ)]
  refine BinaryForms.IsIntegerStepWithin.lowLeRfl (fun b => ?_) ⟨fun b hb => ?_, fun b hb => ?_⟩ <;>
    simp only [L2Filtration.natAbsEqStep, sub_neg_eq_add]
  · rw [hc.1, hc.1 (_ + _), Int.ceil_add_intCast, ← Int.cast_add, Int.ceil_intCast]
  · exact hc.existsComputableEffectiveCase.low _ (by linarith)
  · exact hc.existsComputableEffectiveCase.high _ (by linarith)

theorem logBound_70 {C : ℝ} (hC : 0 ≤ C) (box : d.LogPrimesLogCondition C) {r : ℕ} (hr : 1 ≤ r) (xEqZero : A.IsFiniteStepGenerated y)
    (subringInProof_8 : A.IsFiniteStepGenerated z) (hy : BinaryForms.IsIntegerStepWithin y r) (hz : BinaryForms.IsIntegerStepWithin z r) :
    d.D (y ⊞₂ z) ≤ d.D y + d.D z + 2 * C * (r : ℝ) ^ 2 := by
  have hb := box y z 1 r one_pos (by exact_mod_cast hr) xEqZero subringInProof_8 (supportMonomialIff.2 hy)
    (supportMonomialIff.2 hz)
  have hs : 0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.scalarColumnImage ℓ y z := tsum_nonneg fun ℓ =>
    mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) (ArithmeticGaussianGeometry.scalarColumnImageNonneg ℓ y z)
  have hl := Real.log_le_sub_one_of_pos (by exact_mod_cast (by omega : 0 < 2 * r) : (0 : ℝ) < 2 * r)
  unfold ArakelovDegree.primesLog at hb
  rw [div_one] at hb
  nlinarith [mul_le_mul_of_nonneg_left hl (mul_nonneg hC r.cast_nonneg),
    mul_nonneg hC r.cast_nonneg]
end HyperbolicUniformPointsCondition

end ArithmeticProofFramework.Ultralimits.TransIsBigOCeilLtAddOneTheory
