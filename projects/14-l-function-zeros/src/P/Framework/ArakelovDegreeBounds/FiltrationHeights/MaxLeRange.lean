module

public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace CastRingHomSeparableCondition

section Lattice
variable {L : Type} [CompleteRankLattice L] {δ : ℝ}

def inlBoundNatAbs_2 (hδ : 0 < δ) (w : L2Filtration L) : L2Filtration L := ((1 / 2 : ℝ≥0) • w).discretize δ 0 hδ
def natAbsInlBound_2 (hδ : 0 < δ) (w : L2Filtration L) : L2Filtration L :=
  (((1 / 2 : ℝ≥0) • w).shift (δ / 2)).discretize δ 0 hδ

theorem stepIdentity_65 (hδ : 0 < δ) (w : L2Filtration L) (a : ℝ) :
    (inlBoundNatAbs_2 hδ w).step a = w.step ((2 * ⌈a / δ⌉ : ℤ) * δ) := by
  rw [inlBoundNatAbs_2, L2Filtration.inlBoundEqStep, L2Filtration.stepBoundInProof (by norm_num)]
  simp only [sub_zero, zero_add]
  push_cast
  ring_nf
theorem stepIdentity_77 (hδ : 0 < δ) (w : L2Filtration L) (a : ℝ) :
    (natAbsInlBound_2 hδ w).step a = w.step ((2 * ⌈a / δ⌉ - 1 : ℤ) * δ) := by
  rw [natAbsInlBound_2, L2Filtration.inlBoundEqStep, L2Filtration.natAbsEqStep, L2Filtration.stepBoundInProof (by norm_num)]
  simp only [sub_zero, zero_add]
  push_cast
  ring_nf
theorem mulEqI (hδ : 0 < δ) (i : ℤ) : ⌈(i * δ) / δ⌉ = i := by
  rw [mul_div_cancel_right₀ _ hδ.ne', Int.ceil_intCast]
theorem mulCommEqTopIff (hδ : 0 < δ) {r : ℕ} {w y : L2Filtration L} (hw : StepLogCondition w δ (r * δ + r * δ))
    {j : ℤ} (h₀ : 0 ≤ j) (h₁ : j ≤ 1) (hy : ∀ a, y.step a = w.step ((2 * ⌈a / δ⌉ - j : ℤ) * δ)) :
    StepLogCondition y δ (r * δ) := by
  have j₀ : (0 : ℝ) ≤ j := by exact_mod_cast h₀
  have j₁ : (j : ℝ) ≤ 1 := by exact_mod_cast h₁
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [hy, hy, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  · rw [hy, neg_div, mul_div_cancel_right₀ _ hδ.ne', Int.ceil_neg, Int.floor_natCast]
    refine top_le_iff.1 (hw.2.1.ge.trans (w.anti ?_))
    push_cast
    nlinarith
  · rw [hy]
    have hc : (r : ℤ) + 1 ≤ ⌈a / δ⌉ := Int.lt_ceil.2 (by push_cast; rwa [lt_div_iff₀ hδ])
    have hc' : (r : ℝ) + 1 ≤ (⌈a / δ⌉ : ℝ) := by exact_mod_cast hc
    refine hw.2.2 _ ?_
    push_cast
    nlinarith
theorem leRflZeroLeOne (hδ : 0 < δ) {r : ℕ} {w : L2Filtration L} (hw : StepLogCondition w δ (r * δ + r * δ)) :
    StepLogCondition (inlBoundNatAbs_2 hδ w) δ (r * δ) :=
  mulCommEqTopIff hδ hw (j := 0) le_rfl zero_le_one fun a => by rw [stepIdentity_65, sub_zero]
theorem zeroLeOneLeRfl_2 (hδ : 0 < δ) {r : ℕ} {w : L2Filtration L} (hw : StepLogCondition w δ (r * δ + r * δ)) :
    StepLogCondition (natAbsInlBound_2 hδ w) δ (r * δ) :=
  mulCommEqTopIff hδ hw (j := 1) zero_le_one le_rfl (stepIdentity_77 hδ w)
theorem iocIdentity_12 (f : ℤ → ℝ) (r : ℕ) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, f (2 * i) + ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, f (2 * i - 1) =
      ∑ i ∈ Finset.Ioc (-((2 * r : ℕ) : ℤ)) (2 * r : ℕ), f i := by
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun i : ℤ => Even i) f]
  congr 1
  · refine Finset.sum_nbij' (2 * ·) (· / 2) ?_ ?_ ?_ ?_ ?_ <;> intro i hi <;>
      simp_all [Int.even_iff] <;> omega
  · refine Finset.sum_nbij' (2 * · - 1) ((· + 1) / 2) ?_ ?_ ?_ ?_ ?_ <;> intro i hi <;>
      simp_all [Int.even_iff] <;> omega
theorem stepIdentity_83 (hδ : 0 < δ) {r : ℕ} {w : L2Filtration L} (hw : StepLogCondition w δ (r * δ + r * δ))
    (χ : L → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    (∫ a, χ ((inlBoundNatAbs_2 hδ w).step a)) + ∫ a, χ ((natAbsInlBound_2 hδ w).step a) = ∫ a, χ (w.step a) := by
  have e := iocIdentity_12 (fun i : ℤ => χ (w.step (i * δ))) r
  rw [(leRflZeroLeOne hδ hw).stepEqIoc hδ χ h₀ h₁ le_rfl,
    (zeroLeOneLeRfl_2 hδ hw).stepEqIoc hδ χ h₀ h₁ le_rfl,
    hw.stepEqIoc hδ χ h₀ h₁ (r := 2 * r) (le_of_eq (by push_cast; ring)), ← e, mul_add]
  congr 2 <;> refine Finset.sum_congr rfl fun i _ => ?_
  · rw [stepIdentity_65, mulEqI hδ]
  · rw [stepIdentity_77, mulEqI hδ]
theorem midIdentity_16 (y z : L2Filtration L) : (1 / 2 : ℝ≥0) • (y ⊞₂ z) = mid y z := by
  rw [box, smul_smul]
  norm_num
variable (hm : totalRank L = 1)
include hm

theorem inlBoundLeAdd (hδ : 0 < δ) (x : L2Filtration L) : radius (x.discretize δ 0 hδ).shiftByNegFirstMoment ≤ radius x.shiftByNegFirstMoment + δ := by
  have h₁ := L2Filtration.distBound_2 hm (x.discretize δ 0 hδ) x
  have h₂ := L2Filtration.distLeMul hδ x (θ := 0)
  rw [hm, Real.sqrt_one, mul_one, dist_comm] at h₂
  have h₃ := dist_triangle (x.discretize δ 0 hδ).shiftByNegFirstMoment x.shiftByNegFirstMoment 0
  simp only [radius]
  linarith
theorem rBound_7 {y : L2Filtration L} {R : ℝ} (hR : 0 ≤ R) (hy : StepLogCondition y δ R) : radius y.shiftByNegFirstMoment ≤ R :=
  (L2Filtration.rBound_2 hm y).trans <| (sq_le_sq₀ (valueNonneg y) hR).1 <| by
    simpa [hm] using L2Filtration.powBoundInProof_60 hy.2.1 hy.2.2
theorem powLeDist_8 {y z u : L2Filtration L} {R : ℝ} (hδ : 0 < δ) (hR : δ ≤ R)
    (hy : StepLogCondition y δ R) (hz : StepLogCondition z δ R) (hu : radius u.shiftByNegFirstMoment ≤ radius (mid y z).shiftByNegFirstMoment + δ) :
    radius u.shiftByNegFirstMoment ^ 2 ≤ (radius y.shiftByNegFirstMoment ^ 2 + radius z.shiftByNegFirstMoment ^ 2) / 2 - dist y.shiftByNegFirstMoment z.shiftByNegFirstMoment ^ 2 / 4 + 3 * R * δ := by
  have hc := L2Filtration.midLeDist hm y z
  have ny := rBound_7 hm (hδ.le.trans hR) hy
  have nz := rBound_7 hm (hδ.le.trans hR) hz
  have u₀ := valueNonneg u.shiftByNegFirstMoment
  have matrixInProof_60 : radius (mid y z).shiftByNegFirstMoment ≤ R := (sq_le_sq₀ (valueNonneg _) (hδ.le.trans hR)).1 (by
    nlinarith [sq_nonneg (dist y.shiftByNegFirstMoment z.shiftByNegFirstMoment), valueNonneg y.shiftByNegFirstMoment, valueNonneg z.shiftByNegFirstMoment])
  nlinarith [mul_le_mul hu hu u₀ (u₀.trans hu), mul_le_mul_of_nonneg_right matrixInProof_60 hδ.le,
    mul_le_mul_of_nonneg_right hR hδ.le]
theorem midBound_3 (hδ : 0 < δ) (y z : L2Filtration L) :
    radius (inlBoundNatAbs_2 hδ (y ⊞₂ z)).shiftByNegFirstMoment ≤ radius (mid y z).shiftByNegFirstMoment + δ := by
  rw [inlBoundNatAbs_2, midIdentity_16]
  exact inlBoundLeAdd hm hδ _
theorem midBound_4 (hδ : 0 < δ) (y z : L2Filtration L) :
    radius (natAbsInlBound_2 hδ (y ⊞₂ z)).shiftByNegFirstMoment ≤ radius (mid y z).shiftByNegFirstMoment + δ := by
  rw [natAbsInlBound_2, midIdentity_16]
  simpa only [L2Filtration.natAbsIdentity_6 hm] using inlBoundLeAdd hm hδ ((mid y z).shift (δ / 2))
end Lattice

variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) (ν : A.CharZeroInjectiveCondition)

def TendstoFinsetSumCondition (A : ArithmeticGaussianGeometry) (δ R : ℝ) : Set A.M.F := {y | A.IsFiniteStepGenerated y ∧ StepLogCondition y δ R}

def maxLeRange (Λ : ℝ) (y : A.M.F) : ℝ := -d.suppLog ν y - Λ / 2 * radius y.shiftByNegFirstMoment ^ 2

theorem matrixIdentity_7 (A : ArithmeticGaussianGeometry) : totalRank (A.M.Sub Unit) = 1 := A.mass
theorem submoduleSmul {δ : ℝ} (hδ : 0 < δ) {w : A.M.F} (submoduleInProof_37 : A.IsFiniteStepGenerated w) : A.IsFiniteStepGenerated (inlBoundNatAbs_2 hδ w) :=
  (submoduleInProof_37.smul _).inlBound 0 hδ
theorem submoduleSmul_2 {δ : ℝ} (hδ : 0 < δ) {w : A.M.F} (submoduleInProof_37 : A.IsFiniteStepGenerated w) : A.IsFiniteStepGenerated (natAbsInlBound_2 hδ w) :=
  ((submoduleInProof_37.smul _).natAbsInProof _).inlBound 0 hδ
theorem addIdentity_603 {δ : ℝ} (hδ : 0 < δ) {r : ℕ} {w : A.M.F} (submoduleInProof_37 : A.IsFiniteStepGenerated w)
    (hw : StepLogCondition w δ (r * δ + r * δ)) :
    d.suppLog ν (inlBoundNatAbs_2 hδ w) + d.suppLog ν (natAbsInlBound_2 hδ w) = d.suppLog ν w := by
  have h := stepIdentity_83 hδ hw (d.degSupp ν) (d.subEqZero_9 ν) (d.subEqZero_11 ν)
  rw [d.stepIdentity_41 ν (submoduleSmul hδ submoduleInProof_37), d.stepIdentity_41 ν (submoduleSmul_2 hδ submoduleInProof_37),
    d.stepIdentity_41 ν submoduleInProof_37]
  linarith
theorem distBound_152 {C δ Λ : ℝ} (hC : d.LogPrimesLogCondition C) (hδ : 0 < δ) (hΛ : 0 ≤ Λ) {r : ℕ}
    (hr : δ ≤ r * δ) {y z : A.M.F} (hy : y ∈ TendstoFinsetSumCondition A δ (r * δ)) (hz : z ∈ TendstoFinsetSumCondition A δ (r * δ)) :
    ∃ u ∈ TendstoFinsetSumCondition A δ (r * δ), (maxLeRange d ν Λ y + maxLeRange d ν Λ z) / 2 + Λ * dist y.shiftByNegFirstMoment z.shiftByNegFirstMoment ^ 2 / 8 -
      (C * (r * δ) * Real.log (2 * (r * δ) / δ) / 2 + 3 / 2 * Λ * (r * δ) * δ) ≤ maxLeRange d ν Λ u := by
  obtain ⟨xEqZero, my⟩ := hy
  obtain ⟨subringInProof_8, idealMvPolynomial⟩ := hz
  have hm := matrixIdentity_7 A
  have submoduleInProof_37 := xEqZero.box subringInProof_8
  have toSubmoduleInProof_3 := my.box hδ idealMvPolynomial
  have hb := d.logBound_30 ν hC hδ hr xEqZero subringInProof_8 my idealMvPolynomial
  have hs := addIdentity_603 d ν hδ submoduleInProof_37 toSubmoduleInProof_3
  have ne := mul_le_mul_of_nonneg_left
    (powLeDist_8 hm hδ hr my idealMvPolynomial (midBound_3 hm hδ y z)) hΛ
  have no := mul_le_mul_of_nonneg_left
    (powLeDist_8 hm hδ hr my idealMvPolynomial (midBound_4 hm hδ y z)) hΛ
  by_cases h : maxLeRange d ν Λ (natAbsInlBound_2 hδ (y ⊞₂ z)) ≤ maxLeRange d ν Λ (inlBoundNatAbs_2 hδ (y ⊞₂ z))
  · refine ⟨_, ⟨submoduleSmul hδ submoduleInProof_37, leRflZeroLeOne hδ toSubmoduleInProof_3⟩, ?_⟩
    simp only [maxLeRange] at h ⊢
    linarith
  · refine ⟨_, ⟨submoduleSmul_2 hδ submoduleInProof_37, zeroLeOneLeRfl_2 hδ toSubmoduleInProof_3⟩, ?_⟩
    simp only [maxLeRange] at h ⊢
    linarith
end CastRingHomSeparableCondition
end ArithmeticProofFramework
