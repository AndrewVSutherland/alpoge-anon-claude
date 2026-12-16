module

public import P.Framework.SubmoduleSystems.CAT0Geometry.RadialMetricAction
public import P.Framework.SubmoduleSystems.CAT0Geometry.PriorityNormedAddCommGroup

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.RadialMetricAction.ZeroSmulMetricSpaceTheory
open IsCompleteCAT0

section Metric
variable {X : Type*} [MetricSpace X] [RadialMetricAction X]

theorem valueEqZero_10 (a : ℝ≥0) : a • (0 : X) = 0 := by
  simpa [RadialMetricAction.zero_smul'] using smul_smul a (0 : ℝ≥0) (0 : X)

theorem valueNonneg (x : X) : 0 ≤ radius x := dist_nonneg

theorem valueEqZero_8 : radius (0 : X) = 0 := dist_self _

theorem valuationIdentity_3 (a : ℝ≥0) (x : X) : radius (a • x) = a * radius x := by
  simpa only [RadialMetricAction.radius, ArithmeticProofFramework.RadialMetricAction.ZeroSmulMetricSpaceTheory.valueEqZero_10] using RadialMetricAction.dist_smul_eq_mul a x (0 : X)

theorem matrixIdentity (x y : X) : conePairing x y = conePairing y x := by
  simp [RadialMetricAction.conePairing, dist_comm, add_comm]

theorem matrixEqPow (x : X) : conePairing x x = radius x ^ 2 := by
  simp [RadialMetricAction.conePairing]

theorem matrixEqZero (x : X) : conePairing x 0 = 0 := by
  simp [RadialMetricAction.conePairing, RadialMetricAction.radius]

theorem matrixEqZero_2 (x : X) : conePairing 0 x = 0 := by
  rw [matrixIdentity, matrixEqZero]

theorem integrableOnEqIoi (x y : X) : dist x y ^ 2 = radius x ^ 2 + radius y ^ 2 - 2 * conePairing x y := by
  unfold RadialMetricAction.conePairing
  ring

theorem xEqY {x y : X} (h : radius x ^ 2 + radius y ^ 2 ≤ 2 * conePairing x y) : x = y :=
  dist_le_zero.1 (by nlinarith [integrableOnEqIoi x y, dist_nonneg (x := x) (y := y)])

theorem continuousGe : Continuous fun p : ℝ≥0 × X => p.1 • p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨a, x⟩ => ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => (dist_triangle _ (p.1 • x) _).trans_eq
    (by rw [RadialMetricAction.dist_smul_eq_mul, RadialMetricAction.dist_smul_smul_eq_abs_sub])) ?_
  exact Continuous.tendsto' (by fun_prop) _ _ (by simp)

theorem matrixIdentity_758 (a : ℝ≥0) (x y : X) : conePairing (a • x) (a • y) = a ^ 2 * conePairing x y := by
  unfold RadialMetricAction.conePairing
  rw [valuationIdentity_3, valuationIdentity_3, RadialMetricAction.dist_smul_eq_mul]
  ring

end Metric

variable {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X]

theorem isometrySmulClosureEq (a : ℝ≥0) (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    a • geodesicPoint x y t = geodesicPoint (a • x) (a • y) t := by
  apply pIdentity ht <;>
    simp [RadialMetricAction.dist_smul_eq_mul, distIdentity_13 x y ht, distIdentity_16 x y ht, mul_left_comm]

theorem pIdentityLeOfEqEq (x : X) {a b c : ℝ≥0} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hc : (c : ℝ) = (1 - t) * a + t * b) :
    geodesicPoint (a • x) (b • x) t = c • x := by
  symm
  apply pIdentity ht <;> rw [RadialMetricAction.dist_smul_smul_eq_abs_sub, RadialMetricAction.dist_smul_smul_eq_abs_sub, hc] <;> apply le_of_eq
  · rw [show (a : ℝ) - ((1 - t) * a + t * b) = t * (a - b) by ring, abs_mul, abs_of_nonneg ht.1]
    ring
  · rw [show (1 - t) * (a : ℝ) + t * b - b = (1 - t) * (a - b) by ring, abs_mul,
      abs_of_nonneg (sub_nonneg.2 ht.2)]
    ring

theorem zeroSmulOneSmulEq (x : X) {t : ℝ≥0} (ht : t ≤ 1) : geodesicPoint 0 x t = t • x := by
  simpa [RadialMetricAction.zero_smul'] using
    pIdentityLeOfEqEq x (a := 0) (b := 1) (c := t) ⟨t.2, by exact_mod_cast ht⟩ (by simp)

theorem matrixBound_219 {a : ℝ≥0} (ha : a ≤ 1) (x y : X) : a * conePairing x y ≤ conePairing (a • x) y := by
  have hcnImpl := dist_sq_geodesicPoint_le (0 : X) x y (t := a) ⟨a.2, by exact_mod_cast ha⟩
  rw [zeroSmulOneSmulEq x ha, dist_comm y (a • x), dist_comm y x, dist_comm 0 x] at hcnImpl
  rw [RadialMetricAction.conePairing, RadialMetricAction.conePairing, valuationIdentity_3]
  unfold RadialMetricAction.radius
  nlinarith

theorem matrixIdentity_784 {a : ℝ≥0} (ha : a ≤ 1) (x y : X) : conePairing (a • x) y = a * conePairing x y := by
  rcases eq_or_ne a 0 with rfl | h0
  · simp [RadialMetricAction.zero_smul', matrixEqZero_2]
  have h := matrixBound_219 ha y (a • x)
  rw [matrixIdentity_758, matrixIdentity y, matrixIdentity y] at h
  have : (0 : ℝ) < a := by positivity
  nlinarith [matrixBound_219 ha x y]

theorem matrixIdentity_4 (a : ℝ≥0) (x y : X) : conePairing (a • x) y = a * conePairing x y := by
  rcases le_total a 1 with h | h
  · exact matrixIdentity_784 h x y
  have e := matrixIdentity_784 (inv_le_one_of_one_le₀ h) (a • x) y
  have ha : a ≠ 0 := (zero_lt_one.trans_le h).ne'
  rw [smul_smul, inv_mul_cancel₀ ha, one_smul, NNReal.coe_inv] at e
  rw [e, mul_inv_cancel_left₀ (by exact_mod_cast ha)]

theorem matrixIdentity_2 (a : ℝ≥0) (x y : X) : conePairing x (a • y) = a * conePairing x y := by
  rw [matrixIdentity, matrixIdentity_4, matrixIdentity]

theorem matrixIdentity_9 (a b : ℝ≥0) (x y : X) : conePairing (a • x) (b • y) = a * b * conePairing x y := by
  rw [matrixIdentity_4, matrixIdentity_2, mul_assoc]

theorem aNonpos_2 {d C : ℝ} (h : ∀ T : ℝ≥0, T * d ≤ C) : d ≤ 0 := by
  by_contra! hd
  have := h ⟨(|C| + 1) / d, by positivity⟩
  change (|C| + 1) / d * d ≤ C at this
  rw [div_mul_cancel₀ _ hd.ne'] at this
  linarith [le_abs_self C]

theorem matrixInProof_147 (z : X) : IsGeodesicallyConcave (conePairing z) := by
  intro x y t ht
  have key : ∀ T : ℝ≥0, T * ((1 - t) * conePairing z x + t * conePairing z y - conePairing z (geodesicPoint x y t)) ≤
      ((1 - t) * radius x ^ 2 + t * radius y ^ 2 - t * (1 - t) * dist x y ^ 2
        - radius (geodesicPoint x y t) ^ 2) / 2 := fun T => by
    have hcnImpl := dist_sq_geodesicPoint_le x y (T • z) ht
    simp only [integrableOnEqIoi (T • z), matrixIdentity_4] at hcnImpl
    linarith
  linarith [aNonpos_2 key]

theorem powEqMatrix_5 (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    radius (geodesicPoint x y t) ^ 2 =
      (1 - t) ^ 2 * radius x ^ 2 + t ^ 2 * radius y ^ 2 + 2 * t * (1 - t) * conePairing x y := by
  have hupImpl := dist_sq_geodesicPoint_le x y (0 : X) ht
  simp only [dist_comm (0 : X), ← RadialMetricAction.radius.eq_1, integrableOnEqIoi x y] at hupImpl
  have hp := matrixInProof_147 (geodesicPoint x y t) x y t ht
  have hx := mul_le_mul_of_nonneg_left (matrixInProof_147 x x y t ht) (sub_nonneg.2 ht.2)
  have hy := mul_le_mul_of_nonneg_left (matrixInProof_147 y x y t ht) ht.1
  rw [matrixEqPow] at hp hx hy
  rw [matrixIdentity y x] at hy
  rw [matrixIdentity (geodesicPoint x y t) x, matrixIdentity (geodesicPoint x y t) y] at hp
  apply le_antisymm <;> nlinarith

end ArithmeticProofFramework.RadialMetricAction.ZeroSmulMetricSpaceTheory
