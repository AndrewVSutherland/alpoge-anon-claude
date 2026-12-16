module

public import P.Framework.SubmoduleSystems.CAT0Geometry.BoxMatrixIdentityEq
public import P.Framework.SubmoduleSystems.CAT0Geometry.DistLePow

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.RadialMetricAction.ZeroSmulMetricSpaceTheory
open IsCompleteCAT0

variable {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X]

theorem projIdentity_6 {K : Set X} (h : IsClosedConvexNonempty K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) (z : X) :
    conePairing z (proj K z) = radius (proj K z) ^ 2 ∧ ∀ u ∈ K, conePairing z u ≤ conePairing (proj K z) u := by
  obtain ⟨hp, hvImpl⟩ := projLeDist h z
  set p := proj K z
  have h0 : (0 : X) ∈ K := by simpa [RadialMetricAction.zero_smul'] using hs 0 p hp
  have a0 := hvImpl 0 h0
  have a2 := hvImpl _ (hs 2 p hp)
  rw [integrableOnEqIoi z p, integrableOnEqIoi p 0, integrableOnEqIoi z 0] at a0
  simp only [valueEqZero_8, matrixEqZero] at a0
  rw [integrableOnEqIoi z p, integrableOnEqIoi p, integrableOnEqIoi z, valuationIdentity_3, matrixIdentity_2, matrixIdentity_2,
    matrixEqPow] at a2
  push_cast at a2
  have e : conePairing z p = radius p ^ 2 := by nlinarith
  refine ⟨e, fun u hu => ?_⟩
  have a := hvImpl u hu
  rw [integrableOnEqIoi z p, integrableOnEqIoi p u, integrableOnEqIoi z u, e] at a
  linarith

omit [IsCompleteCAT0 X] in
theorem distEqSum_2 {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h1 : ∑ i ∈ s, w i = 1)
    (u : X) :
    ∑ i ∈ s, w i * dist u (x i) ^ 2 =
      radius u ^ 2 + ∑ i ∈ s, w i * radius (x i) ^ 2 - 2 * ∑ i ∈ s, w i * conePairing (x i) u := by
  have e : ∀ i ∈ s, w i * dist u (x i) ^ 2 =
      w i * radius u ^ 2 + w i * radius (x i) ^ 2 - 2 * (w i * conePairing (x i) u) := fun i _ => by
    rw [integrableOnEqIoi, matrixIdentity]; ring
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, h1, one_mul]

theorem sumEqPow [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X)
    (h0 : ∀ i ∈ s, 0 ≤ w i)
    (h1 : ∑ i ∈ s, w i = 1) : (∀ u, ∑ i ∈ s, w i * conePairing (x i) u ≤ conePairing (distBoundInter s w x) u) ∧
      ∑ i ∈ s, w i * conePairing (x i) (distBoundInter s w x) = radius (distBoundInter s w x) ^ 2 := by
  set b := distBoundInter s w x
  have hvImpl := fun z => distBound_36 s w x h0 h1 z
  simp only [distEqSum_2 s w x h1] at hvImpl
  have a0 := hvImpl 0
  have a2 := hvImpl ((2 : ℝ≥0) • b)
  simp only [matrixEqZero, mul_zero, Finset.sum_const_zero, valueEqZero_8] at a0
  have e2 : ∑ i ∈ s, w i * conePairing (x i) ((2 : ℝ≥0) • b) = 2 * ∑ i ∈ s, w i * conePairing (x i) b := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [matrixIdentity_2]; push_cast; ring
  rw [e2, integrableOnEqIoi, valuationIdentity_3, matrixIdentity_4, matrixEqPow] at a2
  rw [integrableOnEqIoi, valueEqZero_8, matrixEqZero_2] at a0
  push_cast at a2
  have e : ∑ i ∈ s, w i * conePairing (x i) b = radius b ^ 2 := by nlinarith
  refine ⟨fun u => ?_, e⟩
  have a := hvImpl u
  rw [e, integrableOnEqIoi, matrixIdentity u b] at a
  linarith

theorem tendstoLimUnderEqGe (x n : X) : limUnderAtTop (fun t : ℝ≥0 => t • x) n = conePairing x n := by
  refine Tendsto.limUnder_eq ?_
  have hc : Tendsto (fun t : ℝ≥0 => conePairing x n - radius n ^ 2 / (2 * t)) atTop (𝓝 (conePairing x n - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      ((NNReal.tendsto_coe_atTop.mpr tendsto_id).const_mul_atTop two_pos))
  rw [sub_zero] at hc
  refine hc.congr' ((eventually_gt_atTop 0).mono fun t ht => ?_)
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [RadialMetricAction.zero_smul']
  rw [integrableOnEqIoi n, dist_comm, ← radius, valuationIdentity_3, matrixIdentity_2, matrixIdentity n x]
  field_simp
  ring

end ArithmeticProofFramework.RadialMetricAction.ZeroSmulMetricSpaceTheory
