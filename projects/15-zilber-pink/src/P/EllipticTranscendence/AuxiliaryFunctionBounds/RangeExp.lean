import Mathlib
import P.EllipticTranscendence.AuxiliaryFunctionBounds.IsHomogeneousEqEval
import P.EllipticTranscendence.AuxiliaryFunctionBounds.DegreeOfLattice

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.TranscendenceMethod.DerivSinhTheory

open Complex Set Filter Topology Metric

noncomputable def mvPolynomialEqAdjoin (n : ℕ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ))

noncomputable def expInProof_132 (r : ℝ) (n j : ℕ) : ℂ :=
  (r : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) / (n : ℂ))

noncomputable def submoduleKer (r : ℝ) (n j : ℕ) (s : ℂ) : ℂ :=
  (1 / (n : ℂ)) * ∑ m ∈ Finset.range n, (s / expInProof_132 r n j) ^ m

noncomputable def rangeExp (φ : ℂ → ℂ) (r : ℝ) (n : ℕ) (s : ℂ) : ℂ :=
  ∑ j ∈ Finset.range n, φ (expInProof_132 r n j) * submoduleKer r n j s

theorem expEqPow_10 (r : ℝ) (n j : ℕ) : expInProof_132 r n j = (r : ℂ) * mvPolynomialEqAdjoin n ^ j := by
  rw [expInProof_132, mvPolynomialEqAdjoin, ← Complex.exp_nat_mul]; congr 2; ring

theorem isPrimitiveRoot_7 {n : ℕ} (hn : 0 < n) : IsPrimitiveRoot (mvPolynomialEqAdjoin n) n :=
  Complex.isPrimitiveRoot_exp n hn.ne'

theorem normEqOne_40 {n : ℕ} (hn : 0 < n) (j : ℕ) : ‖mvPolynomialEqAdjoin n ^ j‖ = 1 := by
  rw [norm_pow, (isPrimitiveRoot_7 hn).norm'_eq_one hn.ne', one_pow]

theorem expEqR {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) (j : ℕ) : ‖expInProof_132 r n j‖ = r := by
  rw [expEqPow_10, norm_mul, normEqOne_40 hn, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr]

theorem submoduleKerIdentity {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) {j k : ℕ} (hj : j < n) (hk : k < n) :
    submoduleKer r n j (expInProof_132 r n k) = if j = k then 1 else 0 := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hω := isPrimitiveRoot_7 hn
  have hValueNeZero_18 : mvPolynomialEqAdjoin n ≠ 0 := hω.ne_zero hn.ne'
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [submoduleKer, expEqPow_10, expEqPow_10]
  have hq : (r : ℂ) * mvPolynomialEqAdjoin n ^ k / ((r : ℂ) * mvPolynomialEqAdjoin n ^ j) = mvPolynomialEqAdjoin n ^ k / mvPolynomialEqAdjoin n ^ j := by
    field_simp
  rw [hq]
  split_ifs with hjk
  · subst hjk
    have : mvPolynomialEqAdjoin n ^ j / mvPolynomialEqAdjoin n ^ j = 1 := div_self (pow_ne_zero _ hValueNeZero_18)
    rw [this]; simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    field_simp
  · have hNeInProof : mvPolynomialEqAdjoin n ^ k / mvPolynomialEqAdjoin n ^ j ≠ 1 := by
      intro h
      rw [div_eq_one_iff_eq (pow_ne_zero _ hValueNeZero_18)] at h
      exact hjk (hω.pow_inj hk hj h).symm
    rw [geom_sum_eq hNeInProof]
    have hpowImpl : (mvPolynomialEqAdjoin n ^ k / mvPolynomialEqAdjoin n ^ j) ^ n = 1 := by
      rw [div_pow, ← pow_mul, ← pow_mul, mul_comm k, mul_comm j, pow_mul, pow_mul, hω.pow_eq_one,
        one_pow, one_pow, div_one]
    rw [hpowImpl]; simp

theorem rangeExpEqExp (φ : ℂ → ℂ) {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : k < n) :
    rangeExp φ r n (expInProof_132 r n k) = φ (expInProof_132 r n k) := by
  rw [rangeExp, Finset.sum_eq_single k]
  · rw [submoduleKerIdentity hr hn hk hk, if_pos rfl, mul_one]
  · intro j hj hjk
    rw [submoduleKerIdentity hr hn (Finset.mem_range.1 hj) hk, if_neg hjk, mul_zero]
  · intro h; exact absurd (Finset.mem_range.2 hk) h

theorem submoduleKerLeB {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) (j : ℕ) {s : ℂ} {B : ℝ}
    (hB : ∀ m : ℕ, m < n → (‖s‖ / r) ^ m ≤ B) : ‖submoduleKer r n j s‖ ≤ B := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [submoduleKer, norm_mul]
  have h1 : ‖∑ m ∈ Finset.range n, (s / expInProof_132 r n j) ^ m‖ ≤ n * B := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ m ∈ Finset.range n, ‖(s / expInProof_132 r n j) ^ m‖ ≤ B := by
      intro m hm
      rw [norm_pow, norm_div, expEqR hr hn]; exact hB m (Finset.mem_range.1 hm)
    refine (Finset.sum_le_sum this).trans ?_
    simp
  have h2 : ‖(1 : ℂ) / (n : ℂ)‖ = 1 / (n : ℝ) := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  rw [h2]
  calc 1 / (n : ℝ) * ‖∑ m ∈ Finset.range n, (s / expInProof_132 r n j) ^ m‖ ≤ 1 / (n : ℝ) * (n * B) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = B := by field_simp

theorem rangeExpLeMul (φ : ℂ → ℂ) {r ε : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) {s : ℂ} {B : ℝ}
    (hB : ∀ m : ℕ, m < n → (‖s‖ / r) ^ m ≤ B)
    (elimNode : ∀ j : ℕ, j < n → ‖φ (expInProof_132 r n j)‖ ≤ ε) : ‖rangeExp φ r n s‖ ≤ n * ε * B := by
  have hB0 : 0 ≤ B := le_trans (by positivity) (hB 0 hn)
  rw [rangeExp]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ j ∈ Finset.range n, ‖φ (expInProof_132 r n j) * submoduleKer r n j s‖ ≤ ε * B := by
    intro j hj
    rw [norm_mul]
    exact mul_le_mul (elimNode j (Finset.mem_range.1 hj)) (submoduleKerLeB hr hn j hB)
      (norm_nonneg _) (le_trans (norm_nonneg _) (elimNode j (Finset.mem_range.1 hj)))
  refine (Finset.sum_le_sum this).trans ?_
  simp [mul_assoc]

end IsogenyEstimates.TranscendenceMethod.DerivSinhTheory

namespace IsogenyEstimates.TranscendenceMethod.DerivSinhTheory

open Complex Set Filter Topology Metric

theorem mvPolynomialNonpos_2 {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : z ^ n - (r : ℂ) ^ n = 0) :
    ∃ i < n, expInProof_132 r n i = z := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have : NeZero n := ⟨hn.ne'⟩
  have h1 : (z / r) ^ n = 1 := by
    rw [div_pow, sub_eq_zero.1 hz, div_self (pow_ne_zero _ hr')]
  obtain ⟨i, hi, hω⟩ := (isPrimitiveRoot_7 hn).eq_pow_of_pow_eq_one h1
  refine ⟨i, hi, ?_⟩
  rw [expEqPow_10, hω]; field_simp

theorem elimNodeExp : IsogenyEstimates.TranscendenceMethod.A.DifferentiableOnMetricCondition_5 := by
  intro φ M ε r n hn hr hr2Impl hε hd hM elimNode s hs
  have hHPIdentity_3 : ∀ j : ℕ, j < n → ‖φ (expInProof_132 r n j)‖ ≤ ε := elimNode
  have hM0Impl : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (by simp))
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr1 : r ≤ 1 := by linarith
  have hrn : r ^ n ≤ r := pow_le_of_le_one hr.le hr1 hn.ne'
  set P : ℂ → ℂ := rangeExp φ r n with hP
  set sf : ℂ → ℂ := fun w => w ^ n - (r : ℂ) ^ n with hsfImpl
  set g : ℂ → ℂ := fun w => φ w - P w with hg
  have hNatDegreeLeN : Differentiable ℂ P := by
    rw [hP]; unfold rangeExp submoduleKer; fun_prop
  have hsdImpl : Differentiable ℂ sf := by rw [hsfImpl]; fun_prop
  have hclImpl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  have hfr : frontier (ball (0 : ℂ) 1) = sphere 0 1 := frontier_ball 0 one_ne_zero
  have hgd : DifferentiableOn ℂ g (ball 0 1) :=
    (hd.mono ball_subset_closedBall).sub hNatDegreeLeN.differentiableOn
  have hgcImpl : ContinuousOn g (closure (ball (0 : ℂ) 1)) := by
    rw [hclImpl]; exact hd.continuousOn.sub hNatDegreeLeN.continuous.continuousOn
  have hFrontier : ∀ z, sf z = 0 → g z = 0 := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := mvPolynomialNonpos_2 hr hn hz
    simp only [hg, hP, rangeExpEqExp φ hr hn hi, sub_self]
  have hzeroImpl : ∀ z ∈ ball (0 : ℂ) 1, sf z = 0 → g z = 0 ∧ deriv sf z ≠ 0 := by
    intro z _ hz
    refine ⟨hFrontier z hz, ?_⟩
    have hderImpl : HasDerivAt sf ((n : ℂ) * z ^ (n - 1)) z := by
      rw [hsfImpl]; exact (hasDerivAt_pow n z).sub_const _
    rw [hderImpl.deriv]
    have hz0Impl : z ≠ 0 := by
      rintro rfl
      have : (r : ℂ) ^ n = 0 := by simpa [hsfImpl, zero_pow hn.ne'] using hz
      exact pow_ne_zero n (by exact_mod_cast hr.ne' : (r : ℂ) ≠ 0) this
    exact mul_ne_zero (by exact_mod_cast hn.ne') (pow_ne_zero _ hz0Impl)
  have hSphereMembership_2 : ∀ z : ℂ, ‖z‖ = 1 → 1 / 2 ≤ ‖sf z‖ := by
    intro z hz
    have h1 : ‖z ^ n‖ - ‖(r : ℂ) ^ n‖ ≤ ‖sf z‖ := norm_sub_norm_le _ _
    rw [norm_pow, hz, one_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at h1
    linarith
  have hout : ∀ z ∈ closure (ball (0 : ℂ) 1), z ∉ ball (0 : ℂ) 1 → sf z ≠ 0 := by
    intro z hz hz'
    rw [hclImpl, mem_closedBall, dist_zero_right] at hz
    rw [mem_ball, dist_zero_right, not_lt] at hz'
    have := hSphereMembership_2 z (le_antisymm hz hz')
    intro h0; rw [h0, norm_zero] at this; linarith
  have nextCoeffInProof := diffContOnClInProof_2 isOpen_ball hgd hsdImpl hgcImpl hzeroImpl hout
  set C : ℝ := 2 * (M + n * ε * (1 / r) ^ (n - 1)) with hC
  have hNormEqBy_61 : ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ m : ℕ, m < n → (‖z‖ / r) ^ m ≤ (1 / r) ^ (n - 1) := by
    intro z hz m hm
    have h1r : 1 ≤ 1 / r := by rw [le_div_iff₀ hr]; linarith
    calc (‖z‖ / r) ^ m ≤ (1 / r) ^ m :=
          pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hz hr.le) m
      _ ≤ (1 / r) ^ (n - 1) := pow_le_pow_right₀ h1r (by omega)
  have hbdImpl : ∀ z ∈ frontier (ball (0 : ℂ) 1), ‖isHomogeneousEqEval g sf z‖ ≤ C := by
    intro z hz
    rw [hfr, mem_sphere, dist_zero_right] at hz
    have hs0 : sf z ≠ 0 := by
      have := hSphereMembership_2 z hz; intro h0; rw [h0, norm_zero] at this; linarith
    rw [dslopeEq hs0, norm_div]
    have hgzImpl : ‖g z‖ ≤ M + n * ε * (1 / r) ^ (n - 1) := by
      have h1 : ‖g z‖ ≤ ‖φ z‖ + ‖P z‖ := norm_sub_le _ _
      have h2 := hM z hz.le
      have h3 : ‖P z‖ ≤ n * ε * (1 / r) ^ (n - 1) :=
        rangeExpLeMul φ hr hn (hNormEqBy_61 z hz.le) hHPIdentity_3
      linarith
    have heightLeFinrank := hSphereMembership_2 z hz
    rw [div_le_iff₀ (by linarith), hC]
    nlinarith [norm_nonneg (g z)]
  have sinInProof_5 : s ∈ closure (ball (0 : ℂ) 1) := by
    rw [hclImpl, mem_closedBall, dist_zero_right]; linarith
  have hq := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball nextCoeffInProof hbdImpl sinInProof_5
  have hrepr : φ s = P s + sf s * isHomogeneousEqEval g sf s := by
    rw [mulIdentity_455 (hFrontier s)]; simp [hg]
  have hPs : ‖P s‖ ≤ n * ε * 1 := by
    refine rangeExpLeMul φ hr hn (fun m _ => ?_) hHPIdentity_3
    exact pow_le_one₀ (by positivity) (by rw [div_le_one hr]; exact hs)
  have hNormEqBy_62 : ‖sf s‖ ≤ 2 * r ^ n := by
    have h1 : ‖sf s‖ ≤ ‖s ^ n‖ + ‖(r : ℂ) ^ n‖ := norm_sub_le _ _
    rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at h1
    have : ‖s‖ ^ n ≤ r ^ n := pow_le_pow_left₀ (norm_nonneg _) hs n
    linarith
  have hkeyImpl : r ^ n * (1 / r) ^ (n - 1) = r := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ, mul_comm (r ^ k) r, mul_assoc, ← mul_pow,
      mul_one_div_cancel hr.ne', one_pow, mul_one]
  have hprodImpl : ‖sf s * isHomogeneousEqEval g sf s‖ ≤ 2 * r ^ n * C := by
    rw [norm_mul]; exact mul_le_mul hNormEqBy_62 hq (norm_nonneg _) (by positivity)
  have hexpImpl : 2 * r ^ n * C = 4 * M * r ^ n + 4 * n * ε * r := by
    have : 2 * r ^ n * C = 4 * M * r ^ n + 4 * n * ε * (r ^ n * (1 / r) ^ (n - 1)) := by
      rw [hC]; ring
    rw [this, hkeyImpl]
  rw [hrepr]
  have hfin : (n : ℝ) * ε + (4 * M * r ^ n + 4 * n * ε * r) ≤ 5 * n * ε + 4 * M * r ^ n := by
    have : 4 * (n : ℝ) * ε * r ≤ 4 * n * ε := by
      have h0 : 0 ≤ 4 * (n : ℝ) * ε := by positivity
      nlinarith
    linarith
  calc ‖P s + sf s * isHomogeneousEqEval g sf s‖ ≤ ‖P s‖ + ‖sf s * isHomogeneousEqEval g sf s‖ := norm_add_le _ _
    _ ≤ n * ε * 1 + 2 * r ^ n * C := add_le_add hPs hprodImpl
    _ ≤ 5 * n * ε + 4 * M * r ^ n := by rw [hexpImpl, mul_one]; exact hfin

end IsogenyEstimates.TranscendenceMethod.DerivSinhTheory

namespace IsogenyEstimates.TranscendenceMethod

theorem frontierInProof : IsogenyEstimates.TranscendenceMethod.A.DifferentiableOnMetricCondition_5 := IsogenyEstimates.TranscendenceMethod.DerivSinhTheory.elimNodeExp

end IsogenyEstimates.TranscendenceMethod
