import Mathlib
import P.EllipticTranscendence.AuxiliaryFunctionBounds.RangeExp

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.TranscendenceMethod.DerivSinhTheory

open Complex Set Filter Topology Metric

noncomputable def rangeExp_3 (p n : ℕ) (u : ℂ) : ℂ :=
  ∑ i ∈ Finset.range n, Complex.exp (2 * (Real.pi : ℂ) * I * (((i : ℤ) - p : ℤ) : ℂ) * u)

noncomputable def rangeRangeExp (φ : ℂ → ℂ) (p n : ℕ) (t : ℂ) : ℂ :=
  (1 / (n : ℂ)) * ∑ j ∈ Finset.range n, φ ((j : ℂ) / (n : ℂ)) * rangeExp_3 p n (t - (j : ℂ) / (n : ℂ))

noncomputable def sinInProof_2 (n : ℕ) (t : ℂ) : ℂ := Complex.sin ((Real.pi : ℂ) * (n : ℂ) * t)

theorem rangeExpIdentity (p n : ℕ) (u : ℂ) : rangeExp_3 p n (u + 1) = rangeExp_3 p n u := by
  unfold rangeExp_3
  refine Finset.sum_congr rfl fun i _ => ?_
  have : 2 * (Real.pi : ℂ) * I * (((i : ℤ) - p : ℤ) : ℂ) * (u + 1) =
      2 * (Real.pi : ℂ) * I * (((i : ℤ) - p : ℤ) : ℂ) * u +
        (((i : ℤ) - p : ℤ) : ℂ) * (2 * Real.pi * I) := by ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem addIdentity_477 (φ : ℂ → ℂ) (p n : ℕ) (t : ℂ) : rangeRangeExp φ p n (t + 1) = rangeRangeExp φ p n t := by
  unfold rangeRangeExp
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_sub_right_comm, rangeExpIdentity]

theorem rangeExpIdentity_2 {p n : ℕ} (hn : 0 < n) (e : ℤ) :
    rangeExp_3 p n ((e : ℂ) / (n : ℂ)) = if (n : ℤ) ∣ e then (n : ℂ) else 0 := by
  have hω := isPrimitiveRoot_7 hn
  have hValueNeZero_18 : mvPolynomialEqAdjoin n ≠ 0 := hω.ne_zero hn.ne'
  have htermImpl : ∀ i : ℕ, Complex.exp (2 * (Real.pi : ℂ) * I * (((i : ℤ) - p : ℤ) : ℂ) *
      ((e : ℂ) / (n : ℂ))) = mvPolynomialEqAdjoin n ^ (-(p : ℤ) * e) * (mvPolynomialEqAdjoin n ^ e) ^ i := by
    intro i
    have h1 : 2 * (Real.pi : ℂ) * I * (((i : ℤ) - p : ℤ) : ℂ) * ((e : ℂ) / (n : ℂ)) =
        ((((i : ℤ) - p) * e : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * I / (n : ℂ)) := by push_cast; ring
    rw [h1, Complex.exp_int_mul]
    change mvPolynomialEqAdjoin n ^ (((i : ℤ) - p) * e) = _
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hValueNeZero_18]
    congr 1; ring
  unfold rangeExp_3
  rw [Finset.sum_congr rfl (fun i _ => htermImpl i), ← Finset.mul_sum]
  split_ifs with hdvd
  · have h1 : mvPolynomialEqAdjoin n ^ e = 1 := (hω.zpow_eq_one_iff_dvd e).2 hdvd
    have h2 : mvPolynomialEqAdjoin n ^ (-(p : ℤ) * e) = 1 := by rw [mul_comm, zpow_mul, h1, one_zpow]
    rw [h2, h1]; simp
  · have h1 : mvPolynomialEqAdjoin n ^ e ≠ 1 := fun h => hdvd ((hω.zpow_eq_one_iff_dvd e).1 h)
    rw [geom_sum_eq h1]
    have h2 : (mvPolynomialEqAdjoin n ^ e) ^ n = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hω.pow_eq_one, one_zpow]
    rw [h2]; simp

theorem toNatIdentity_10 (φ : ℂ → ℂ) {p n : ℕ} (hn : 0 < n) (l : ℤ) :
    rangeRangeExp φ p n ((l : ℂ) / (n : ℂ)) = φ ((((l % n).toNat : ℕ) : ℂ) / (n : ℂ)) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnz : (0 : ℤ) < n := by exact_mod_cast hn
  have hToNatEqToNatOfNonneg : (((l % n).toNat : ℕ) : ℤ) = l % n := Int.toNat_of_nonneg (Int.emod_nonneg _ hnz.ne')
  have hToNatEqEmodLtOfPos : (l % n).toNat < n := by have := Int.emod_lt_of_pos l hnz; omega
  unfold rangeRangeExp
  rw [Finset.sum_eq_single (l % n).toNat]
  · have : (l : ℂ) / n - (((l % n).toNat : ℕ) : ℂ) / n = (((l - (((l % n).toNat : ℕ) : ℤ) : ℤ)) : ℂ) / n := by
      push_cast; ring
    rw [this, rangeExpIdentity_2 hn, if_pos]
    · field_simp
    · rw [hToNatEqToNatOfNonneg]; exact Int.modEq_iff_dvd.1 (Int.mod_modEq l n)
  · intro j hj hJEqConjOfReal
    have : (l : ℂ) / n - (j : ℂ) / n = (((l - j : ℤ)) : ℂ) / n := by push_cast; ring
    rw [this, rangeExpIdentity_2 hn, if_neg, mul_zero]
    intro hd
    apply hJEqConjOfReal
    have hjn : j < n := Finset.mem_range.1 hj
    have hm : (j : ℤ) % n = l % n := Int.modEq_iff_dvd.2 hd
    have h1 : (j : ℤ) % n = j := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hjn)
    omega
  · intro h; exact absurd (Finset.mem_range.2 hToNatEqEmodLtOfPos) h

theorem addIdentity_1156 {φ : ℂ → ℂ} {Y : ℝ} (hper : ∀ t : ℂ, |t.im| ≤ Y → φ (t + 1) = φ t) (q : ℤ) :
    ∀ t : ℂ, |t.im| ≤ Y → φ (t + q) = φ t := by
  induction q using Int.induction_on with
  | zero => intro t _; simp
  | succ k ih =>
    intro t ht
    have h1 := hper (t + ((k : ℤ) : ℂ)) (by simpa using ht)
    have : t + (((k : ℤ) + 1 : ℤ) : ℂ) = t + ((k : ℤ) : ℂ) + 1 := by push_cast; ring
    rw [this, h1, ih t ht]
  | pred k ih =>
    intro t ht
    have h1 := hper (t + ((-(k : ℤ) - 1 : ℤ) : ℂ)) (by simpa using ht)
    have : t + ((-(k : ℤ) - 1 : ℤ) : ℂ) + 1 = t + ((-(k : ℤ) : ℤ) : ℂ) := by push_cast; ring
    rw [← h1, this, ih t ht]

end IsogenyEstimates.TranscendenceMethod.DerivSinhTheory

namespace IsogenyEstimates.TranscendenceMethod.DerivSinhTheory

open Complex Set Filter Topology Metric

theorem sinIdentity (z : ℂ) : ‖Complex.sin z‖ ^ 2 = Real.sin z.re ^ 2 + Real.sinh z.im ^ 2 := by
  have h1 : Complex.sin z = ((Real.sin z.re * Real.cosh z.im : ℝ) : ℂ) +
      ((Real.cos z.re * Real.sinh z.im : ℝ) : ℂ) * I := by
    conv_lhs => rw [← Complex.re_add_im z]
    rw [Complex.sin_add_mul_I]; push_cast; ring
  rw [h1, Complex.sq_norm, Complex.normSq_add_mul_I]
  linear_combination (Real.sin z.re) ^ 2 * Real.cosh_sq z.im +
    (Real.sinh z.im) ^ 2 * Real.sin_sq_add_cos_sq z.re

theorem mulIdentity_1444 (n : ℕ) (z : ℂ) : ((Real.pi : ℂ) * (n : ℂ) * z).re = Real.pi * n * z.re := by
  simp [Complex.mul_re]

theorem mulIdentity_1188 (n : ℕ) (z : ℂ) : ((Real.pi : ℂ) * (n : ℂ) * z).im = Real.pi * n * z.im := by
  simp [Complex.mul_im]

theorem sinhLeSin (n : ℕ) (z : ℂ) : |Real.sinh (Real.pi * n * z.im)| ≤ ‖sinInProof_2 n z‖ := by
  have h := sinIdentity ((Real.pi : ℂ) * (n : ℂ) * z)
  rw [mulIdentity_1444, mulIdentity_1188] at h
  have h2 : |Real.sinh (Real.pi * n * z.im)| ^ 2 ≤ ‖sinInProof_2 n z‖ ^ 2 := by
    rw [sq_abs, sinInProof_2, h]; nlinarith [sq_nonneg (Real.sin (Real.pi * n * z.re))]
  exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).1 h2

theorem sinLeCosh (n : ℕ) (z : ℂ) : ‖sinInProof_2 n z‖ ≤ Real.cosh (Real.pi * n * z.im) := by
  have h := sinIdentity ((Real.pi : ℂ) * (n : ℂ) * z)
  rw [mulIdentity_1444, mulIdentity_1188] at h
  have h2 : ‖sinInProof_2 n z‖ ^ 2 ≤ Real.cosh (Real.pi * n * z.im) ^ 2 := by
    rw [sinInProof_2, h, Real.cosh_sq]
    nlinarith [Real.sin_sq_le_one (Real.pi * n * z.re)]
  exact (sq_le_sq₀ (norm_nonneg _) (Real.cosh_pos _).le).1 h2

theorem hasDerivAtSin (n : ℕ) (t : ℂ) :
    HasDerivAt (sinInProof_2 n) (Complex.cos ((Real.pi : ℂ) * n * t) * ((Real.pi : ℂ) * n)) t := by
  have h : HasDerivAt (fun x : ℂ => (Real.pi : ℂ) * n * x) ((Real.pi : ℂ) * n) t := by
    simpa using (hasDerivAt_id' t).const_mul ((Real.pi : ℂ) * (n : ℂ))
  exact h.csin

theorem addIdentity_841 {p n : ℕ} (hn : n = 2 * p + 1) (t : ℂ) :
    (Real.pi : ℂ) * (n : ℂ) * (t + 1) = ((Real.pi : ℂ) * n * t + Real.pi) + (p : ℂ) * (2 * Real.pi) := by
  rw [hn]; push_cast; ring

theorem addEqIcc {p n : ℕ} (hn : n = 2 * p + 1) (t : ℂ) : sinInProof_2 n (t + 1) = - sinInProof_2 n t := by
  unfold sinInProof_2
  rw [addIdentity_841 hn, Complex.sin_add_nat_mul_two_pi, Complex.sin_add_pi]

theorem derivIdentity_11 {p n : ℕ} (hn : n = 2 * p + 1) (t : ℂ) :
    deriv (sinInProof_2 n) (t + 1) = - deriv (sinInProof_2 n) t := by
  rw [(hasDerivAtSin n (t + 1)).deriv, (hasDerivAtSin n t).deriv, addIdentity_841 hn,
    Complex.cos_add_nat_mul_two_pi, Complex.cos_add_pi]
  ring

theorem derivNeZero_5 {n : ℕ} (hn : 0 < n) {z : ℂ} (h : sinInProof_2 n z = 0) : deriv (sinInProof_2 n) z ≠ 0 := by
  rw [(hasDerivAtSin n z).deriv]
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  refine mul_ne_zero ?_ (mul_ne_zero hπ hn')
  intro hc
  have := Complex.sin_sq_add_cos_sq ((Real.pi : ℂ) * n * z)
  unfold sinInProof_2 at h
  rw [h, hc] at this; norm_num at this

theorem zIdentity_44 {n : ℕ} (hn : 0 < n) {z : ℂ} (h : sinInProof_2 n z = 0) :
    ∃ k : ℤ, z = (k : ℂ) / (n : ℂ) := by
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 h
  refine ⟨k, ?_⟩
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [eq_div_iff hn']
  apply mul_left_cancel₀ hπ
  linear_combination hk

theorem expStrictBound_11 : Real.exp Real.pi < 23.5 := by
  have h1 : Real.exp Real.pi < Real.exp 3.1416 := Real.exp_lt_exp.2 Real.pi_lt_d4
  have h2 : Real.exp 3.1416 = Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp 0.1416 := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; norm_num
  have h3 : Real.exp 0.1416 < 1 / (1 - 0.1416) :=
    Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)
  have h4 := Real.exp_one_lt_d9
  have h5 : 0 < Real.exp 1 := Real.exp_pos 1
  have h6Impl : 0 < Real.exp 0.1416 := Real.exp_pos _
  have h7 : Real.exp 1 * Real.exp 1 * Real.exp 1 < 2.7182818286 * 2.7182818286 * 2.7182818286 := by
    have := mul_lt_mul'' h4 h4 h5.le h5.le
    exact mul_lt_mul'' this h4 (by positivity) h5.le
  have h8Impl : Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp 0.1416 <
      2.7182818286 * 2.7182818286 * 2.7182818286 * (1 / (1 - 0.1416)) :=
    mul_lt_mul'' h7 h3 (by positivity) h6Impl.le
  rw [h2] at h1
  have : (2.7182818286 : ℝ) * 2.7182818286 * 2.7182818286 * (1 / (1 - 0.1416)) < 23.5 := by norm_num
  linarith

theorem coshBound : Real.cosh Real.pi ≤ 12 := by
  rw [Real.cosh_eq]
  have h1 := expStrictBound_11
  have h2 : Real.pi + 1 ≤ Real.exp Real.pi := Real.add_one_le_exp _
  have h3 : Real.exp (-Real.pi) * Real.exp Real.pi = 1 := by rw [← Real.exp_add]; simp
  have h4 : 0 < Real.exp (-Real.pi) := Real.exp_pos _
  have h5 : Real.exp (-Real.pi) ≤ 1 / 4 := by nlinarith [Real.pi_gt_three]
  linarith

end IsogenyEstimates.TranscendenceMethod.DerivSinhTheory

namespace IsogenyEstimates.TranscendenceMethod.DerivSinhTheory

open Complex Set Filter Topology Metric

theorem rangeExpLeExp {p n : ℕ} (hn : n = 2 * p + 1) (u : ℂ) :
    ‖rangeExp_3 p n u‖ ≤ n * Real.exp (2 * Real.pi * p * |u.im|) := by
  unfold rangeExp_3
  refine (norm_sum_le _ _).trans ?_
  have : ∀ i ∈ Finset.range n, ‖Complex.exp (2 * (Real.pi : ℂ) * I * (((i : ℤ) - p : ℤ) : ℂ) * u)‖
      ≤ Real.exp (2 * Real.pi * p * |u.im|) := by
    intro i hi
    have hi' : i < n := Finset.mem_range.1 hi
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.2
    have hreImpl : (2 * (Real.pi : ℂ) * I * (((i : ℤ) - p : ℤ) : ℂ) * u).re =
        -(2 * Real.pi * ((i : ℝ) - p) * u.im) := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hreImpl]
    have hm : |(i : ℝ) - p| ≤ p := by
      rw [abs_le]
      have : (i : ℝ) ≤ 2 * p := by
        have : i ≤ 2 * p := by omega
        exact_mod_cast this
      constructor <;> linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]
    have h1 : -(((i : ℝ) - p) * u.im) ≤ |((i : ℝ) - p) * u.im| := neg_le_abs _
    have h2 : |((i : ℝ) - p) * u.im| ≤ p * |u.im| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hm (abs_nonneg _)
    nlinarith [Real.pi_pos]
  refine (Finset.sum_le_sum this).trans ?_
  simp

theorem normLeExp_21 (φ : ℂ → ℂ) {p n : ℕ} (hn : n = 2 * p + 1) {ε : ℝ}
    (elimNode : ∀ j : ℕ, j < n → ‖φ ((j : ℂ) / (n : ℂ))‖ ≤ ε) (t : ℂ) :
    ‖rangeRangeExp φ p n t‖ ≤ n * ε * Real.exp (2 * Real.pi * p * |t.im|) := by
  have hn0Impl : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0Impl
  have hε : 0 ≤ ε := le_trans (norm_nonneg _) (elimNode 0 hn0Impl)
  unfold rangeRangeExp
  rw [norm_mul]
  have hE := Real.exp_pos (2 * Real.pi * p * |t.im|)
  have h1 : ‖∑ j ∈ Finset.range n, φ ((j : ℂ) / (n : ℂ)) * rangeExp_3 p n (t - (j : ℂ) / (n : ℂ))‖ ≤
      n * (ε * (n * Real.exp (2 * Real.pi * p * |t.im|))) := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ j ∈ Finset.range n, ‖φ ((j : ℂ) / (n : ℂ)) * rangeExp_3 p n (t - (j : ℂ) / (n : ℂ))‖ ≤
        ε * (n * Real.exp (2 * Real.pi * p * |t.im|)) := by
      intro j hj
      rw [norm_mul]
      have hk := rangeExpLeExp hn (t - (j : ℂ) / (n : ℂ))
      have himImpl : (t - (j : ℂ) / (n : ℂ)).im = t.im := by
        have : (j : ℂ) / (n : ℂ) = (((j : ℝ) / n : ℝ) : ℂ) := by push_cast; try rfl
        rw [this, Complex.sub_im, Complex.ofReal_im, sub_zero]
      rw [himImpl] at hk
      exact mul_le_mul (elimNode j (Finset.mem_range.1 hj)) hk (norm_nonneg _) hε
    refine (Finset.sum_le_sum this).trans ?_
    simp
  have h2 : ‖(1 : ℂ) / (n : ℂ)‖ = 1 / (n : ℝ) := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  rw [h2]
  calc 1 / (n : ℝ) * ‖∑ j ∈ Finset.range n, φ ((j : ℂ) / (n : ℂ)) * rangeExp_3 p n (t - (j : ℂ) / (n : ℂ))‖
      ≤ 1 / (n : ℝ) * (n * (ε * (n * Real.exp (2 * Real.pi * p * |t.im|)))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = n * ε * Real.exp (2 * Real.pi * p * |t.im|) := by field_simp

theorem subIdentity_133 (φ : ℂ → ℂ) {p n : ℕ} (hn : n = 2 * p + 1) {Y : ℝ} (hY : 0 ≤ Y)
    (hper : ∀ t : ℂ, |t.im| ≤ Y → φ (t + 1) = φ t) {z : ℂ} (hz : sinInProof_2 n z = 0) :
    φ z - rangeRangeExp φ p n z = 0 ∧ z.im = 0 := by
  have hn0Impl : 0 < n := by omega
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn0Impl.ne'
  obtain ⟨k, rfl⟩ := zIdentity_44 hn0Impl hz
  have hnz : (0 : ℤ) < n := by exact_mod_cast hn0Impl
  have hToNatEqToNatOfNonneg : (((k % n).toNat : ℕ) : ℤ) = k % n := Int.toNat_of_nonneg (Int.emod_nonneg _ hnz.ne')
  have hkkImpl : (k : ℂ) / n = (((k % n).toNat : ℕ) : ℂ) / n + ((k / n : ℤ) : ℂ) := by
    have h1 : ((k % n : ℤ) : ℂ) + (n : ℂ) * ((k / n : ℤ) : ℂ) = (k : ℂ) := by
      exact_mod_cast Int.emod_add_mul_ediv k n
    have h2 : ((((k % n).toNat : ℕ) : ℤ) : ℂ) = ((k % n : ℤ) : ℂ) := by rw [hToNatEqToNatOfNonneg]
    push_cast at h2
    rw [← h1, ← h2]; field_simp
  have himImpl : ((((k % n).toNat : ℕ) : ℂ) / n).im = 0 := by
    have : (((k % n).toNat : ℕ) : ℂ) / (n : ℂ) = (((((k % n).toNat : ℕ) : ℝ) / n : ℝ) : ℂ) := by
      push_cast; try rfl
    rw [this, Complex.ofReal_im]
  refine ⟨?_, ?_⟩
  · rw [toNatIdentity_10 φ hn0Impl k, hkkImpl, addIdentity_1156 hper _ _ (by rw [himImpl, abs_zero]; exact hY), sub_self]
  · have : (k : ℂ) / (n : ℂ) = (((k : ℝ) / n : ℝ) : ℂ) := by push_cast; try rfl
    rw [this, Complex.ofReal_im]

end IsogenyEstimates.TranscendenceMethod.DerivSinhTheory
