module
public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeightsCondition3

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.SummableExpNatMulIffHasDerivAtTsumTheory

open Matrix Complex

def arithmeticAbelianHeights_108 {g : ℕ} (n : Fin g → ℤ) : ℝ := ∑ i, ((n i : ℝ)) ^ 2

theorem valueNonneg_160 {g : ℕ} (n : Fin g → ℤ) : 0 ≤ arithmeticAbelianHeights_108 n :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem summableGtExp_12 {a : ℝ} (ha : 0 < a) :
    Summable fun n : ℤ => Real.exp (-(a * (n : ℝ) ^ 2)) := by
  have hg : Summable fun n : ℕ => Real.exp (-(a * (n : ℝ))) := by
    have := Real.summable_exp_nat_mul_iff.2 (neg_neg_of_pos ha)
    simpa [mul_comm, neg_mul, mul_neg] using this
  have hb : ∀ n : ℕ, Real.exp (-(a * ((n : ℤ) : ℝ) ^ 2)) ≤ Real.exp (-(a * (n : ℝ))) := by
    intro n
    apply Real.exp_le_exp.2
    have : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos n with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ n := by exact_mod_cast h
        nlinarith
    push_cast
    nlinarith
  apply Summable.of_nat_of_neg
  · exact hg.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hb
  · refine hg.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun n => ?_
    simpa using hb n

theorem prodGt_37 (φ : ℤ → ℝ) (h0 : ∀ n, 0 ≤ φ n) (hφ : Summable φ) :
    ∀ g : ℕ, Summable fun n : Fin g → ℤ => ∏ i, φ (n i)
  | 0 => Summable.of_finite
  | g + 1 => by
    have ih := prodGt_37 φ h0 hφ g
    rw [← (Fin.consEquiv (fun _ : Fin (g + 1) => ℤ)).summable_iff]
    have := hφ.mul_of_nonneg ih h0 (fun n => Finset.prod_nonneg fun i _ => h0 _)
    refine this.congr fun x => ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ]

theorem expGt_16 {g : ℕ} (p : ℕ) {a : ℝ} (ha : 0 < a) :
    Summable fun n : Fin g → ℤ => arithmeticAbelianHeights_108 n ^ p * Real.exp (-(a * arithmeticAbelianHeights_108 n)) := by
  have hs := (prodGt_37 _ (fun _ => (Real.exp_pos _).le)
    (summableGtExp_12 (half_pos ha)) g).mul_left ((p.factorial : ℝ) / (a / 2) ^ p)
  refine hs.of_nonneg_of_le (fun n => mul_nonneg (pow_nonneg (valueNonneg_160 n) _)
    (Real.exp_pos _).le) fun n => ?_
  have hS := valueNonneg_160 n
  have hprodImpl : ∏ i, Real.exp (-(a / 2 * ((n i : ℤ) : ℝ) ^ 2)) = Real.exp (-(a / 2 * arithmeticAbelianHeights_108 n)) := by
    rw [← Real.exp_sum, arithmeticAbelianHeights_108, Finset.mul_sum, Finset.sum_neg_distrib]
  rw [hprodImpl]
  have hf := Real.pow_div_factorial_le_exp (a / 2 * arithmeticAbelianHeights_108 n) (by positivity) p
  have hfp : (0 : ℝ) < p.factorial := by exact_mod_cast p.factorial_pos
  rw [div_le_iff₀ hfp, mul_pow] at hf
  have ha2Impl : 0 < (a / 2) ^ p := by positivity
  have e1 : Real.exp (-(a * arithmeticAbelianHeights_108 n)) * Real.exp (a / 2 * arithmeticAbelianHeights_108 n) =
      Real.exp (-(a / 2 * arithmeticAbelianHeights_108 n)) := by rw [← Real.exp_add]; ring_nf
  rw [div_mul_eq_mul_div, le_div_iff₀ ha2Impl]
  calc arithmeticAbelianHeights_108 n ^ p * Real.exp (-(a * arithmeticAbelianHeights_108 n)) * (a / 2) ^ p
      = ((a / 2) ^ p * arithmeticAbelianHeights_108 n ^ p) * Real.exp (-(a * arithmeticAbelianHeights_108 n)) := by ring
    _ ≤ (Real.exp (a / 2 * arithmeticAbelianHeights_108 n) * p.factorial) * Real.exp (-(a * arithmeticAbelianHeights_108 n)) :=
        mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le
    _ = p.factorial * Real.exp (-(a / 2 * arithmeticAbelianHeights_108 n)) := by rw [← e1]; ring

variable {g : ℕ}

def arithmeticAbelianHeights_128 (n : Fin g → ℤ) : Fin g → ℂ := fun j => (n j : ℂ)

def arithmeticAbelianHeights_103 (n : Fin g → ℤ) : Fin g → ℝ := fun j => (n j : ℝ)

def cexpInProof_10 (τ : Matrix (Fin g) (Fin g) ℂ) (n : Fin g → ℤ) : ℂ :=
  cexp (Real.pi * I * (arithmeticAbelianHeights_128 n ⬝ᵥ τ *ᵥ arithmeticAbelianHeights_128 n))

def expInProof_94 (M : ℕ) (b : Fin g → Fin M) (n : Fin g → ℤ) : ℂ :=
  cexp (2 * Real.pi * I * ∑ j, (n j : ℂ) * (((b j : ℕ) : ℂ) / M))

def arithmeticAbelianHeights_135 {M : ℕ} (hM : 0 < M) : Fin g → Fin M := fun _ => ⟨0, hM⟩

theorem powBoundInProof_472 (n : Fin g → ℤ) (i : Fin g) : ((n i : ℝ)) ^ 2 ≤ arithmeticAbelianHeights_108 n :=
  Finset.single_le_sum (f := fun i => ((n i : ℝ)) ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)

theorem powBoundAbsMul (n : Fin g → ℤ) (i j : Fin g) :
    |(n i : ℝ) * n j| ≤ arithmeticAbelianHeights_108 n := by
  have h1 := powBoundInProof_472 n i
  have h2 := powBoundInProof_472 n j
  rw [abs_mul]
  nlinarith [sq_nonneg (|(n i : ℝ)| - |(n j : ℝ)|), sq_abs (n i : ℝ), sq_abs (n j : ℝ)]

theorem dotProductMulVecEq (τ : Matrix (Fin g) (Fin g) ℂ) (n : Fin g → ℤ) :
    (arithmeticAbelianHeights_128 n ⬝ᵥ τ *ᵥ arithmeticAbelianHeights_128 n).im = arithmeticAbelianHeights_103 n ⬝ᵥ τ.map Complex.im *ᵥ arithmeticAbelianHeights_103 n := by
  simp [arithmeticAbelianHeights_128, arithmeticAbelianHeights_103, dotProduct, mulVec, Complex.im_sum, Finset.mul_sum]

theorem cexpEqExp (τ : Matrix (Fin g) (Fin g) ℂ) (n : Fin g → ℤ) :
    ‖cexpInProof_10 τ n‖ = Real.exp (-(Real.pi * (arithmeticAbelianHeights_103 n ⬝ᵥ τ.map Complex.im *ᵥ arithmeticAbelianHeights_103 n))) := by
  rw [cexpInProof_10, Complex.norm_exp, ← dotProductMulVecEq]
  congr 1
  simp [Complex.mul_re]

theorem expEqOne_6 (M : ℕ) (b : Fin g → Fin M) (n : Fin g → ℤ) :
    ‖expInProof_94 M b n‖ = 1 := by
  have : 2 * Real.pi * I * ∑ j, (n j : ℂ) * (((b j : ℕ) : ℂ) / M) =
      ((2 * Real.pi * ∑ j, (n j : ℝ) * ((b j : ℕ) / M) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [expInProof_94, this, Complex.norm_exp_ofReal_mul_I]

theorem powBoundInProof_1059 {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : MinCondition c τ) (n : Fin g → ℤ) :
    c ^ 2 * arithmeticAbelianHeights_108 n ≤ arithmeticAbelianHeights_103 n ⬝ᵥ τ.map Complex.im *ᵥ arithmeticAbelianHeights_103 n := by
  have h3 := h.2.2.1 (arithmeticAbelianHeights_103 n)
  refine le_trans ?_ h3
  rw [arithmeticAbelianHeights_108, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have := h.1 i
  simp only [arithmeticAbelianHeights_103]
  have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this (sq_nonneg (n i : ℝ))) hc.le
  linarith [show c ^ 2 * (n i : ℝ) ^ 2 = c * (c * (n i : ℝ) ^ 2) by ring]

theorem cexpIdentity_50 {M : ℕ} (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ)
    (b : Fin g → Fin M) :
    expInProof M τ (arithmeticAbelianHeights_135 hM, b) = ∑' n, cexpInProof_10 τ n * expInProof_94 M b n := by
  unfold expInProof expInProof_2
  congr 1
  funext n
  rw [cexpInProof_10, expInProof_94, ← Complex.exp_add]
  simp [arithmeticAbelianHeights_135, arithmeticAbelianHeights_128, dotProduct]
  rfl

theorem matrixEqMul_84 (v w : Fin g → ℂ) (i j : Fin g) :
    v ⬝ᵥ Matrix.single i j 1 *ᵥ w = v i * w j := by
  simp [dotProduct, mulVec, Matrix.single_apply, ite_and]

theorem addIdentity_1066 (τ : Matrix (Fin g) (Fin g) ℂ) (p : arithmeticAbelianHeights g) (t : ℂ)
    (n : Fin g → ℤ) :
    arithmeticAbelianHeights_128 n ⬝ᵥ (τ + t • matrixInProof_67 p) *ᵥ arithmeticAbelianHeights_128 n =
      arithmeticAbelianHeights_128 n ⬝ᵥ τ *ᵥ arithmeticAbelianHeights_128 n + t * (2 * (((n p.1.1 : ℝ) * n p.1.2 : ℝ) : ℂ)) := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    matrixInProof_67, Matrix.add_mulVec, dotProduct_add, matrixEqMul_84, matrixEqMul_84]
  simp only [arithmeticAbelianHeights_128]
  push_cast
  ring

theorem normGtExp {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : MinCondition c τ) {M : ℕ} (b : Fin g → Fin M) (n : Fin g → ℤ) :
    ‖cexpInProof_10 τ n * expInProof_94 M b n‖ ≤ Real.exp (-(Real.pi * c ^ 2 * arithmeticAbelianHeights_108 n)) := by
  rw [norm_mul, expEqOne_6, mul_one, cexpEqExp, Real.exp_le_exp]
  have := powBoundInProof_1059 hc h n
  nlinarith [Real.pi_pos]

theorem cexpIdentity_44 {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : MinCondition c τ) {M : ℕ} (hM : 0 < M) (b : Fin g → Fin M) (p : arithmeticAbelianHeights g) :
    derivExp M τ (arithmeticAbelianHeights_135 hM, b) p =
      ∑' n, (((n p.1.1 : ℝ) * n p.1.2 : ℝ) : ℂ) * (cexpInProof_10 τ n * expInProof_94 M b n) := by
  set N : (Fin g → ℤ) → ℝ := fun n => (n p.1.1 : ℝ) * n p.1.2 with hN
  set A : (Fin g → ℤ) → ℂ := fun n => Real.pi * I * (arithmeticAbelianHeights_128 n ⬝ᵥ τ *ᵥ arithmeticAbelianHeights_128 n) with hA
  set B : (Fin g → ℤ) → ℂ := fun n => Real.pi * I * (2 * (N n : ℂ)) with hB
  set F : (Fin g → ℤ) → ℂ → ℂ := fun n t => cexp (A n + B n * t) * expInProof_94 M b n with hF
  set F' : (Fin g → ℤ) → ℂ → ℂ := fun n t => cexp (A n + B n * t) * B n * expInProof_94 M b n
    with hF'
  have hfunImpl : (fun t : ℂ => expInProof M (τ + t • matrixInProof_67 p) (arithmeticAbelianHeights_135 hM, b)) =
      fun t => ∑' n, F n t := by
    funext t
    rw [cexpIdentity_50]
    congr 1
    funext n
    simp only [hF, hA, hB, hN, cexpInProof_10, addIdentity_1066]
    congr 2
    ring
  set r : ℝ := c ^ 2 / 4 with hr
  have hr0 : 0 < r := by positivity
  have hderiv : ∀ n, ∀ y ∈ Metric.ball (0 : ℂ) r, HasDerivAt (F n) (F' n y) y := by
    intro n y _
    have := (((hasDerivAt_id y).const_mul (B n)).const_add (A n)).cexp.mul_const (expInProof_94 M b n)
    simpa [hF, hF'] using this
  have hbound : ∀ n, ∀ y ∈ Metric.ball (0 : ℂ) r, ‖F' n y‖ ≤
      2 * Real.pi * (arithmeticAbelianHeights_108 n ^ 1 * Real.exp (-(Real.pi * c ^ 2 / 2 * arithmeticAbelianHeights_108 n))) := by
    intro n y hy
    rw [mem_ball_zero_iff] at hy
    have hNle : |N n| ≤ arithmeticAbelianHeights_108 n := powBoundAbsMul n _ _
    have hlowImpl := powBoundInProof_1059 hc h n
    have hAbsImLeNormIdentity : |y.im| ≤ r := (Complex.abs_im_le_norm y).trans hy.le
    have hnB : ‖B n‖ = 2 * Real.pi * |N n| := by
      simp [hB, Complex.norm_real, abs_of_pos Real.pi_pos]
      ring
    have hreImpl : (A n + B n * y).re = -(Real.pi * (arithmeticAbelianHeights_103 n ⬝ᵥ τ.map Complex.im *ᵥ arithmeticAbelianHeights_103 n)) -
        2 * Real.pi * N n * y.im := by
      rw [← dotProductMulVecEq]
      simp [hA, hB, Complex.mul_re, Complex.mul_im]
      ring
    rw [hF', norm_mul, norm_mul, expEqOne_6, mul_one, Complex.norm_exp, hreImpl, hnB]
    have hexpImpl : Real.exp (-(Real.pi * (arithmeticAbelianHeights_103 n ⬝ᵥ τ.map Complex.im *ᵥ arithmeticAbelianHeights_103 n)) -
        2 * Real.pi * N n * y.im) ≤ Real.exp (-(Real.pi * c ^ 2 / 2 * arithmeticAbelianHeights_108 n)) := by
      rw [Real.exp_le_exp]
      have h1 : -(N n * y.im) ≤ |N n| * r := by
        have := abs_mul (N n) y.im
        have := neg_abs_le (N n * y.im)
        nlinarith [abs_nonneg (N n), abs_nonneg y.im]
      have h2 : |N n| * r ≤ arithmeticAbelianHeights_108 n * r := mul_le_mul_of_nonneg_right hNle hr0.le
      rw [hr] at h2
      have h3 := mul_le_mul_of_nonneg_left hlowImpl Real.pi_pos.le
      have h4 := mul_le_mul_of_nonneg_left (h1.trans h2) Real.pi_pos.le
      nlinarith [Real.pi_pos]
    rw [pow_one]
    calc Real.exp (-(Real.pi * (arithmeticAbelianHeights_103 n ⬝ᵥ τ.map Complex.im *ᵥ arithmeticAbelianHeights_103 n)) - 2 * Real.pi * N n * y.im)
          * (2 * Real.pi * |N n|)
        ≤ Real.exp (-(Real.pi * c ^ 2 / 2 * arithmeticAbelianHeights_108 n)) * (2 * Real.pi * arithmeticAbelianHeights_108 n) :=
          mul_le_mul hexpImpl (by nlinarith [Real.pi_pos]) (by positivity) (Real.exp_pos _).le
      _ = _ := by ring
  have hsum : Summable fun n : Fin g → ℤ => 2 * Real.pi *
      (arithmeticAbelianHeights_108 n ^ 1 * Real.exp (-(Real.pi * c ^ 2 / 2 * arithmeticAbelianHeights_108 n))) :=
    (expGt_16 1 (by positivity)).mul_left _
  have hzeroImpl : ∀ n, F n 0 = cexpInProof_10 τ n * expInProof_94 M b n := by
    intro n; simp [hF, hA, cexpInProof_10]
  have hs0 : Summable fun n => F n 0 := by
    refine Summable.of_norm_bounded (expGt_16 0 (a := Real.pi * c ^ 2) (by positivity))
      fun n => ?_
    rw [hzeroImpl, pow_zero, one_mul]
    exact normGtExp hc h b n
  have hd := hasDerivAt_tsum_of_isPreconnected hsum Metric.isOpen_ball
    (convex_ball (0 : ℂ) r).isPreconnected hderiv hbound (Metric.mem_ball_self hr0) hs0
    (Metric.mem_ball_self hr0)
  rw [derivExp, hfunImpl, hd.deriv, ← tsum_div_const]
  congr 1
  funext n
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) I_ne_zero
    exact_mod_cast Real.pi_ne_zero
  rw [div_eq_iff hpi]
  simp only [hF', hB, hA, cexpInProof_10, mul_zero, add_zero]
  ring

theorem cexpIdentity_40 {M : ℕ} (hM : 0 < M) (d : ℤ) :
    ∑ β : Fin M, cexp (2 * Real.pi * I * (d * ((β : ℕ) : ℂ) / M)) =
      if (M : ℤ) ∣ d then (M : ℂ) else 0 := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  set ζ : ℂ := cexp (2 * Real.pi * I * (d / M)) with hζ
  have hpowImpl : ∀ β : ℕ, cexp (2 * Real.pi * I * (d * (β : ℂ) / M)) = ζ ^ β := by
    intro β
    rw [hζ, ← Complex.exp_nat_mul]
    congr 1
    ring
  simp only [hpowImpl]
  rw [Fin.sum_univ_eq_sum_range (fun β => ζ ^ β)]
  split_ifs with hd
  · obtain ⟨e, he⟩ := hd
    have : ζ = 1 := by
      rw [hζ, he]
      push_cast
      rw [show 2 * (Real.pi : ℂ) * I * (M * e / M) = e * (2 * Real.pi * I) by field_simp]
      exact Complex.exp_int_mul_two_pi_mul_I e
    simp [this]
  · have h1 : ζ ≠ 1 := by
      intro h1
      rw [hζ, Complex.exp_eq_one_iff] at h1
      obtain ⟨e, he⟩ := h1
      apply hd
      refine ⟨e, ?_⟩
      have h2 : (d : ℂ) = M * e := by
        have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by
          refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) I_ne_zero
          exact_mod_cast Real.pi_ne_zero
        field_simp at he
        linear_combination he
      exact_mod_cast h2
    have h3 : ζ ^ M = 1 := by
      rw [hζ, ← Complex.exp_nat_mul,
        show (M : ℂ) * (2 * Real.pi * I * (d / M)) = d * (2 * Real.pi * I) by field_simp]
      exact Complex.exp_int_mul_two_pi_mul_I d
    rw [geom_sum_eq h1, h3, sub_self, zero_div]

theorem zModEqFinrank {M : ℕ} (hM : 0 < M) (k n : Fin g → ℤ) :
    ∑ b : Fin g → Fin M, cexp (-(2 * Real.pi * I * ∑ j, (k j : ℂ) * (((b j : ℕ) : ℂ) / M))) *
        expInProof_94 M b n = if ∀ j, (M : ℤ) ∣ n j - k j then (M : ℂ) ^ g else 0 := by
  have h1 : ∀ b : Fin g → Fin M,
      cexp (-(2 * Real.pi * I * ∑ j, (k j : ℂ) * (((b j : ℕ) : ℂ) / M))) * expInProof_94 M b n =
        ∏ j, cexp (2 * Real.pi * I * (((n j - k j : ℤ) : ℂ) * ((b j : ℕ) : ℂ) / M)) := by
    intro b
    rw [expInProof_94, ← Complex.exp_add, ← Complex.exp_sum]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  simp only [h1]
  rw [← Fintype.prod_sum (fun j (β : Fin M) =>
    cexp (2 * Real.pi * I * (((n j - k j : ℤ) : ℂ) * ((β : ℕ) : ℂ) / M)))]
  simp only [cexpIdentity_40 hM]
  rw [Finset.prod_ite_zero]
  simp

def elimInProof_91 (t : Option (arithmeticAbelianHeights g)) (n : Fin g → ℤ) : ℂ :=
  t.elim 1 fun p => (((n p.1.1 : ℝ) * n p.1.2 : ℝ) : ℂ)

def elimInProof_78 {M : ℕ} (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → Fin M)
    (t : Option (arithmeticAbelianHeights g)) : ℂ :=
  t.elim (expInProof M τ (arithmeticAbelianHeights_135 hM, b)) fun p => derivExp M τ (arithmeticAbelianHeights_135 hM, b) p

def cexpInProof_12 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (k : Fin g → ℤ)
    (b : Fin g → Fin M) : ℂ :=
  cexp (-(Real.pi * I * (arithmeticAbelianHeights_128 k ⬝ᵥ τ *ᵥ arithmeticAbelianHeights_128 k))) / (M : ℂ) ^ g *
    cexp (-(2 * Real.pi * I * ∑ j, (k j : ℂ) * (((b j : ℕ) : ℂ) / M)))

def elimCexp_3 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (k : Fin g → ℤ)
    (t : Option (arithmeticAbelianHeights g)) : ℂ :=
  ∑' m : Fin g → ℤ, elimInProof_91 t (k + (M : ℤ) • m) *
    (cexpInProof_10 τ (k + (M : ℤ) • m) * cexp (-(Real.pi * I * (arithmeticAbelianHeights_128 k ⬝ᵥ τ *ᵥ arithmeticAbelianHeights_128 k))))

theorem elimLeAdd_2 (t : Option (arithmeticAbelianHeights g)) (n : Fin g → ℤ) :
    ‖elimInProof_91 t n‖ ≤ 1 + arithmeticAbelianHeights_108 n := by
  cases t with
  | none => simp [elimInProof_91, valueNonneg_160]
  | some p =>
    simp only [elimInProof_91, Option.elim, Complex.norm_real, Real.norm_eq_abs]
    linarith [powBoundAbsMul n p.1.1 p.1.2]

theorem summableGtElim_3 {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : MinCondition c τ) {M : ℕ} (b : Fin g → Fin M) (t : Option (arithmeticAbelianHeights g)) :
    Summable fun n => elimInProof_91 t n * (cexpInProof_10 τ n * expInProof_94 M b n) := by
  have ha : 0 < Real.pi * c ^ 2 := by positivity
  refine Summable.of_norm_bounded ((expGt_16 0 ha).add (expGt_16 1 ha))
    fun n => ?_
  rw [norm_mul]
  calc ‖elimInProof_91 t n‖ * ‖cexpInProof_10 τ n * expInProof_94 M b n‖
      ≤ (1 + arithmeticAbelianHeights_108 n) * Real.exp (-(Real.pi * c ^ 2 * arithmeticAbelianHeights_108 n)) :=
        mul_le_mul (elimLeAdd_2 t n) (normGtExp hc h b n) (norm_nonneg _)
          (by linarith [valueNonneg_160 n])
    _ = _ := by ring

theorem elimIdentity_111 {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : MinCondition c τ) {M : ℕ} (hM : 0 < M) (b : Fin g → Fin M)
    (t : Option (arithmeticAbelianHeights g)) :
    elimInProof_78 hM τ b t = ∑' n, elimInProof_91 t n * (cexpInProof_10 τ n * expInProof_94 M b n) := by
  cases t with
  | none => simp [elimInProof_78, elimInProof_91, cexpIdentity_50]
  | some p => exact cexpIdentity_44 hc h hM b p

theorem cexpEqElimCexp {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : MinCondition c τ) {M : ℕ} (hM : 0 < M) (k : Fin g → ℤ) (t : Option (arithmeticAbelianHeights g)) :
    ∑ b, cexpInProof_12 M τ k b * elimInProof_78 hM τ b t = elimCexp_3 M τ k t := by
  have hM' : (M : ℂ) ^ g ≠ 0 := pow_ne_zero _ (by exact_mod_cast hM.ne')
  set C : ℂ := cexp (-(Real.pi * I * (arithmeticAbelianHeights_128 k ⬝ᵥ τ *ᵥ arithmeticAbelianHeights_128 k))) with hC
  simp only [elimIdentity_111 hc h hM]
  simp only [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun b _ => (summableGtElim_3 hc h b t).mul_left _]
  have h1 : ∀ n, ∑ b, cexpInProof_12 M τ k b * (elimInProof_91 t n * (cexpInProof_10 τ n * expInProof_94 M b n))
      = if ∀ j, (M : ℤ) ∣ n j - k j then elimInProof_91 t n * (cexpInProof_10 τ n * C) else 0 := by
    intro n
    have h2 : ∑ b, cexpInProof_12 M τ k b * (elimInProof_91 t n * (cexpInProof_10 τ n * expInProof_94 M b n)) =
        elimInProof_91 t n * cexpInProof_10 τ n * (C / (M : ℂ) ^ g) *
          ∑ b : Fin g → Fin M, cexp (-(2 * Real.pi * I * ∑ j, (k j : ℂ) * (((b j : ℕ) : ℂ) / M))) *
            expInProof_94 M b n := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [cexpInProof_12, hC]
      ring
    rw [h2, zModEqFinrank hM]
    split_ifs
    · field_simp
    · simp
  simp only [h1]
  have hinj : Function.Injective fun m : Fin g → ℤ => k + (M : ℤ) • m := by
    intro m m' hm
    funext j
    have := congrFun hm j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_right_inj] at this
    exact mul_left_cancel₀ (by exact_mod_cast hM.ne') this
  rw [elimCexp_3, ← hinj.tsum_eq]
  · refine tsum_congr fun m => ?_
    have hd : ∀ j, (M : ℤ) ∣ (k + (M : ℤ) • m) j - k j := fun j => ⟨m j, by simp⟩
    simp only [hd, implies_true, ite_true, hC]
  · intro n hn
    rw [Function.mem_support] at hn
    by_cases hd : ∀ j, (M : ℤ) ∣ n j - k j
    · refine ⟨fun j => (n j - k j) / M, ?_⟩
      funext j
      simp [Int.mul_ediv_cancel' (hd j)]
    · simp only [hd, ite_false, ne_eq, not_true_eq_false] at hn

end Arithmetic.AbelianHeights.SummableExpNatMulIffHasDerivAtTsumTheory
