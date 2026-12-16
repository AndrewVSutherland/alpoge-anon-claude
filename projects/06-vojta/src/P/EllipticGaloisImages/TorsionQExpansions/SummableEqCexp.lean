module
public import P.EllipticGaloisImages.TorsionQExpansions.SummableEqCexp2

@[expose] public section

namespace Corollaries

open UpperHalfPlane Complex Real Filter Topology
open scoped MatrixGroups Manifold

private noncomputable def factorialZMod_2 (τ : ℍ) (w : ℂ) (mulIdentity_16 : ℕ × ℕ) : ℂ :=
  ((mulIdentity_16.2 + 1 : ℕ) : ℂ) *
    (cexp (2 * π * Complex.I * w) ^ (mulIdentity_16.2 + 1) +
      (cexp (2 * π * Complex.I * w))⁻¹ ^ (mulIdentity_16.2 + 1) - 2) *
    cexp (2 * π * Complex.I * τ) ^ ((mulIdentity_16.1 + 1) * (mulIdentity_16.2 + 1))

private noncomputable def cexpMulIdentity (τ : ℍ) (w : ℂ) : ℂ :=
  -(4 * (π : ℂ) ^ 2) * (1 / 12 +
    cexp (2 * π * Complex.I * w) / (1 - cexp (2 * π * Complex.I * w)) ^ 2 +
    ∑' mulIdentity_16 : ℕ × ℕ, factorialZMod_2 τ w mulIdentity_16)

private lemma cexpEqExp_5 (w : ℂ) :
    ‖cexp (2 * π * Complex.I * w)‖ = Real.exp (-(2 * π * w.im)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

private noncomputable def univImageCard (τ : ℍ) (mulIdentity_16 : ℕ × ℕ) : ℝ :=
  Real.exp (-(2 * π * τ.im)) ^ mulIdentity_16.1 *
    (4 * ((mulIdentity_16.2 + 1 : ℕ) : ℝ) * Real.exp (-(π * τ.im)) ^ (mulIdentity_16.2 + 1))

private lemma summableInProof_19 (τ : ℍ) : Summable (univImageCard τ) := by
  have hτ := τ.im_pos
  have hr : Real.exp (-(2 * π * τ.im)) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.2 (neg_neg_of_pos (mul_pos (mul_pos two_pos pi_pos) hτ))
  have hs : ‖Real.exp (-(π * τ.im))‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_zero]
    exact Real.exp_lt_exp.2 (neg_neg_of_pos (mul_pos pi_pos hτ))
  have hf := summable_geometric_of_lt_one (Real.exp_pos _).le hr
  have hg :
      Summable (fun k : ℕ => 4 * ((k + 1 : ℕ) : ℝ) * Real.exp (-(π * τ.im)) ^ (k + 1)) := by
    have h :=
      (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ 1 * Real.exp (-(π * τ.im)) ^ n) 1).2
        (summable_pow_mul_geometric_of_norm_lt_one 1 hs)
    refine (h.mul_left 4).congr fun k => ?_
    push_cast
    ring
  have h := Summable.mul_of_nonneg hf hg (fun _ => pow_nonneg (Real.exp_pos _).le _)
    (fun _ => by positivity)
  exact h

private lemma factorialZModLeFactorial (τ : ℍ) (w : ℂ) (h0 : 0 ≤ w.im) (h1 : w.im ≤ τ.im / 2)
    (mulIdentity_16 : ℕ × ℕ) : ‖factorialZMod_2 τ w mulIdentity_16‖ ≤ univImageCard τ mulIdentity_16 := by
  obtain ⟨n, k⟩ := mulIdentity_16
  have hτ := τ.im_pos
  have hu : ‖cexp (2 * π * Complex.I * w)‖ ≤ 1 := by
    rw [cexpEqExp_5, ← Real.exp_zero]
    exact Real.exp_le_exp.2 (by nlinarith [pi_pos])
  have hui : ‖(cexp (2 * π * Complex.I * w))⁻¹‖ ≤ Real.exp (π * τ.im) := by
    rw [norm_inv, cexpEqExp_5, ← Real.exp_neg, neg_neg]
    exact Real.exp_le_exp.2 (by nlinarith [pi_pos])
  have hE : 1 ≤ Real.exp (π * τ.im) := Real.one_le_exp (mul_pos pi_pos hτ).le
  have hq : ‖cexp (2 * π * Complex.I * τ)‖ = Real.exp (-(2 * π * τ.im)) := by
    rw [cexpEqExp_5, UpperHalfPlane.coe_im]
  have hr0 : 0 ≤ Real.exp (-(2 * π * τ.im)) := (Real.exp_pos _).le
  have hr1 : Real.exp (-(2 * π * τ.im)) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.2 (by nlinarith [pi_pos])
  have hmid :
      ‖cexp (2 * π * Complex.I * w) ^ (k + 1) + (cexp (2 * π * Complex.I * w))⁻¹ ^ (k + 1) - 2‖ ≤
        4 * Real.exp (π * τ.im) ^ (k + 1) := by
    have h1Impl := pow_le_one₀ (norm_nonneg _) hu (n := k + 1)
    have h2' := pow_le_pow_left₀ (norm_nonneg _) hui (k + 1)
    have h3Impl := one_le_pow₀ hE (n := k + 1)
    calc _ ≤ ‖cexp (2 * π * Complex.I * w) ^ (k + 1)‖ +
          ‖(cexp (2 * π * Complex.I * w))⁻¹ ^ (k + 1)‖ + ‖(2 : ℂ)‖ :=
          (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ 4 * Real.exp (π * τ.im) ^ (k + 1) := by
          rw [norm_pow, norm_pow, Complex.norm_ofNat]
          linarith
  have hs : Real.exp (-(π * τ.im)) = Real.exp (π * τ.im) * Real.exp (-(2 * π * τ.im)) := by
    rw [← Real.exp_add]
    ring_nf
  have hpowImpl : Real.exp (-(2 * π * τ.im)) ^ ((n + 1) * (k + 1)) ≤
      Real.exp (-(2 * π * τ.im)) ^ (k + 1) * Real.exp (-(2 * π * τ.im)) ^ n := by
    rw [show (n + 1) * (k + 1) = (k + 1) + n * (k + 1) by ring, pow_add]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hr0 hr1 (Nat.le_mul_of_pos_right n k.succ_pos)) (pow_nonneg hr0 _)
  simp only [factorialZMod_2, norm_mul, norm_pow, hq, Complex.norm_natCast]
  calc ((k + 1 : ℕ) : ℝ) * ‖cexp (2 * π * Complex.I * w) ^ (k + 1) +
        (cexp (2 * π * Complex.I * w))⁻¹ ^ (k + 1) - 2‖ *
          Real.exp (-(2 * π * τ.im)) ^ ((n + 1) * (k + 1))
      ≤ ((k + 1 : ℕ) : ℝ) * (4 * Real.exp (π * τ.im) ^ (k + 1)) *
        (Real.exp (-(2 * π * τ.im)) ^ (k + 1) * Real.exp (-(2 * π * τ.im)) ^ n) := by
        gcongr
    _ = univImageCard τ (n, k) := by
        rw [univImageCard, hs, mul_pow]
        ring

private lemma continuousGtFactorialZMod (τ : ℍ) (mulIdentity_16 : ℕ × ℕ) : Continuous fun w => factorialZMod_2 τ w mulIdentity_16 := by
  have hu : Continuous fun w : ℂ => cexp (2 * π * Complex.I * w) := by fun_prop
  have hi : Continuous fun w : ℂ => (cexp (2 * π * Complex.I * w))⁻¹ :=
    hu.inv₀ fun _ => Complex.exp_ne_zero _
  exact (continuous_const.mul (((hu.pow _).add (hi.pow _)).sub continuous_const)).mul
    continuous_const

theorem summableEqCexp (τ : ℍ) (z : ℂ) (h0 : 0 ≤ z.im) (h1 : z.im < τ.im)
    (hz : ∀ n : ℤ, z ≠ n) :
    Summable (fun mulIdentity_16 : ℕ × ℕ => ((mulIdentity_16.2 + 1 : ℕ) : ℂ) *
        (cexp (2 * π * Complex.I * z) ^ (mulIdentity_16.2 + 1) +
          (cexp (2 * π * Complex.I * z))⁻¹ ^ (mulIdentity_16.2 + 1) - 2) *
        cexp (2 * π * Complex.I * τ) ^ ((mulIdentity_16.1 + 1) * (mulIdentity_16.2 + 1))) ∧
    (periodPair_3 τ).weierstrassP z = -(4 * (π : ℂ) ^ 2) * (1 / 12 +
      cexp (2 * π * Complex.I * z) / (1 - cexp (2 * π * Complex.I * z)) ^ 2 +
      ∑' mulIdentity_16 : ℕ × ℕ, ((mulIdentity_16.2 + 1 : ℕ) : ℂ) *
        (cexp (2 * π * Complex.I * z) ^ (mulIdentity_16.2 + 1) +
          (cexp (2 * π * Complex.I * z))⁻¹ ^ (mulIdentity_16.2 + 1) - 2) *
        cexp (2 * π * Complex.I * τ) ^ ((mulIdentity_16.1 + 1) * (mulIdentity_16.2 + 1))) := by
  rcases h0.lt_or_eq with hpos | hzeroImpl
  · exact summableEqCexp_2 τ z hpos h1
  have hτ := τ.im_pos
  refine ⟨(summableInProof_19 τ).of_norm_bounded
    (factorialZModLeFactorial τ z h0 (by rw [← hzeroImpl]; positivity)), ?_⟩
  have hIntermediateFieldMembership : z ∉ (periodPair_3 τ).lattice := by
    intro hm
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 hm
    have himImpl := congrArg Complex.im hmn
    have hn : (n : ℝ) * τ.im = 0 := by simpa [periodPair_3, ← hzeroImpl] using himImpl
    have hn' : n = 0 := by exact_mod_cast (mul_eq_zero.1 hn).resolve_right hτ.ne'
    subst hn'
    exact hz m (by simpa [periodPair_3] using hmn.symm)
  have hu1 : cexp (2 * π * Complex.I * z) ≠ 1 := by
    intro h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
    apply hz n
    apply mul_left_cancel₀ Complex.two_pi_I_ne_zero
    rw [hn]
    ring
  have himImpl : ∀ t : ℝ, (z + (t : ℂ) * Complex.I).im = t := fun t => by simp [← hzeroImpl]
  have hw : Tendsto (fun t : ℝ => z + (t : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 z) := by
    have hc : Continuous (fun t : ℝ => z + (t : ℂ) * Complex.I) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have logHeightLeFinrank : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioc 0 (τ.im / 2) := Ioc_mem_nhdsGT (half_pos hτ)
  have hP : Tendsto (fun t : ℝ => (periodPair_3 τ).weierstrassP (z + (t : ℂ) * Complex.I)) (𝓝[>] 0)
      (𝓝 ((periodPair_3 τ).weierstrassP z)) :=
    ((periodPair_3 τ).differentiableOn_weierstrassP.continuousOn.continuousAt
      ((periodPair_3 τ).isClosed_lattice.isOpen_compl.mem_nhds hIntermediateFieldMembership)).tendsto.comp hw
  have hF :
      Tendsto (fun t : ℝ => cexpMulIdentity τ (z + (t : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 (cexpMulIdentity τ z)) := by
    have hu : Continuous fun w : ℂ => cexp (2 * π * Complex.I * w) := by fun_prop
    have h2 : ContinuousAt (fun w : ℂ => cexp (2 * π * Complex.I * w) /
        (1 - cexp (2 * π * Complex.I * w)) ^ 2) z :=
      hu.continuousAt.div ((continuous_const.sub hu).pow 2).continuousAt
        (pow_ne_zero 2 (sub_ne_zero.2 (Ne.symm hu1)))
    have h3 : Tendsto (fun t : ℝ => ∑' mulIdentity_16, factorialZMod_2 τ (z + (t : ℂ) * Complex.I) mulIdentity_16) (𝓝[>] 0)
        (𝓝 (∑' mulIdentity_16, factorialZMod_2 τ z mulIdentity_16)) := by
      refine tendsto_tsum_of_dominated_convergence
        (f := fun (t : ℝ) (mulIdentity_16 : ℕ × ℕ) => factorialZMod_2 τ (z + (t : ℂ) * Complex.I) mulIdentity_16)
        (summableInProof_19 τ)
        (fun mulIdentity_16 => ((continuousGtFactorialZMod τ mulIdentity_16).tendsto z).comp hw) ?_
      filter_upwards [logHeightLeFinrank] with t ht mulIdentity_16
      exact factorialZModLeFactorial τ (z + (t : ℂ) * Complex.I) (by rw [himImpl]; exact ht.1.le)
        (by rw [himImpl]; exact ht.2) mulIdentity_16
    exact ((tendsto_const_nhds.add (h2.tendsto.comp hw)).add h3).const_mul _
  refine tendsto_nhds_unique hP (hF.congr' ?_)
  filter_upwards [logHeightLeFinrank] with t ht
  exact ((summableEqCexp_2 τ _ (by rw [himImpl]; exact ht.1)
    (by rw [himImpl]; linarith [ht.2])).2).symm

end Corollaries
