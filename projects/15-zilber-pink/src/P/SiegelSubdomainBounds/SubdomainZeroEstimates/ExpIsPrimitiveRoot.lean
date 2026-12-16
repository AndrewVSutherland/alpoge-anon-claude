import Mathlib
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.DifferentiableOnVanishingIdeal

set_option autoImplicit false
namespace SiegelModularVarieties

open Complex Metric Finset

private noncomputable def rangeInProof_109 (L : ℕ) (ω z : ℂ) : ℂ :=
  (L : ℂ)⁻¹ * ∑ j ∈ range L, (z / ω) ^ j

private theorem rangeIdentity_239 {L : ℕ} {ζ ρ : ℂ} (hζ : IsPrimitiveRoot ζ L) (hρ : ρ ≠ 0)
    {k l : ℕ} (hk : k < L) (hl : l < L) :
    rangeInProof_109 L (ρ * ζ ^ l) (ρ * ζ ^ k) = if k = l then 1 else 0 := by
  have hValueNonneg_2 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hL : (L : ℂ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
  have hq : ρ * ζ ^ k / (ρ * ζ ^ l) = ζ ^ k / ζ ^ l := mul_div_mul_left _ _ hρ
  unfold rangeInProof_109
  rw [hq]
  split_ifs with existsDenCast
  · subst existsDenCast
    rw [div_self (pow_ne_zero _ hValueNonneg_2)]
    simp [hL]
  · have hNeInProof : ζ ^ k / ζ ^ l ≠ 1 := fun h =>
      existsDenCast (hζ.pow_inj hk hl ((div_eq_one_iff_eq (pow_ne_zero _ hValueNonneg_2)).1 h))
    have hpowImpl : (ζ ^ k / ζ ^ l) ^ L = 1 := by
      rw [div_pow, ← pow_mul, ← pow_mul, mul_comm k, mul_comm l, pow_mul, pow_mul, hζ.pow_eq_one]
      simp
    rw [geom_sum_eq hNeInProof, hpowImpl, sub_self, zero_div, mul_zero]

private theorem rangeLeB {L : ℕ} (hL : 0 < L) {ω z : ℂ} {B : ℝ}
    (hB : ∀ j < L, ‖z / ω‖ ^ j ≤ B) : ‖rangeInProof_109 L ω z‖ ≤ B := by
  unfold rangeInProof_109
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hsum : ‖∑ j ∈ range L, (z / ω) ^ j‖ ≤ L * B :=
    calc ‖∑ j ∈ range L, (z / ω) ^ j‖ ≤ ∑ j ∈ range L, ‖(z / ω) ^ j‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ range L, B := sum_le_sum fun j hj => by
          rw [norm_pow]; exact hB j (mem_range.1 hj)
      _ = L * B := by simp
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc (L : ℝ)⁻¹ * ‖∑ j ∈ range L, (z / ω) ^ j‖ ≤ (L : ℝ)⁻¹ * (L * B) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hL'.le)
    _ = B := by field_simp

private theorem countEqProd {U : Set ℂ} (hU : IsOpen U) (w : ℕ → ℂ) (n : ℕ)
    (hw : ∀ j < n, w j ∈ U) (hinj : ∀ i < n, ∀ j < n, w i = w j → i = j) (h : ℂ → ℂ)
    (hh : DifferentiableOn ℂ h U) (h0 : ∀ j < n, h (w j) = 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ ∀ z, h z = (∏ j ∈ range n, (z - w j)) * g z := by
  induction n with
  | zero => exact ⟨h, hh, fun z => by simp⟩
  | succ n ih =>
    obtain ⟨g, hg, hgzImpl⟩ := ih (fun j hj => hw j (by omega))
      (fun i hi j hj => hinj i (by omega) j (by omega)) (fun j hj => h0 j (by omega))
    have hprodImpl : (∏ j ∈ range n, (w n - w j)) ≠ 0 := by
      rw [prod_ne_zero_iff]
      intro j hj
      have hj' := mem_range.1 hj
      exact sub_ne_zero.2 fun e => by have := hinj n (by omega) j (by omega) e; omega
    have hgn : g (w n) = 0 := by
      have := hgzImpl (w n)
      rw [h0 n (by omega)] at this
      exact (mul_eq_zero.1 this.symm).resolve_left hprodImpl
    refine ⟨dslope g (w n), (Complex.differentiableOn_dslope (hU.mem_nhds (hw n (by omega)))).2 hg,
      fun z => ?_⟩
    have hd := sub_smul_dslope g (w n) z
    rw [smul_eq_mul, hgn, sub_zero] at hd
    rw [hgzImpl z, prod_range_succ, ← hd]
    ring

theorem expIsPrimitiveRoot : DifferentiableOnMetricCondition_4 := by
  intro f L ρ s ε hL hρ algebraMapInProof_151 hf hs hε z hz
  set ζ : ℂ := exp (2 * Real.pi * I / L) with aevalInProof_102
  have hζ : IsPrimitiveRoot ζ L := Complex.isPrimitiveRoot_exp L (by omega)
  have hIsPrimitiveRootEqPowOfCoprime : ‖ζ‖ = 1 := hζ.norm'_eq_one (by omega)
  have continuousInProof_99 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hLeTransIdentity_4 : ‖(ρ : ℂ)‖ = ρ := by rw [Complex.norm_real, Real.norm_of_nonneg hρ.le]
  set ω : ℕ → ℂ := fun l => (ρ : ℂ) * ζ ^ l with expInProof_161
  have hNormEqNormMul : ∀ l, ‖ω l‖ = ρ := fun l => by simp only [expInProof_161, norm_mul, norm_pow, hIsPrimitiveRootEqPowOfCoprime, hLeTransIdentity_4, one_pow, mul_one]
  have hNormEqBy_27 : ∀ l < L, ‖f (ω l)‖ ≤ ε := by
    intro l hl
    have := hε ⟨l, hl⟩
    have hex : ex (((l : ℕ) : ℂ) / (L : ℂ)) = ζ ^ l := by
      rw [ex, aevalInProof_102, ← Complex.exp_nat_mul]
      congr 1
      ring
    simpa [hex, expInProof_161] using this
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hNormEqBy_27 0 hL)
  set p : ℂ → ℂ := fun z => ∑ l ∈ range L, f (ω l) * rangeInProof_109 L (ω l) z with hSpanIdentity
  have hLatticeEqBy_5 : ∀ k < L, p (ω k) = f (ω k) := by
    intro k hk
    simp only [hSpanIdentity, expInProof_161]
    rw [sum_eq_single k]
    · rw [rangeIdentity_239 hζ continuousInProof_99 hk hk]; simp
    · intro l hl hlk
      rw [rangeIdentity_239 hζ continuousInProof_99 hk (mem_range.1 hl)]; simp [Ne.symm hlk]
    · intro hk'
      exact absurd (mem_range.2 hk) hk'
  have hpb : ∀ z B, 0 ≤ B → (∀ l < L, ‖rangeInProof_109 L (ω l) z‖ ≤ B) → ‖p z‖ ≤ L * ε * B := by
    intro z B hB0 hB
    calc ‖p z‖ ≤ ∑ l ∈ range L, ‖f (ω l) * rangeInProof_109 L (ω l) z‖ := norm_sum_le _ _
      _ ≤ ∑ _l ∈ range L, ε * B := sum_le_sum fun l hl => by
          rw [norm_mul]
          exact mul_le_mul (hNormEqBy_27 l (mem_range.1 hl)) (hB l (mem_range.1 hl)) (norm_nonneg _) hε0
      _ = L * ε * B := by simp; ring
  have hpd : Differentiable ℂ p := by
    simp only [hSpanIdentity, rangeInProof_109]
    fun_prop
  have hIIdentity : ∀ i < L, ∀ j < L, ω i = ω j → i = j := fun i hi j hj e =>
    hζ.pow_inj hi hj (mul_left_cancel₀ continuousInProof_99 e)
  obtain ⟨g, hg, hgzImpl⟩ := countEqProd isOpen_ball ω L
    (fun j _ => by rw [mem_ball_zero_iff, hNormEqNormMul]; linarith) hIIdentity (fun z => f z - p z)
    (hf.sub hpd.differentiableOn) (fun j hj => by simp only [hLatticeEqBy_5 j hj, sub_self])
  have hQ : ∀ z, ∏ j ∈ range L, (z - ω j) = z ^ L - (ρ : ℂ) ^ L := by
    intro z
    have e := congrArg (Polynomial.eval z) (X_pow_sub_C_eq_prod hζ hL (rfl : (ρ : ℂ) ^ L = _))
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_prod] at e
    rw [e]
    exact prod_congr rfl fun j _ => by rw [expInProof_161, mul_comm]
  have isIntegralIntermediateField_3 : ρ ^ L ≤ 1 / 2 := (pow_le_of_le_one hρ.le (by linarith) (by omega)).trans algebraMapInProof_151
  have hPowEqPowPos_42 : 0 < ρ ^ L := pow_pos hρ L
  have ha : 0 < ρ ^ (L - 1) := pow_pos hρ _
  have hgSImpl : ∀ t ∈ sphere (0 : ℂ) 1, ‖g t‖ ≤ 2 * (s + L * ε / ρ ^ (L - 1)) := by
    intro t ht
    rw [mem_sphere_zero_iff_norm] at ht
    have hft : ‖f t‖ ≤ s := hs t (by rw [mem_ball_zero_iff, ht]; norm_num)
    have hptImpl : ‖p t‖ ≤ L * ε * (1 / ρ) ^ (L - 1) := by
      refine hpb t _ (by positivity) fun l _ => rangeLeB hL fun j hj => ?_
      rw [norm_div, ht, hNormEqNormMul]
      exact pow_le_pow_right₀ (by rw [le_div_iff₀ hρ]; linarith) (by omega)
    have elimInProof_170 : 1 / 2 ≤ ‖t ^ L - (ρ : ℂ) ^ L‖ := by
      have := norm_sub_norm_le (t ^ L) ((ρ : ℂ) ^ L)
      rw [norm_pow, norm_pow, ht, hLeTransIdentity_4, one_pow] at this
      linarith
    have hfp : ‖f t - p t‖ ≤ s + L * ε / ρ ^ (L - 1) := by
      have := norm_sub_le (f t) (p t)
      rw [one_div, inv_pow, ← div_eq_mul_inv] at hptImpl
      linarith
    rw [hgzImpl t, hQ t, norm_mul] at hfp
    have := mul_le_mul_of_nonneg_right elimInProof_170 (norm_nonneg (g t))
    linarith
  have hzcImpl : z ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff]; linarith
  have hDerivInProof_3 : ‖g z‖ ≤ 2 * (s + L * ε / ρ ^ (L - 1)) :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      ((hg.mono ((closure_ball _ one_ne_zero).trans_subset
        (closedBall_subset_ball (by norm_num)))).diffContOnCl)
      (fun t ht => hgSImpl t (by rwa [frontier_ball _ one_ne_zero] at ht)) hzcImpl
  have hpz : ‖p z‖ ≤ L * ε * 1 :=
    hpb z 1 zero_le_one fun l _ => rangeLeB hL fun j _ =>
      pow_le_one₀ (norm_nonneg _) (by rw [norm_div, hNormEqNormMul, div_le_one hρ]; exact hz)
  have hQz : ‖z ^ L - (ρ : ℂ) ^ L‖ ≤ 2 * ρ ^ L := by
    have := norm_sub_le (z ^ L) ((ρ : ℂ) ^ L)
    rw [norm_pow, norm_pow, hLeTransIdentity_4] at this
    have := pow_le_pow_left₀ (norm_nonneg z) hz L
    linarith
  have hfz : ‖f z‖ ≤ ‖p z‖ + ‖z ^ L - (ρ : ℂ) ^ L‖ * ‖g z‖ := by
    have e : f z = p z + (z ^ L - (ρ : ℂ) ^ L) * g z := by rw [← hQ z, ← hgzImpl z]; ring
    rw [e]
    exact (norm_add_le _ _).trans (by rw [norm_mul])
  have hprodImpl : ‖z ^ L - (ρ : ℂ) ^ L‖ * ‖g z‖ ≤ 2 * ρ ^ L * (2 * (s + L * ε / ρ ^ (L - 1))) :=
    mul_le_mul hQz hDerivInProof_3 (norm_nonneg _) (by positivity)
  have hsplit : ρ ^ L = ρ ^ (L - 1) * ρ := by rw [← pow_succ]; congr 1; omega
  have hexpImpl : 2 * ρ ^ L * (2 * (s + L * ε / ρ ^ (L - 1))) = 4 * ρ ^ L * s + 4 * ρ * (L * ε) := by
    rw [hsplit]; field_simp; ring
  have hLogIdentity_49 : 0 ≤ (L : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε0
  nlinarith

end SiegelModularVarieties
