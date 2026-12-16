import P.ArithmeticHyperbolicity.ModelsAndBlowups.HyperbolicFiniteCondition
import P.ArithmeticHyperbolicity.ModelsAndBlowups.Subst
import P.ArithmeticHyperbolicity.ModelsAndBlowups.ToAffinePoint

noncomputable section

open MvPolynomial Finset

namespace Arithmetic.Hyperbolic

namespace LeSqrtOfSqLeEqTheory

theorem xLeRange_2 {d : ℕ} (hd : 0 < d) {x ρ : ℝ} (c : ℕ → ℝ) (hρ : 0 ≤ ρ)
    (hc : ∀ r, 0 ≤ c r) (h : x ^ d ≤ ∑ r ∈ range d, c r * ρ ^ (d - r) * x ^ r) :
    x ≤ (1 + ∑ r ∈ range d, c r) * ρ := by
  by_contra hlt
  replace hlt := not_le.mp hlt
  have hsum : 0 ≤ ∑ r ∈ range d, c r := sum_nonneg fun r _ => hc r
  have aevalInProof_83 : ρ ≤ x := by nlinarith
  have hx0 : 0 < x := lt_of_le_of_lt (by positivity) hlt
  have key : ∀ r ∈ range d, c r * ρ ^ (d - r) * x ^ r ≤ c r * ρ * x ^ (d - 1) := by
    intro r hr
    have hr' : r < d := mem_range.mp hr
    obtain ⟨s, hs⟩ : ∃ s, d - r = s + 1 := ⟨d - r - 1, by omega⟩
    have hd1Impl : d - 1 = s + r := by omega
    rw [hs, hd1Impl, pow_succ, pow_add, mul_assoc, mul_assoc, mul_assoc]
    gcongr (c r) * ?_
    · exact hc r
    rw [← mul_assoc, mul_comm (ρ ^ s) ρ, mul_assoc]
    gcongr
  have h2 : ∑ r ∈ range d, c r * ρ ^ (d - r) * x ^ r ≤ (∑ r ∈ range d, c r) * ρ * x ^ (d - 1) := by
    rw [sum_mul, sum_mul]
    exact sum_le_sum key
  have h3 : (∑ r ∈ range d, c r) * ρ < x := by nlinarith
  have h4 : (∑ r ∈ range d, c r) * ρ * x ^ (d - 1) < x * x ^ (d - 1) :=
    mul_lt_mul_of_pos_right h3 (pow_pos hx0 _)
  have h5 : x * x ^ (d - 1) = x ^ d := by
    rw [← pow_succ']
    congr 1
    omega
  linarith

variable {k κ : Type} [Field k] [Algebra k ℂ]

def l1InProof (H : MvPolynomial κ k) : ℝ := ∑ m ∈ H.support, ‖algebraMap k ℂ (H.coeff m)‖

theorem valueNonneg_74 (H : MvPolynomial κ k) : 0 ≤ l1InProof H :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem aevalLeSupport [Finite κ] {H : MvPolynomial κ k} {e : ℕ} (hH : H.IsHomogeneous e)
    (y : κ → ℂ) {ρ : ℝ} (hy : ∀ j, ‖y j‖ ≤ ρ) : ‖aeval y H‖ ≤ l1InProof H * ρ ^ e := by
  have := Fintype.ofFinite κ
  rw [aeval_def, eval₂_eq', l1InProof, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
  rw [norm_mul, norm_prod]
  gcongr
  have hdegImpl : ∑ i, m i = e := by
    have := hH (mem_support_iff.mp hm)
    rw [← this, Finsupp.weight_apply, Finsupp.sum_fintype]
    · simp
    · simp
  calc ∏ i, ‖y i ^ m i‖ ≤ ∏ i, ρ ^ m i := by
        gcongr with i
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hy i) _
    _ = ρ ^ e := by rw [prod_pow_eq_pow_sum, hdegImpl]

end LeSqrtOfSqLeEqTheory

open LeSqrtOfSqLeEqTheory in
theorem evalIdentityRange : ArithmeticHyperbolicCondition_41 := by
  intro _ k K κ _ _ _ _ _ n ξ t Δ Z F G hZImpl hdom
  obtain ⟨d, H, hd, hH, heq⟩ := hdom.evalIdentity_32
  set c : ℕ → ℝ := fun r => l1InProof (H r)
  refine ⟨((1 + ∑ r ∈ range d, c r)) ^ 2, fun p hp => ?_⟩
  set y : κ → ℂ := fun j => derivationInProof_2 (polynomialMvPolynomial_8 (G j)) p
  set x : ℂ := derivationInProof_2 (polynomialMvPolynomial_8 F) p
  set S : Polynomial (MvPolynomial (Fin n) k) := F ^ d + ∑ r ∈ range d, aeval G (H r) * F ^ r
  have hvalImpl : polynomialMvPolynomial_11 ξ t S = 0 := by
    have hcomp : ∀ r, polynomialMvPolynomial_11 ξ t (aeval G (H r)) = aeval (fun j => subalgebraMetric ξ t (G j)) (H r) := by
      intro r
      rw [aeval_def, aeval_def, eval₂_comp_left]
      congr 1
      ext a
      simp [polynomialMvPolynomial_11]
    simp only [S, map_add, map_sum, map_mul, map_pow, hcomp, subalgebraMetricIdentity]
    exact heq
  have hptImpl : toAffinePoint_14 p S = 0 := hZImpl.valueEqZero_232 hvalImpl hp
  have hAevalIdentity_233 : ∀ r, toAffinePoint_14 p (aeval G (H r)) = aeval y (H r) := by
    intro r
    rw [aeval_def, aeval_def, eval₂_comp_left]
    congr 1
    · ext a
      simp [toAffinePoint_14]
    · funext j
      exact derivationIdentity_3 p (G j)
  have heqp : x ^ d + ∑ r ∈ range d, aeval y (H r) * x ^ r = 0 := by
    simpa only [S, map_add, map_sum, map_mul, map_pow, hAevalIdentity_233, derivationIdentity_3] using hptImpl
  set ρ : ℝ := Real.sqrt (detIdentity y)
  have kInProof : 0 ≤ ρ := Real.sqrt_nonneg _
  have hContDiffEqContDiffId : 0 ≤ detIdentity y := sum_nonneg fun _ _ => by positivity
  have hy : ∀ j, ‖y j‖ ≤ ρ := by
    intro j
    apply Real.le_sqrt_of_sq_le
    exact single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun _ _ => by positivity) (mem_univ j)
  have hbound : ‖x‖ ^ d ≤ ∑ r ∈ range d, c r * ρ ^ (d - r) * ‖x‖ ^ r := by
    have : x ^ d = -∑ r ∈ range d, aeval y (H r) * x ^ r := eq_neg_of_add_eq_zero_left heqp
    rw [← norm_pow, this, norm_neg]
    refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
    rw [norm_mul, norm_pow]
    gcongr
    exact aevalLeSupport (hH r) y hy
  have oneLeExpExp := xLeRange_2 hd c kInProof (fun r => valueNonneg_74 _) hbound
  calc ‖x‖ ^ 2 ≤ ((1 + ∑ r ∈ range d, c r) * ρ) ^ 2 := by gcongr
    _ = (1 + ∑ r ∈ range d, c r) ^ 2 * detIdentity y := by rw [mul_pow, Real.sq_sqrt hContDiffEqContDiffId]

end Arithmetic.Hyperbolic
