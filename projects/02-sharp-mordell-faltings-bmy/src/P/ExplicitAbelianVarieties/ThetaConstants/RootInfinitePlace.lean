import P.ExplicitAbelianVarieties.ThetaHeightBounds.PeriodEven

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open MvPolynomial Matrix

theorem hasDerivAtGtMvPolynomial {σ : Type} [Fintype σ] {x : ℝ → σ → ℂ} {x' : σ → ℂ} {t : ℝ}
    (hx : ∀ v, HasDerivAt (fun s => x s v) (x' v) t) (Q : MvPolynomial σ ℂ) :
    HasDerivAt (fun s => eval (x s) Q) (∑ v, eval (x t) (pderiv v Q) * x' v) t := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C c => simpa using hasDerivAt_const t c
  | add p q hp hq => simpa [add_mul, Finset.sum_add_distrib] using hp.fun_add hq
  | mul_X p v hp =>
    simp only [map_mul, eval_X]
    convert hp.fun_mul (hx v) using 1
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, eval_X, add_mul,
      Finset.sum_add_distrib,
      Finset.sum_mul]
    rw [Finset.sum_eq_single v (fun u _ hu => by simp [hu.symm]) (by simp), add_comm]
    simp only [Pi.single_eq_same, map_one, mul_one]
    exact congrArg (· + _) (Finset.sum_congr rfl fun u _ => by ring)

theorem mvPolynomialIdentity_5 {σ : Type} {k : ℕ} {Q : MvPolynomial σ ℂ}
    (hQ : Q.IsHomogeneous k) (c : ℂ)
    (x : σ → ℂ) : eval (c • x) Q = c ^ k * eval x Q := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have e : ∑ v ∈ d.support, d v = k := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hQ (mem_support_iff.1 hd)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, e]
  ring

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}

theorem addGt_20 (h : IsSymmPosDefCondition Ω) (a : FinInProof ν) (i : ν) :
    HasDerivAt (fun s : ℂ => ∑' l : ν → ℤ, expInProof_3 ((fun i => (l i : ℂ) + a.1 i) ⬝ᵥ Ω *ᵥ (fun i =>
      (l i : ℂ) + a.1 i) +
      (fun i => 2 * (l i : ℂ) + a.1 i) ⬝ᵥ explicitBounds_5 a.2 + 2 * ((l i : ℂ) + a.1 i) * s))
      (2 * Real.pi * Complex.I * elimInProof_18 Ω a (some i)) 0 := by
  obtain ⟨c, c₀, hc⟩ := sumBound_14 h.2
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (f := fun s => expInProof_3 (explicitBounds_5 a.1 ⬝ᵥ explicitBounds_3 Ω a + 2 * a.1 i * s))
    (differentiableExp.continuous.comp (by fun_prop)).continuousOn
  set f : (ν → ℤ) → ℂ → ℂ :=
    fun l s => expInProof_3 ((fun i => (l i : ℂ) + a.1 i) ⬝ᵥ Ω *ᵥ (fun i => (l i : ℂ) + a.1 i) +
      (fun i => 2 * (l i : ℂ) + a.1 i) ⬝ᵥ explicitBounds_5 a.2 + 2 * ((l i : ℂ) + a.1 i) * s) with hf
  have d : ∀ l s, HasDerivAt (f l) (Real.pi * Complex.I * (2 * ((l i : ℂ) + a.1 i) * 1) * f l s)
    s := fun l s =>
    hasDerivAtGtExp (((hasDerivAt_id s).const_mul _).const_add _)
  have hu := (expGt_3 (n := ν)).mul_left
    (B * Real.exp (Real.pi * ((2 * (‖explicitBounds_3 Ω a‖ + 1) + 1) ^ 2 / (4 * (c / 2)))))
  have bound : ∀ l, ∀ s ∈ Metric.ball (0 : ℂ) 1, ‖f l s‖ ≤ B * Real.exp (Real.pi *
      ((2 * (‖explicitBounds_3 Ω a‖ + 1) + 1) ^ 2 / (4 * (c / 2)))) * Real.exp (-∑ i, |(l i : ℝ)|) :=
        fun l s hs => by
    have e : f l s = expInProof_3 (explicitBounds_5 a.1 ⬝ᵥ explicitBounds_3 Ω a + 2 * a.1 i * s) *
        expInProof_3 ((fun i => (l i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i =>
          (l i : ℂ)) + 2 • (explicitBounds_3 Ω a + Pi.single i s))) := by
      rw [hf, ← expIdentity_4]
      simp only [szpiroConjectureEqRoot h.1 a fun i => l i, two_smul, dotProduct_add, dotProduct_single]
      congr 1
      ring
    have hs' := hB s (Metric.ball_subset_closedBall hs)
    rw [e, norm_mul, mul_assoc B]
    refine mul_le_mul hs' (normLeExp_2 (Y := Ω.map Complex.im) (by
      positivity) (fun y => ?_) (fun u v => ?_)
      (fun u => ?_) l) (norm_nonneg _) ((norm_nonneg _).trans hs')
    · rw [show 2 * (c / 2) = c by ring]
      exact hc y
    · simpa using (half_pos c₀).le
    · refine (Complex.abs_im_le_norm _).trans ((norm_le_pi_norm _ u).trans
        ((norm_add_le _ _).trans ?_))
      rw [Pi.norm_single]
      exact add_le_add_right (mem_ball_zero_iff.1 hs).le _
  have d' : ∀ l, DifferentiableOn ℂ (f l) (Metric.ball 0 1) := fun l s _ =>
    (d l s).differentiableAt.differentiableWithinAt
  have m : (0 : ℂ) ∈ Metric.ball 0 1 := Metric.mem_ball_self one_pos
  convert ((Complex.differentiableOn_tsum_of_summable_norm hu d' Metric.isOpen_ball
    bound).differentiableAt
    (Metric.isOpen_ball.mem_nhds m)).hasDerivAt using 1
  rw [← (Complex.hasSum_deriv_of_summable_norm hu d' Metric.isOpen_ball bound m).tsum_eq, elimInProof_18,
    ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  rw [(d l 0).deriv, hf]
  simp only [Option.elim, mul_zero, add_zero]
  ring

theorem isAdmissibleEqRange (h : IsSymmPosDefCondition Ω) (N : ℕ) (a : FinInProof ν) (j : Option ν) :
    ∃ (κ : ℂ) (c : ℝ → ℂ) (γ : ℝ → FinInProof ν), κ ≠ 0 ∧
    c 0 = 1 ∧ γ 0 = a ∧ ∀ b, HasDerivAt (fun s =>
      c s * valuationIdentity_4 N Ω (γ s) b) (κ * fieldIdentity N Ω a b j) 0 := by
  obtain _ | i := j
  · exact ⟨1, fun s => 1 + s, fun _ => a, one_ne_zero, by simp, rfl, fun b =>
      ((Complex.ofRealCLM.hasDerivAt (x := 0)).const_add 1).mul_const _⟩
  refine ⟨2 * Real.pi * Complex.I, fun s => expInProof_3 (a.1 i * s), fun s => a + (0, Pi.single i s),
    Complex.two_pi_I_ne_zero, by simp [expEqOne], by simp, fun b => ?_⟩
  have d := addGt_20 h (a + explicitBounds_4 b) i
  rw [← Complex.ofReal_zero] at d
  convert d.comp_ofReal.const_mul (expInProof_3 (explicitBounds (explicitBounds_4 b) a)) using 1
  · funext s
    have e : explicitBounds_5 (Pi.single i s) = Pi.single i (s : ℂ) := funext fun u => by
      simp only [explicitBounds_5, Pi.single_apply]
      split_ifs <;> simp
    simp only [valuationIdentity_4, fieldIdentity, of_apply, elimInProof_18, Option.elim, one_mul, ← tsum_mul_left,
      ← expIdentity_4]
    refine tsum_congr fun l => congrArg expInProof_3 ?_
    simp only [explicitBounds, Prod.fst_add, Prod.snd_add, add_zero, explicitBoundsIdentity_6, e,
      dotProduct_add, dotProduct_single,
      Pi.add_apply]
    push_cast
    ring
  · simp only [fieldIdentity, of_apply]
    ring

theorem leftNeZeroOfMulRightNeZeroOfMul : MvPolynomialMatrixCondition_2 := by
  intro g N k Ω Q h hQ Q₀ a j
  obtain ⟨κ, c, γ, infinitePlaceInProof, c₀, γ₀, d⟩ := isAdmissibleEqRange h N a j
  have e := hasDerivAtGtMvPolynomial (x := fun s => c s • valuationIdentity_4 N Ω (γ s)) d Q
  simp only [mvPolynomialIdentity_5 hQ, Q₀, mul_zero, c₀, γ₀, one_smul] at e
  refine mul_left_cancel₀ infinitePlaceInProof ?_
  rw [mul_zero, ← e.unique (hasDerivAt_const _ _), Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix Height

theorem logHeightIdentity_2 {L ι : Type} [Field L] [NumberField L] {x y : ι → L}
    (h : ∀ (v : AbsoluteValue L ℝ) i, v (x i) = v (y i)) : logHeight x = logHeight y := by
  classical
  have e : x = 0 ↔ y = 0 := by
    simp only [funext_iff, Pi.zero_apply, ← (AbsoluteValue.trivial (R := L) (S := ℝ)).eq_zero, h]
  by_cases hx : x = 0
  · rw [hx, e.1 hx]
  · simp only [logHeight_eq_log_mulHeight, mulHeight_eq hx, mulHeight_eq (mt e.2 hx), h]

theorem expIdentity_17 (n : ℤ) (t : ℂ) : expInProof_3 (n * t) = expInProof_3 t ^ n := by
  rw [expInProof_3, expInProof_3, ← Complex.exp_int_mul, mul_left_comm]

theorem valuationIdentityEqPow {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}
    (h : IsSymmPosDefCondition Ω) {N M : ℕ} (M₀ : M ≠ 0)
    (hM : N ∣ M) (l : (ν → ℤ) × (ν → ℤ)) (b : FactorialCarrier ν N) :
    ∃ (n : ℤ) (r : FactorialCarrier ν M),
      valuationIdentity_4 N Ω (nNeValuation M l) b = expInProof_3 (1 / M ^ 2) ^ n * intermediateFieldInProof_3 M Ω r := by
  have := NeZero.mk M₀
  obtain ⟨j, hj⟩ := hM
  have N₀ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul (hj ▸ M₀))
  have j₀ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hj ▸ M₀))
  have M₁ : (M : ℂ) ≠ 0 := NeZero.ne _
  obtain ⟨u, hu⟩ : ∃ u, explicitBounds_4 b = (M : ℝ)⁻¹ • explicitBounds_2 u :=
    ⟨(j : ℤ) • valuationInteger b, by
    rw [valuationIntegerIdentity, explicitBoundsEq, smul_smul, hj]
    congr 1
    push_cast
    field_simp⟩
  obtain ⟨r, hr⟩ := valuationIntegerIdentity_2 (m := M) (l + u)
  obtain ⟨q, hq⟩ := hr 0
  rw [show valuationInteger (0 : FactorialCarrier ν M) = 0 from rfl, zero_add, zero_add] at hq
  have e : nNeValuation M l + explicitBounds_4 b = explicitBounds_4 r + explicitBounds_2 q := by
    rw [nNeValuation, hu, ← smul_add, ← addIdentity_14, hq, addIdentity_14, explicitBoundsEq,
      smul_add, Int.cast_natCast,
      inv_smul_smul₀ (NeZero.ne _), ← valuationIntegerIdentity]
  refine ⟨u.1 ⬝ᵥ l.2 - u.2 ⬝ᵥ l.1 + M ^ 2 * (q.1 ⬝ᵥ q.2) - M * (q.1 ⬝ᵥ (valuationInteger r).2 - q.2 ⬝ᵥ
    (valuationInteger r).1), r, ?_⟩
  rw [valuationIdentityIdentity_8 h, expDifferentiable, e, addEqPow_2 h,
    ← expEqPow, ← expIdentity_4, ← mul_assoc, ← expIdentity_4, ← expIdentity_17, intermediateFieldInProof_3]
  congr 2
  rw [hu, valuationIntegerIdentity r, nNeValuation, explicitBoundsIdentity,
    explicitBoundsIdentity_2, explicitBoundsIdentity_2, subIdentity_5,
    subIdentity_5]
  push_cast
  field_simp
  ring

theorem rootInfinitePlace : NumberFieldValuationIdentity := by
  intro g N M L _ _ z M₀ hM l
  obtain ⟨ζ, hζ⟩ := z.root
  obtain ⟨κ, infinitePlaceInProof, hκ⟩ := z.addSubgroupInProof_4
  choose n r hr using valuationIdentityEqPow z.pNeEval M₀ hM l
  have ζ₁ : ζ ^ (2 * M ^ 2) = 1 := z.i.injective (by
    have M₁ : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    rw [map_pow, hζ, map_one, ← zpow_natCast, ← expIdentity_17, expIdentity_9 (t := 0) 1 (by
      push_cast; field_simp; ring),
      expEqOne])
  refine ⟨fun b => ζ ^ n b * z.y (r b), ⟨κ, infinitePlaceInProof, funext fun b => ?_⟩, ?_⟩
  · simp only [hr, hκ, Pi.smul_apply, Function.comp_apply, map_mul, map_zpow₀, hζ, smul_eq_mul]
    ring
  · refine (logHeightIdentity_2 fun v b => ?_).trans_le (logHeight_comp_le r z.y)
    have : v ζ = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg _) (n := 2 * M ^ 2) (by positivity)).1 (by
      rw [← v.map_pow, ζ₁, v.map_one])
    simp [this]

end ExplicitAbelianVarieties

end
