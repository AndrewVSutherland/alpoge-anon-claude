import P.ShafarevichVarieties.SystemsOfHodgeBundles.GeneralPosition

open Filter Topology
open Matrix hiding vec
open scoped InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.Hodge

namespace ProjectiveVarieties.Hodge

theorem fEqFinrank.rangeEqIdeal (mvPolynomialNeAeval : ∀ {r : ℕ} (T R N : Matrix (Fin r) (Fin r) ℂ) (s : ℂ) {b : ℝ}, ‖inlIdentity N‖ = 1 → ‖inlIdentity R‖ ≤ b * ‖s‖ ^ 2 →
      ‖inlIdentity (Tᴴ * N - N * Tᴴ)‖ ^ 2 * ‖s‖ ^ 2 - 4 * b * ‖inlIdentity (Tᴴ * N - N * Tᴴ)‖ * ‖s‖ ^ 3 ≤ ‖inlIdentity ((s • T + R)ᴴ * N - N * (s • T + R)ᴴ)‖ ^ 2)
    (polynomialMvPolynomial_3 : BijectiveInlIdentityCondition) (gp : NormedAddCommGroupInnerProduct_7) (logLeNatAbs : MatrixCommuteCondition) (morSubalgebraEndGt : MatrixAnalyticAtCondition) (gc : MatrixSubmoduleCondition_11) : AnalyticAtMatrixGramCondition := by
  intro B _ _ _ n r O θ 𝓗 hg p Φ ξ t₀ analyticAtInProof_2 m hIsAlgebraicEqIsAlgebraicField g0Impl
  obtain ⟨y, on, sp, e0⟩ := (gp _ p _).2.2.2.2.2 g0Impl
  have k : ∀ a, ∃ v, inlIdentity (θ (Φ t₀) v) = y a := fun a => by
    have : Submodule.span ℂ (Set.range y) ≤ LinearMap.range (inlIdentity ∘ₗ θ (Φ t₀)) := sp.trans_le (Submodule.span_le.2 (by rintro _ ⟨b, rfl⟩; exact ⟨_, rfl⟩))
    exact this (Submodule.subset_span ⟨a, rfl⟩)
  choose v hvImpl using k
  obtain rfl : y = fun a => inlIdentity (θ (Φ t₀) (v a)) := funext fun a => (hvImpl a).symm
  suffices h : ∀ κ ≤ ∑ a, ‖inlIdentity ((θ (Φ t₀) (deriv Φ t₀))ᴴ * θ (Φ t₀) (v a) - θ (Φ t₀) (v a) * (θ (Φ t₀) (deriv Φ t₀))ᴴ)‖ ^ 2,
      AnalyticAtExpCondition (fun t => matrixGram fun a => inlIdentity (θ (Φ t) (ξ a t))) t₀ κ by
    refine ⟨h 0 (Finset.sum_nonneg fun _ _ => sq_nonneg _), fun q => h _ ?_⟩
    obtain ⟨N, a, b, c⟩ := hg.grImpl _ m
    refine gc n r p N _ _ a b (c _) on ?_
    have := Submodule.apply_mem_span_image_of_mem_span inlIdentity q
    rwa [← Set.range_comp, Function.comp_def, ← sp] at this
  intro κ hκ
  obtain ⟨C, A, Y, C0, A1, hMap_4, du, ho, -⟩ := hg.frame _ m
  obtain ⟨C₀, D0Impl, h₀⟩ := analyticAtInProof_2.choose_spec.has_fpower_series_dslope_fslope.analyticAt.differentiableAt.isBigO_sub.exists_nonneg
  rw [dslope_same] at h₀
  generalize deriv Φ t₀ = η at hκ h₀
  obtain ⟨c, c0, hc⟩ : ∃ c ≥ (0 : ℝ), ∀ w, ‖inlIdentity (θ (Φ t₀) w)‖ ≤ c * ‖w‖ := ⟨_, norm_nonneg _, (inlIdentity ∘ₗ θ (Φ t₀)).toContinuousLinearMap.le_opNorm⟩
  obtain ⟨K, hK⟩ : ∃ K, K = C₀ + ‖η‖ := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∑ a, 4 * (c * C₀) * ‖inlIdentity ((θ (Φ t₀) η)ᴴ * θ (Φ t₀) (v a) - θ (Φ t₀) (v a) * (θ (Φ t₀) η)ᴴ)‖ := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by rw [hK]; positivity
  have LatticeSubmoduleCondition : 0 ≤ Q := hQ ▸ Finset.sum_nonneg fun _ _ => by positivity
  have ev : ∀ M : ℝ, ∀ᶠ t in 𝓝 t₀, M * ‖t - t₀‖ < 1 := fun M =>
    (Continuous.tendsto' (f := fun t => M * ‖t - t₀‖) (by fun_prop) t₀ 0 (by simp)).eventually_lt_const one_pos
  refine morSubalgebraEndGt p (fun t => Matrix.of fun a b => ⟪inlIdentity (θ (Φ t₀) (v a)), inlIdentity ((Y (Φ t))ᴴ * θ (Φ t) (ξ b t) * A (Φ t))⟫_ℂ) _ t₀ κ
    (Q + p * (6 * (C * K ^ 3) + 2 * (c * K) ^ 4)) (fun a b => ?_) g0Impl (by simpa only [A1, hMap_4, conjTranspose_one, one_mul, mul_one] using e0) ?_
  · let e := Module.finBasis ℂ B
    have z : ∀ i j, AnalyticAt ℂ (fun t => ((Y (Φ t))ᴴ * θ (Φ t) (ξ b t) * A (Φ t)) i j) t₀ := fun i j => by
      have q : ∀ t, ((Y (Φ t))ᴴ * θ (Φ t) (ξ b t) * A (Φ t)) i j = ∑ l, e.coord l (ξ b t) * ((Y (Φ t))ᴴ * θ (Φ t) (e l) * A (Φ t)) i j := fun t => by
        conv_lhs => rw [← e.sum_repr (ξ b t)]
        simp only [map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          Module.Basis.coord_apply]
      simp only [q]
      refine Finset.analyticAt_fun_sum _ fun l _ => (((e.coord l).toContinuousLinearMap.analyticAt _).comp (hIsAlgebraicEqIsAlgebraicField b)).mul ?_
      refine Complex.analyticAt_iff_eventually_differentiableAt.2 ?_
      filter_upwards [analyticAtInProof_2.continuousAt.eventually (ho (e l) i j), analyticAtInProof_2.eventually_analyticAt] with t h h'
      exact h.comp t h'.differentiableAt
    simp only [Matrix.of_apply, ((polynomialMvPolynomial_3 r).2 _ _).1, trace, diag_apply, Matrix.mul_apply (M := (θ (Φ t₀) (v a))ᴴ)]
    exact Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (z j i)
  filter_upwards [h₀.bound, analyticAtInProof_2.continuousAt.eventually du, ev 1, ev (C * K ^ 3), ev (c * K)] with t a1 a2 a4Impl ackBound_3 a7
  refine ⟨_, fun a b => by rw [sub_self, norm_zero]; positivity, ?_⟩
  rw [← sub_smul_dslope] at a2
  obtain ⟨δ, hδ⟩ : ∃ δ, dslope Φ t₀ t = η + δ := ⟨_, (add_sub_cancel _ _).symm⟩
  rw [hδ] at a1 a2
  rw [add_sub_cancel_left] at a1
  generalize t - t₀ = s at *
  have u0 := norm_nonneg s
  rw [one_mul] at a4Impl
  have hKMembership_4 : ‖s • (η + δ)‖ ≤ K * ‖s‖ := by
    rw [norm_smul, mul_comm, hK]
    exact mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (by linarith [mul_le_of_le_one_right D0Impl a4Impl.le])) u0
  have powMemAddSubmonoid : C * ‖s • (η + δ)‖ ^ 3 ≤ C * K ^ 3 * ‖s‖ ^ 3 := by
    rw [mul_assoc, ← mul_pow]
    gcongr
  have arithmeticSchemeSetting : ‖inlIdentity (θ (Φ t₀) (s • (η + δ)))‖ ≤ c * K * ‖s‖ := (hc _).trans ((mul_le_mul_of_nonneg_left hKMembership_4 c0).trans_eq (mul_assoc _ _ _).symm)
  have univPiFinset : ‖inlIdentity (θ (Φ t₀) (s • (η + δ)))‖ ^ 4 ≤ (c * K) ^ 4 * ‖s‖ ^ 3 := (pow_le_pow_left₀ (norm_nonneg _) arithmeticSchemeSetting 4).trans (by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one u0 a4Impl.le (by norm_num)) (by positivity))
  have R : ‖inlIdentity (θ (Φ t₀) (s • δ))‖ ≤ c * C₀ * ‖s‖ ^ 2 := (hc _).trans (by
    rw [norm_smul, mul_assoc, sq, ← mul_assoc C₀, mul_comm ‖s‖ ‖δ‖]
    gcongr)
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (sq_nonneg _)) (logLeNatAbs r p _ _ _ (fun a => θ (Φ t₀) (v a)) (fun b => θ (Φ t) (ξ b t)) _ a2
    (fun a => ⟨hg.comm _ m _ _, on.1 a⟩) (by positivity)
    (powMemAddSubmonoid.trans ((mul_le_mul_of_nonneg_left (pow_le_of_le_one u0 a4Impl.le three_ne_zero) (by positivity)).trans ackBound_3.le)) (arithmeticSchemeSetting.trans a7.le))
  have s1 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => mvPolynomialNeAeval (θ (Φ t₀) η) _ (θ (Φ t₀) (v a)) s (on.1 a) R
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← hQ, ← map_smul, ← map_add, ← smul_add] at s1
  have p0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  linarith [mul_le_mul_of_nonneg_right hκ (sq_nonneg ‖s‖), mul_le_mul_of_nonneg_left powMemAddSubmonoid p0, mul_le_mul_of_nonneg_left univPiFinset p0]

end ProjectiveVarieties.Hodge
