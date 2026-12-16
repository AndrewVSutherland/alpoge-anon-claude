import P.ShafarevichVarieties.HormanderL2Estimates.QualitativeNaturalAbc8
import P.ShafarevichVarieties.HormanderL2Estimates.Bound
import P.ShafarevichVarieties.HormanderL2Estimates.MatrixEqFinitePlace

open MvPolynomial Metric Filter Topology Arithmetic Arithmetic.Hyperbolic

namespace ProjectiveVarieties
open ContDiffInftyBTheory

theorem starIdentityFactorialBoundMap : FieldRangeSubfieldCondition → ProjectiveVarietiesCondition_12 → SpaceContDiffAtCondition_3 → SpacePtsCondition_5 → SpacePtsCondition_3 → ContinuousAtCondition := by
  intro starIdentity_2 dp existsSubalgebraIsAlgebraic zeroLocusGt cp E _ _ p m A τ δ₀ δ y b1Impl b2Impl b3Impl W π B c ⟨φ₀, p0⟩ grImpl sh
  have factorialBound : ∀ φ : A →ₐ[ℂ] ℂ, ∃ R, 1 ≤ R ∧ ∀ i, ‖φ (y i)‖ ≤ R := fun φ => ⟨1 + ‖fun i => φ (y i)‖, le_add_of_nonneg_right (norm_nonneg _),
    fun i => (norm_le_pi_norm (fun i => φ (y i)) i).trans (le_add_of_nonneg_left zero_le_one)⟩
  have submoduleInProof_24 : ∀ φ, 0 ≤ W φ := fun φ => let ⟨R, a, b⟩ := factorialBound φ; (grImpl φ R a b).1
  have den : ∀ g : A, g ≠ 0 → ∃ φ : A →ₐ[ℂ] ℂ, φ g ≠ 0 ∧ 0 < W φ := fun g g0Impl => by
    obtain ⟨B₀, c₀, B1Impl, starIdentity_2⟩ := starIdentity_2 ℂ E p m A τ δ₀ δ y b1Impl b2Impl b3Impl
    obtain ⟨R, R1Impl, hR⟩ := factorialBound φ₀
    obtain ⟨Φ, s, e, -⟩ := starIdentity_2 φ₀ R R1Impl hR
    have m₀ := mem_ball_self (x := fun i => φ₀ (τ i)) (show 0 < (B₀ * R ^ c₀)⁻¹ by positivity)
    have ev := (sh _ Φ s _ m₀).1.eventually (lt_mem_nhds (show 0 < W (Φ fun i => φ₀ (τ i)) from e.symm ▸ p0))
    obtain ⟨w, hw⟩ := (((dp ℂ E p m A τ δ₀ δ y b1Impl b2Impl b3Impl g g0Impl).2 _ Φ s _ m₀).and_eventually ev).exists
    exact ⟨Φ w, hw⟩
  have step : ∀ g₀ : A, g₀ ≠ 0 → (∃ f : A, f ≠ 0 ∧ ∀ φ : A →ₐ[ℂ] ℂ, φ f ≠ 0 → 0 < W φ) ∧ ((∀ φ : A →ₐ[ℂ] ℂ, φ g₀ ≠ 0 → 0 < W φ) →
      ∃ f g : A, g ≠ 0 ∧ ∀ φ : A →ₐ[ℂ] ℂ, φ g ≠ 0 → 0 < W φ ∧ π φ = φ f / φ g) := fun g₀ h0 => by
    obtain ⟨Z, ev, g₁, B', c', g1, h1, h2, h3, h4⟩ := cp E p m A τ δ₀ δ y b1Impl b2Impl b3Impl g₀ h0
    obtain ⟨B'', d, -, hd⟩ := BoundSetLIntegralMonoTheory.rankLePow Z.metricStrictBound
    have u0 : ∀ q ∈ Z.pts, (eval q.1 Z.metricStrictBound ^ ((d + c') * c))⁻¹ ≠ 0 := fun q hq => inv_ne_zero (pow_ne_zero _ hq.2)
    have addBound_2 : ∀ U t, Z.IsOpenDifferentiableOnCondition U t → ContinuousOn (fun ξ => W (ev (ξ, t ξ)) * ‖(eval ξ Z.metricStrictBound ^ ((d + c') * c))⁻¹‖) U := fun U t s ξ hξ =>
      ((sh U _ (h2 U t s) ξ hξ).1.mul (analyticAtGtPolynomial Z.metricStrictBound _ (s.2.2 ξ hξ).2).continuousAt.norm).continuousWithinAt
    obtain ⟨S, ⟨q₀, m₀, S0⟩, S1, S2Impl⟩ := zeroLocusGt p ((d + c') * c + c) Z (fun q => W (ev q) * ‖(eval q.1 Z.metricStrictBound ^ ((d + c') * c))⁻¹‖) (fun q => π (ev q))
      (|B| * (|B''| + |B'|) ^ c)
      ⟨fun q _ => mul_nonneg (submoduleInProof_24 _) (norm_nonneg _), by
        obtain ⟨φ, a, b⟩ := den g₁ g1
        obtain ⟨q, hq, rfl⟩ := h3 φ a
        exact ⟨q, hq, mul_pos b (norm_pos_iff.2 (u0 q hq))⟩, addBound_2, fun ε ε0 U t s =>
        ⟨⟨(((addBound_2 U t s).sup continuousOn_const).log fun ξ _ => (lt_max_of_lt_right ε0).ne').upperSemicontinuousOn,
          fun ξ _ => ⟨Real.log ε, .of_forall fun _ => Real.log_le_log ε0 (le_max_right _ _)⟩⟩,
        fun ξ hξ ψ a b v => existsSubalgebraIsAlgebraic p _ ψ ξ v 0 (starIdentity a ξ) b
          (expGt_22 (W := fun ξ => W (ev (ξ, t ξ))) (analyticAtGtPolynomial Z.metricStrictBound _ (s.2.2 ξ hξ).2) (u0 _ (s.2.2 ξ hξ)) ε0 v fun h => ((sh U _ (h2 U t s) ξ hξ).2.2 h).2 v)⟩⟩
      (fun U t s ξ hξ w => by
        obtain ⟨C, hC⟩ := (sh U _ (h2 U t s) ξ hξ).2.1 ((mul_eq_zero.1 w).resolve_right (norm_ne_zero_iff.2 (u0 _ (s.2.2 ξ hξ))))
        exact normBoundInProof_69 (W := fun ξ => W (ev (ξ, t ξ))) (analyticAtGtPolynomial Z.metricStrictBound _ (s.2.2 ξ hξ).2).continuousAt hC)
      fun q hq => matrixEqFinitePlace hq.2 (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (h1 q hq).2 (hd q.1) fun R a b => (grImpl (ev q) R a b).2
    obtain ⟨f, g, -, e, pairIdentity⟩ := h4 S
    have pairIdentity : f ≠ 0 := fun h => S0 (pairIdentity h q₀ m₀)
    refine ⟨⟨f * g₁, mul_ne_zero pairIdentity g1, fun φ h => ?_⟩, fun pos => ?_⟩
    · rw [map_mul, mul_ne_zero_iff] at h
      obtain ⟨q, hq, rfl⟩ := h3 φ h.2
      refine (submoduleInProof_24 _).lt_of_ne' fun w => h.1 ?_
      rw [e q hq, S1 q hq (mul_eq_zero_of_left w _), mul_zero]
    · obtain ⟨S', hS'⟩ := S2Impl (fun U t s ξ hξ => ((sh U _ (h2 U t s) ξ hξ).2.2 (pos _ (h1 _ (s.2.2 ξ hξ)).1)).1.differentiableAt.differentiableWithinAt)
        fun q hq => mul_pos (pos _ (h1 q hq).1) (norm_pos_iff.2 (u0 q hq))
      obtain ⟨f', g', g0Impl, e', -⟩ := h4 S'
      refine ⟨f' * g * g₁, g' * f * g₁, mul_ne_zero (mul_ne_zero g0Impl pairIdentity) g1, fun φ h => ?_⟩
      obtain ⟨q, hq, rfl⟩ := h3 φ (right_ne_zero_of_mul (map_mul φ _ g₁ ▸ h))
      refine ⟨pos _ (h1 q hq).1, eq_div_of_mul_eq h ?_⟩
      simp only [map_mul, e q hq, e' q hq, hS' q hq]
      ring
  obtain ⟨f, pairIdentity, h⟩ := (step 1 one_ne_zero).1
  exact (step f pairIdentity).2 h

end ProjectiveVarieties
