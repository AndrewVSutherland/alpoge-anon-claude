import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace Arithmetic.Hyperbolic

variable {n : ℕ}

private lemma valueNonneg_9 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ detIdentity v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma normLeDetIdentity_3 (ξ : Space n) (j : Fin n) : ‖ξ j‖ ≤ 1 + detIdentity ξ := by
  have h : ‖ξ j‖ ^ 2 ≤ detIdentity ξ :=
    Finset.single_le_sum (f := fun i => ‖ξ i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  nlinarith [sq_nonneg (‖ξ j‖ - 1)]

private lemma evalLeMultiset (P : MvPolynomial (Fin n) ℂ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ ξ : Space n, ‖MvPolynomial.eval ξ P‖ ≤ c * (1 + detIdentity ξ) ^ P.totalDegree := by
  refine ⟨∑ d ∈ P.support, ‖P.coeff d‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun ξ => ?_⟩
  have h1 : 1 ≤ 1 + detIdentity ξ := le_add_of_nonneg_right (valueNonneg_9 ξ)
  rw [MvPolynomial.eval_eq, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [norm_mul, norm_prod]
  gcongr
  calc ∏ i ∈ d.support, ‖ξ i ^ d i‖ ≤ ∏ i ∈ d.support, (1 + detIdentity ξ) ^ d i :=
        by
          gcongr with i
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (normLeDetIdentity_3 ξ i) _
    _ = (1 + detIdentity ξ) ^ (∑ i ∈ d.support, d i) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (1 + detIdentity ξ) ^ P.totalDegree := pow_le_pow_right₀ h1 (MvPolynomial.le_totalDegree hd)

private lemma derivationIdentity_96 (c : ℂ) (S : Polynomial (MvPolynomial (Fin n) ℂ)) (p : Space n × ℂ) :
    derivationInProof_2 (c • S) p = c * derivationInProof_2 S p := by
  have : c • S = Polynomial.C (MvPolynomial.C c) * S := by
    ext1 d
    rw [Polynomial.coeff_smul, Polynomial.coeff_C_mul, MvPolynomial.smul_eq_C_mul]
  rw [this, derivationInProof_2, derivationInProof_2, Polynomial.eval₂_mul, Polynomial.eval₂_C, MvPolynomial.eval_C]

private lemma derivationIdentity_108 {k : ℕ} (c : Fin k → ℂ) (S : Fin k → Polynomial (MvPolynomial (Fin n) ℂ))
    (p : Space n × ℂ) : derivationInProof_2 (∑ i, c i • S i) p = ∑ i, c i * derivationInProof_2 (S i) p := by
  rw [derivationInProof_2, Polynomial.eval₂_finsetSum]
  exact Finset.sum_congr rfl fun i _ => derivationIdentity_96 (c i) (S i) p

private lemma oneLeDetIdentity_3 (Z : UniformlyEncardCondition n) {N e : ℕ}
    {X : Fin (N + 1) → Polynomial (MvPolynomial (Fin n) ℂ)} (hX : X 0 = Polynomial.C (Z.metricStrictBound ^ e))
    {p : Space n × ℂ} (hp : p ∈ Z.pts) : 1 ≤ detIdentity (Z.matrixIdentity_3 X e p) := by
  have h0 : Z.matrixIdentity_3 X e p 0 = 1 := by
    rw [UniformlyEncardCondition.matrixIdentity_3, hX, derivationInProof_2, Polynomial.eval₂_C, map_pow]
    exact div_self (pow_ne_zero _ hp.2)
  have := Finset.single_le_sum (f := fun i => ‖Z.matrixIdentity_3 X e p i‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ 0)
  simpa [detIdentity, h0] using this

theorem totalDegr : ArithmeticHyperbolicCondition_35 := by
  intro dualInProof_82 typCondition_2 computableCondition_148 n N e b Z X w a A hn ha hClosedBallMembership hw hValuationEqBy_2 C
  obtain ⟨a₀, ha₀⟩ := dualInProof_82 n Z w hn hw
  obtain ⟨τ, hτ, logHeightLeFinrank⟩ := ha₀ C
  obtain ⟨e₀, he₀⟩ := computableCondition_148 n Z
  obtain ⟨E, E', hE⟩ := typCondition_2 n N e a₀ Z X hClosedBallMembership
  obtain ⟨c, -, hc⟩ := evalLeMultiset (Z.metricStrictBound ^ e₀)
  set D := (Z.metricStrictBound ^ e₀).totalDegree
  refine ⟨τ, hτ, E' + 2 * D, ?_⟩
  filter_upwards [logHeightLeFinrank] with m hm
  obtain ⟨k, h, hk, hh, hind⟩ := hm
  set j := ⌈(m : ℝ) * (a + τ)⌉₊
  have key : ∀ i, ∃ S : Polynomial (MvPolynomial (Fin n) ℂ), S.natDegree < Z.eqn.natDegree ∧
      (∀ p ∈ Z.pts, derivationInProof_2 S p =
        MvPolynomial.eval p.1 Z.metricStrictBound ^ e₀ * (MvPolynomial.eval p.1 Z.metricStrictBound ^ E * h i p)) ∧
      ∃ B : ℝ, ∀ p ∈ Z.pts, ‖derivationInProof_2 S p‖ ^ 2 * detIdentity (Z.matrixIdentity_3 X e p) ^ (b * m) ≤
        B * (1 + detIdentity p.1) ^ (j + (E' + 2 * D)) := by
    intro i
    obtain ⟨t2SpaceInProof_4, hsq⟩ := hh i
    obtain ⟨B, hB⟩ := hE (h i) (fun p => m * w p + τ * m * Real.log (1 + detIdentity p.1)) (b * m) j
      (m * A) t2SpaceInProof_4 hsq (fun p hp => by
        have hL : 0 ≤ Real.log (1 + detIdentity p.1) := Real.log_nonneg (by linarith [valueNonneg_9 p.1])
        have h1 := mul_le_mul_of_nonneg_left (hValuationEqBy_2 p hp) (Nat.cast_nonneg (α := ℝ) m)
        have h2 := mul_le_mul_of_nonneg_right (Nat.le_ceil ((m : ℝ) * (a + τ))) hL
        push_cast
        nlinarith [h1, h2])
    have hDE : Z.DifferentiableOnCondition fun p => MvPolynomial.eval p.1 Z.metricStrictBound ^ E * h i p := by
      intro U t ht
      exact (((AnalyticOnNhd.eval_mvPolynomial Z.metricStrictBound).differentiableOn.mono (subset_univ U)).pow
        E).mul (t2SpaceInProof_4 U t ht)
    obtain ⟨S, hNatDegreeIdentity_15, hS⟩ := he₀ _ hDE ⟨max B 0 + 1, j + E', fun p hp => by
      have hR : 1 ≤ detIdentity (Z.matrixIdentity_3 X e p) ^ (b * m) := one_le_pow₀ (oneLeDetIdentity_3 Z hClosedBallMembership hp)
      have hP : 1 ≤ (1 + detIdentity p.1) ^ (j + E') :=
        one_le_pow₀ (le_add_of_nonneg_right (valueNonneg_9 p.1))
      have hBLtP := hB p hp
      set x := ‖MvPolynomial.eval p.1 Z.metricStrictBound ^ E * h i p‖
      have hx : x ^ 2 ≤ max B 0 * (1 + detIdentity p.1) ^ (j + E') := by
        calc x ^ 2 ≤ x ^ 2 * detIdentity (Z.matrixIdentity_3 X e p) ^ (b * m) := le_mul_of_one_le_right (sq_nonneg _) hR
          _ ≤ B * (1 + detIdentity p.1) ^ (j + E') := hBLtP
          _ ≤ max B 0 * (1 + detIdentity p.1) ^ (j + E') :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      nlinarith [sq_nonneg (x - 1)]⟩
    refine ⟨S, hNatDegreeIdentity_15, hS, c ^ 2 * max B 0, fun p hp => ?_⟩
    have hBLtP := hB p hp
    have hcp := hc p.1
    rw [map_pow] at hcp
    have hR : 0 ≤ detIdentity (Z.matrixIdentity_3 X e p) ^ (b * m) := pow_nonneg (valueNonneg_9 _) _
    have hQ : 0 ≤ (1 + detIdentity p.1) := by linarith [valueNonneg_9 p.1]
    rw [hS p hp, norm_mul, mul_pow, mul_assoc]
    calc ‖MvPolynomial.eval p.1 Z.metricStrictBound ^ e₀‖ ^ 2 *
          (‖MvPolynomial.eval p.1 Z.metricStrictBound ^ E * h i p‖ ^ 2 * detIdentity (Z.matrixIdentity_3 X e p) ^ (b * m))
        ≤ (c * (1 + detIdentity p.1) ^ D) ^ 2 * (max B 0 * (1 + detIdentity p.1) ^ (j + E')) := by
          exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hcp 2)
            (hBLtP.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
            (by positivity) (by positivity)
      _ = c ^ 2 * max B 0 * (1 + detIdentity p.1) ^ (j + (E' + 2 * D)) := by ring
  choose S hNatDegreeIdentity_15 keyInProof_11 keyInProof_7 using key
  refine ⟨k, S, hk, ?_, fun i => ⟨hNatDegreeIdentity_15 i, keyInProof_7 i⟩⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hzeroImpl : ∀ p ∈ Z.pts, ∑ i, g i * h i p = 0 := by
    intro p hp
    have h0 := congrArg (fun T => derivationInProof_2 T p) hg
    simp only [derivationIdentity_108] at h0
    have hz : derivationInProof_2 (0 : Polynomial (MvPolynomial (Fin n) ℂ)) p = 0 := by
      simp [derivationInProof_2]
    rw [hz] at h0
    have hΔ : MvPolynomial.eval p.1 Z.metricStrictBound ^ e₀ * MvPolynomial.eval p.1 Z.metricStrictBound ^ E ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hp.2) (pow_ne_zero _ hp.2)
    have : MvPolynomial.eval p.1 Z.metricStrictBound ^ e₀ * MvPolynomial.eval p.1 Z.metricStrictBound ^ E *
        ∑ i, g i * h i p = 0 := by
      rw [Finset.mul_sum, ← h0]
      exact Finset.sum_congr rfl fun i _ => by rw [keyInProof_11 i p hp]; ring
    exact (mul_eq_zero.mp this).resolve_left hΔ
  intro i
  exact congrFun (hind g hzeroImpl) i

end Arithmetic.Hyperbolic
