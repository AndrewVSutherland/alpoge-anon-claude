module
public import P.GaussianGeometryEstimates.Ultralimits.Isomorphic
import P.GaussianGeometryEstimates.Ultralimits.ExistsIdealMvPolynomial
import P.GaussianGeometryEstimates.Ultralimits.LamIdentity

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits.PrimesMassTheory
variable {R : UltrafilterFilterAtTopUniformOnData} {S : IndepCondition R} {k : ℕ} {x z : S.X} {u h w : S.TorCondition} {δ μ : ℕ × Nat.Primes → ℝ} {tendstoGtCoeff m : ℝ}

private theorem powLeMatrix_23 (hk : 0 < k) (hx : S.KillingFormToSubmoduleCondition x u) (hz : S.KillingFormToSubmoduleCondition z w)
    (isOpenMemTarget : ∀ᶠ p in R.filterPrimes, dist (u p) (h p) ≤ δ p)
    (hδ : Tendsto (fun p => δ p / S.lam p.1) R.filterPrimes (𝓝 (k * tendstoGtCoeff)))
    (hμ : Tendsto (fun p => μ p / (S.lam p.1 : ℝ) ^ 2) R.filterPrimes (𝓝 m))
    (norm : ∀ᶠ p in R.filterPrimes, RadialMetricAction.radius (h p) ≤ k * RadialMetricAction.radius (w p)) {ε : ℝ}
    (c2 : ∀ᶠ p in R.filterPrimes, k * RadialMetricAction.radius (w p) ^ 2 - μ p - ε * (S.lam p.1 : ℝ) ^ 2 ≤ RadialMetricAction.conePairing (h p) (w p)) :
    k * idealEqLog z ^ 2 - (m + ε) - k * tendstoGtCoeff * idealEqLog z ≤ matrixInProof x z ∧ dist ((k : ℝ≥0)⁻¹ • x) z ≤ tendstoGtCoeff + √(2 * (m + ε) / k) := by
  have pos : ∀ᶠ p in R.filterPrimes, (0 : ℝ) < S.lam p.1 :=
    ((TransIsBigOCeilLtAddOneTheory.tendstoGtLam_2 S).comp R.tendstoFilterPrimes).eventually_gt_atTop 0
  have minAnalyticAt := hz.tendstoGtLam
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  constructor
  ·
    have low := ((((minAnalyticAt.pow 2).const_mul (k : ℝ)).sub (hμ.add_const ε)).sub (minAnalyticAt.mul hδ))
    have key : ∀ᶠ p in R.filterPrimes, (k : ℝ) * (RadialMetricAction.radius (w p) / S.lam p.1) ^ 2 - (μ p / (S.lam p.1 : ℝ) ^ 2 + ε) -
        RadialMetricAction.radius (w p) / S.lam p.1 * (δ p / S.lam p.1) ≤ RadialMetricAction.conePairing (u p) (w p) / (S.lam p.1 : ℝ) ^ 2 := by
      filter_upwards [pos, isOpenMemTarget, c2] with p hp hn hc
      have evalBoundInProof := RadialMetricAction.matrixLeDist (w p) (h p) (u p)
      rw [RadialMetricAction.matrixIdentity (w p), RadialMetricAction.matrixIdentity (w p), dist_comm] at evalBoundInProof
      have hInlIdentity_4 := mul_le_mul_of_nonneg_left hn (RadialMetricAction.valueNonneg (w p))
      have e : (k : ℝ) * (RadialMetricAction.radius (w p) / S.lam p.1) ^ 2 - (μ p / (S.lam p.1 : ℝ) ^ 2 + ε) -
          RadialMetricAction.radius (w p) / S.lam p.1 * (δ p / S.lam p.1) =
          (k * RadialMetricAction.radius (w p) ^ 2 - μ p - ε * (S.lam p.1 : ℝ) ^ 2 - RadialMetricAction.radius (w p) * δ p) / (S.lam p.1 : ℝ) ^ 2 := by
        field_simp
        ring
      rw [e]
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    have := le_of_tendsto_of_tendsto low (hx.tendstoGtLim hz) key
    linarith
  ·
    have inv : (((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (k : ℝ)⁻¹ := by push_cast; rfl
    have high := (hδ.const_mul (k : ℝ)⁻¹).add (((hμ.add_const ε).const_mul 2).div_const (k : ℝ)).sqrt
    rw [← mul_assoc, inv_mul_cancel₀ hk'.ne', one_mul] at high
    refine le_of_tendsto_of_tendsto ((hx.smul _).tendstoGtDist hz) high ?_
    filter_upwards [pos, isOpenMemTarget, c2, norm] with p hp hn hc hh
    have d1 : dist ((k : ℝ≥0)⁻¹ • u p) ((k : ℝ≥0)⁻¹ • h p) ≤ (k : ℝ)⁻¹ * δ p := by
      rw [RadialMetricAction.distIdentity, inv]
      exact mul_le_mul_of_nonneg_left hn (inv_nonneg.2 hk'.le)
    have sq : dist ((k : ℝ≥0)⁻¹ • h p) (w p) ^ 2 ≤ 2 * (μ p + ε * (S.lam p.1 : ℝ) ^ 2) / k := by
      rw [RadialMetricAction.integrableOnEqIoi, RadialMetricAction.valuationIdentity_3, RadialMetricAction.matrixIdentity_4, inv, le_div_iff₀ hk']
      have h0 := RadialMetricAction.valueNonneg (h p)
      have hsq : RadialMetricAction.radius (h p) ^ 2 ≤ (k * RadialMetricAction.radius (w p)) ^ 2 := pow_le_pow_left₀ h0 hh 2
      have e : ((k : ℝ)⁻¹ * RadialMetricAction.radius (h p)) ^ 2 * k = RadialMetricAction.radius (h p) ^ 2 / k := by field_simp
      have e' : (k : ℝ)⁻¹ * RadialMetricAction.conePairing (h p) (w p) * k = RadialMetricAction.conePairing (h p) (w p) := by field_simp
      have : RadialMetricAction.radius (h p) ^ 2 / k ≤ k * RadialMetricAction.radius (w p) ^ 2 := by
        rw [div_le_iff₀ hk']
        nlinarith
      nlinarith
    have d2 := (le_abs_self _).trans (Real.abs_le_sqrt sq)
    have triImpl := (dist_triangle _ ((k : ℝ≥0)⁻¹ • h p) (w p)).trans (add_le_add d1 d2)
    have e : √(2 * (μ p + ε * (S.lam p.1 : ℝ) ^ 2) / k) / S.lam p.1 =
        √(2 * (μ p / (S.lam p.1 : ℝ) ^ 2 + ε) / k) := by
      rw [← Real.sqrt_sq hp.le, ← Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hp.le]
      congr 1
      field_simp
    rw [← e, mul_div_assoc', ← add_div]
    exact div_le_div_of_nonneg_right triImpl hp.le

theorem comapSubmoduleIdentity_7 (hk : 0 < k) (hx : S.KillingFormToSubmoduleCondition x u) (hz : S.KillingFormToSubmoduleCondition z w) (isOpenMemTarget : ∀ᶠ p in R.filterPrimes, dist (u p) (h p) ≤ δ p)
    (hδ : Tendsto (fun p => δ p / S.lam p.1) R.filterPrimes (𝓝 (k * tendstoGtCoeff)))
    (hμ : Tendsto (fun p => μ p / (S.lam p.1 : ℝ) ^ 2) R.filterPrimes (𝓝 m))
    (norm : ∀ᶠ p in R.filterPrimes, RadialMetricAction.radius (h p) ≤ k * RadialMetricAction.radius (w p))
    (c2 : ∀ ε > 0, ∀ᶠ p in R.filterPrimes,
      k * RadialMetricAction.radius (w p) ^ 2 - μ p - ε * (S.lam p.1 : ℝ) ^ 2 ≤ RadialMetricAction.conePairing (h p) (w p)) :
    k * idealEqLog z ^ 2 - m - k * tendstoGtCoeff * idealEqLog z ≤ matrixInProof x z ∧ dist ((k : ℝ≥0)⁻¹ • x) z ≤ tendstoGtCoeff + √(2 * m / k) := by
  refine ⟨le_of_forall_pos_le_add fun ε hε => ?_, ?_⟩
  · have := (powLeMatrix_23 hk hx hz isOpenMemTarget hδ hμ norm (c2 ε hε)).1
    linarith
  · have lim : Tendsto (fun ε : ℝ => tendstoGtCoeff + √(2 * (m + ε) / k)) (𝓝[>] 0) (𝓝 (tendstoGtCoeff + √(2 * m / k))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      have c : Continuous fun ε : ℝ => tendstoGtCoeff + √(2 * (m + ε) / k) := by fun_prop
      simpa using c.tendsto 0
    exact ge_of_tendsto lim (eventually_nhdsWithin_of_forall fun ε hε =>
      (powLeMatrix_23 hk hx hz isOpenMemTarget hδ hμ norm (c2 ε hε)).2)

theorem tendstoGtLam_4 (S : IndepCondition R) (a : Fin R.n → ℝ≥0) :
    Tendsto (fun p : ℕ × Nat.Primes => eNNRealLeMetric R.n (S.mvPolynomialIff p.1) a / (S.lam p.1 : ℝ) ^ 2) R.filterPrimes (𝓝 (eNNRealLeMetric R.n S.κ a)) := by
  have lim := S.hTendstoGtLam.comp R.tendstoFilterPrimes
  refine (tendsto_finsetSum _ fun j _ => lim.const_mul ((a j : ℝ) * ((j : ℕ) + 1))).congr fun p => ?_
  simp only [eNNRealLeMetric, Finset.sum_div, Function.comp_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end ArithmeticProofFramework.Ultralimits.PrimesMassTheory
