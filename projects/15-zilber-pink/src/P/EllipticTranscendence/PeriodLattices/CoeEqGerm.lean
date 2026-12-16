import Mathlib
import P.EllipticTranscendence.PeriodLattices.BinaryPolynomial

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Filter Topology

namespace JInvariantUnlikelyIntersections.P.CoeEqGermTheory

open JInvariantUnlikelyIntersections.P

theorem mulIdentity_1149 (e e' : ℕ+) (f : idealMvPowerSeries) : hasDerivAtEqEta e (hasDerivAtEqEta e' f) = hasDerivAtEqEta (e * e') f := by
  obtain ⟨_, g, hg, rfl⟩ := f
  apply Subtype.ext
  show (((g ∘ fun t : ℂ => t ^ (e' : ℕ)) ∘ fun t : ℂ => t ^ (e : ℕ) : ℂ → ℂ) : EvalEvalCondition) =
    ((g ∘ fun t : ℂ => t ^ ((e * e' : ℕ+) : ℕ) : ℂ → ℂ) : EvalEvalCondition)
  congr 1
  funext t
  simp only [Function.comp, PNat.mul_coe, ← pow_mul]

theorem valueNeZero_569 {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (h0 : h 0 ≠ 0) :
    ∀ᶠ z in 𝓝 (0 : ℂ), h z ≠ 0 :=
  hh.continuousAt.eventually_ne h0

noncomputable def mk (h : ℂ → ℂ) (hh : AnalyticAt ℂ h 0) : idealMvPowerSeries := ⟨(h : EvalEvalCondition), h, hh, rfl⟩

theorem isUnitInProof_111 {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (h0 : h 0 ≠ 0) : IsUnit (mk h hh) := by
  refine isUnit_iff_exists_inv.mpr ⟨mk h⁻¹ (hh.inv h0), ?_⟩
  apply Subtype.ext
  show ((h * h⁻¹ : ℂ → ℂ) : EvalEvalCondition) = ((fun _ => (1 : ℂ) : ℂ → ℂ) : EvalEvalCondition)
  refine Germ.coe_eq.mpr ?_
  filter_upwards [valueNeZero_569 hh h0] with z hz
  simp [hz]

theorem valuationEqAlgebraMap (f : idealMvPowerSeries) (hf : f ≠ 0) : ∃ (k : ℕ) (u : idealMvPowerSeries), IsUnit u ∧ f = analyticAtId ^ k * u := by
  obtain ⟨_, g, hg, rfl⟩ := f
  cases hordImpl : analyticOrderAt g 0 with
  | top =>
    exact absurd (Subtype.ext (Germ.coe_eq.mpr (analyticOrderAt_eq_top.mp hordImpl))) hf
  | coe n =>
    obtain ⟨h, hh, h0, hfac⟩ := hg.analyticOrderAt_eq_natCast.mp hordImpl
    refine ⟨n, mk h hh, isUnitInProof_111 hh h0, ?_⟩
    apply Subtype.ext
    show ((g : ℂ → ℂ) : EvalEvalCondition) = ((fun t : ℂ => t : ℂ → ℂ) : EvalEvalCondition) ^ n * (h : EvalEvalCondition)
    rw [← Germ.coe_pow, ← Germ.coe_mul, Germ.coe_eq]
    filter_upwards [hfac] with z hz
    simp [hz]

theorem germIdentity_3 (u : idealMvPowerSeries) (hu : IsUnit u) : ∃ g : idealMvPowerSeries, (u : EvalEvalCondition) = Germ.map Complex.exp (g : EvalEvalCondition) := by
  obtain ⟨_, h, hh, rfl⟩ := u
  have h0 : h 0 ≠ 0 := (hu.map ev).ne_zero
  set c := Complex.log (h 0)
  have ha : AnalyticAt ℂ (fun t => c + Complex.log (h t / h 0)) 0 := by
    refine analyticAt_const.add ?_
    refine (analyticAt_clog ?_).comp (hh.div_const)
    simp [h0, Complex.one_mem_slitPlane]
  refine ⟨mk _ ha, ?_⟩
  show ((h : ℂ → ℂ) : EvalEvalCondition) = ((Complex.exp ∘ fun t => c + Complex.log (h t / h 0) : ℂ → ℂ) : EvalEvalCondition)
  refine Germ.coe_eq.mpr ?_
  filter_upwards [valueNeZero_569 hh h0] with z hz
  simp only [Function.comp, Complex.exp_add, c, Complex.exp_log h0,
    Complex.exp_log (div_ne_zero hz h0)]
  field_simp

instance instNontrivialInProof : Nontrivial idealMvPowerSeries := ⟨⟨analyticAtId, 0, valueNeZero_189⟩⟩

instance instNoZeroDivisorsInProof : NoZeroDivisors idealMvPowerSeries := by
  refine ⟨fun {a b} hab => ?_⟩
  obtain ⟨_, g, hg, rfl⟩ := a
  obtain ⟨_, k, hk, rfl⟩ := b
  rcases hg.eventually_eq_zero_or_eventually_ne_zero with h1 | h1
  · exact Or.inl (Subtype.ext (Germ.coe_eq.mpr h1))
  rcases hk.eventually_eq_zero_or_eventually_ne_zero with h2 | h2
  · exact Or.inr (Subtype.ext (Germ.coe_eq.mpr h2))
  exfalso
  have h3 : ((g * k : ℂ → ℂ) : EvalEvalCondition) = ((fun _ => (0 : ℂ) : ℂ → ℂ) : EvalEvalCondition) := congrArg Subtype.val hab
  have h4 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), g z * k z = 0 := nhdsWithin_le_nhds (Germ.coe_eq.mp h3)
  obtain ⟨z, hz1Impl, hz2, hz3⟩ := (h1.and (h2.and h4)).exists
  exact mul_ne_zero hz1Impl hz2 hz3

end JInvariantUnlikelyIntersections.P.CoeEqGermTheory

namespace JInvariantUnlikelyIntersections.P

theorem subgroupEquiv_15 : subgroupEquiv_4 :=
  ⟨CoeEqGermTheory.mulIdentity_1149, CoeEqGermTheory.valuationEqAlgebraMap, CoeEqGermTheory.germIdentity_3,
    NoZeroDivisors.to_isDomain idealMvPowerSeries⟩

end JInvariantUnlikelyIntersections.P
