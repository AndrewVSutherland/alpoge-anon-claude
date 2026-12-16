import Mathlib
import P.EllipticTranscendence.PeriodLattices.BinaryPolynomial
import P.EllipticTranscendence.PeriodLattices.CoeEqGerm

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Filter Topology Polynomial
open scoped ContDiff

namespace JInvariantUnlikelyIntersections.P.CoeEqGermTheory

open JInvariantUnlikelyIntersections.P

theorem continuousLinearMapSmulRight {c : ℂ} (hc : c ≠ 0) :
    (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c⁻¹) ?_ ?_ <;>
  · apply ContinuousLinearMap.ext_ring
    simp [hc]

theorem isRootIdentity_2 (F : Polynomial idealMvPowerSeries) (y0Impl : ℂ) (hF : (F.map ev).rootMultiplicity y0Impl = 1) :
    ∃ y : idealMvPowerSeries, ev y = y0Impl ∧ F.IsRoot y := by
  set p := F.map ev with hSpanIdentity
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, rootMultiplicity_zero] at hF
    exact absurd hF (by norm_num)
  have oneLeExpExp : p.IsRoot y0Impl := (rootMultiplicity_pos hp0).mp (by omega)
  have hderImpl : (derivative p).eval y0Impl ≠ 0 := fun h => by
    have := (one_lt_rootMultiplicity_iff_isRoot hp0).mpr ⟨oneLeExpExp, h⟩
    omega
  choose g hg constantHImpl using fun j => (F.coeff j).2
  set d := F.natDegree
  set G : ℂ × ℂ → ℂ := fun v => ∑ j ∈ Finset.range (d + 1), g j v.1 * v.2 ^ j with hGdef
  have hPolynomialEqZero_2 : AnalyticAt ℂ G (0, y0Impl) := by
    have h := Finset.analyticAt_sum (𝕜 := ℂ) (c := ((0 : ℂ), y0Impl))
      (f := fun j (v : ℂ × ℂ) => g j v.1 * v.2 ^ j) (Finset.range (d + 1))
      (fun j _ => by
        have hfst : AnalyticAt ℂ (fun v : ℂ × ℂ => v.1) ((0 : ℂ), y0Impl) := analyticAt_fst
        exact ((hg j).comp_of_eq hfst rfl).mul (analyticAt_snd.pow j))
    convert h using 1
    funext v
    simp [G, Finset.sum_apply]
  have hgvImpl : ∀ j, g j 0 = ev (F.coeff j) := fun j => by
    have hvImpl : ev (F.coeff j) = Germ.valueRingHom ((F.coeff j : idealMvPowerSeries) : EvalEvalCondition) := rfl
    rw [hvImpl, ← constantHImpl j]
    rfl
  have hG0Impl : ∀ y, G (0, y) = p.eval y := by
    intro y
    rw [eval_eq_sum_range' (n := d + 1)
      (lt_of_le_of_lt natDegree_map_le (Nat.lt_succ_self _))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_map, hgvImpl j]
  have differentiableAtInProof_33 : HasFDerivAt G (fderiv ℂ G (0, y0Impl)) (0, y0Impl) := hPolynomialEqZero_2.differentiableAt.hasFDerivAt
  have hcomp : HasFDerivAt (fun y => G (0, y))
      (fderiv ℂ G (0, y0Impl) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ) y0Impl :=
    differentiableAtInProof_33.comp y0Impl (hasFDerivAt_prodMk_right (0 : ℂ) y0Impl)
  have hpd : HasFDerivAt (fun y => G (0, y))
      (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) ((derivative p).eval y0Impl)) y0Impl := by
    have hfunImpl : (fun y => G (0, y)) = fun y => p.eval y := funext hG0Impl
    rw [hfunImpl]
    exact (p.hasDerivAt y0Impl).hasFDerivAt
  have hinv : (fderiv ℂ G (0, y0Impl) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
    rw [hcomp.unique hpd]
    exact continuousLinearMapSmulRight hderImpl
  have hc : ContDiffAt ℂ ω G (0, y0Impl) := hPolynomialEqZero_2.contDiffAt
  have existsIsUnitFactorial_2 : (ω : WithTop ℕ∞) ≠ 0 := by simp
  set ψ := hc.implicitFunction existsIsUnitFactorial_2 hinv
  have hAnalyticAtEqContDiffAtImplicit : AnalyticAt ℂ ψ 0 := (hc.contDiffAt_implicitFunction existsIsUnitFactorial_2 hinv).analyticAt
  have finsuppSingle_54 : ψ 0 = y0Impl := hc.implicitFunction_apply_self existsIsUnitFactorial_2 hinv
  have hIsInvertible : ∀ᶠ x in 𝓝 (0 : ℂ), G (x, ψ x) = G (0, y0Impl) :=
    hc.eventually_apply_implicitFunction existsIsUnitFactorial_2 hinv
  have mvPolynomialEval_42 : G (0, y0Impl) = 0 := by rw [hG0Impl]; exact oneLeExpExp
  refine ⟨mk ψ hAnalyticAtEqContDiffAtImplicit, finsuppSingle_54, ?_⟩
  have key : ((fun x => G (x, ψ x) : ℂ → ℂ) : EvalEvalCondition) = 0 := by
    refine Germ.coe_eq.mpr ?_
    filter_upwards [hIsInvertible] with x hx
    rw [hx, mvPolynomialEval_42]
  have hexpImpl : ((fun x => G (x, ψ x) : ℂ → ℂ) : EvalEvalCondition) =
      ∑ j ∈ Finset.range (d + 1), ((g j : ℂ → ℂ) : EvalEvalCondition) * ((ψ : ℂ → ℂ) : EvalEvalCondition) ^ j := by
    have h := map_sum (Germ.coeRingHom (𝓝 (0 : ℂ))) (fun j => g j * ψ ^ j) (Finset.range (d + 1))
    simp only [map_mul, map_pow] at h
    refine Eq.trans ?_ h
    show ((fun x => G (x, ψ x) : ℂ → ℂ) : EvalEvalCondition) = (((∑ j ∈ Finset.range (d + 1), g j * ψ ^ j) : ℂ → ℂ) : EvalEvalCondition)
    congr 1
    funext x
    simp [G, Finset.sum_apply]
  show eval (mk ψ hAnalyticAtEqContDiffAtImplicit) F = 0
  rw [eval_eq_sum_range]
  apply Subtype.ext
  show idealMvPowerSeries.subtype (∑ j ∈ Finset.range (d + 1), F.coeff j * mk ψ hAnalyticAtEqContDiffAtImplicit ^ j) = idealMvPowerSeries.subtype 0
  rw [map_sum, map_zero, ← key, hexpImpl]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, constantHImpl j]
  rfl

end JInvariantUnlikelyIntersections.P.CoeEqGermTheory

namespace JInvariantUnlikelyIntersections.P

theorem isInvertible : colIdentityMemValuationSubring := CoeEqGermTheory.isRootIdentity_2

end JInvariantUnlikelyIntersections.P
