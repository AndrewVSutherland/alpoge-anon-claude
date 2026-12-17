import P.ShafarevichVarieties.HormanderL2Estimates.QualitativeNaturalAbc8
import P.ShafarevichVarieties.HormanderL2Estimates.Bound

noncomputable section

open MeasureTheory MvPolynomial Metric Filter Topology Arithmetic Arithmetic.Hyperbolic

namespace ProjectiveVarieties
namespace BoundSetLIntegralMonoTheory
variable {n : ℕ}

theorem logBound_2 (ξ : Space n) : 1 ≤ 1 + detIdentity ξ := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
theorem completionIdentityPos (Z : UniformlyEncardCondition n) (a : ℕ) {q : Space n × ℂ} (h : q ∈ Z.pts) : 0 < Z.completionIdentity a q.1 :=
  pow_pos (div_pos (norm_pos_iff.2 h.2) (pow_pos (by linarith [logBound_2 q.1]) _)) _
theorem intermediateFieldGt {Z : UniformlyEncardCondition n} {U U' : Set (Space n)} {t : Space n → ℂ} (h : Z.IsOpenDifferentiableOnCondition U t) (o : IsOpen U') (s : U' ⊆ U) : Z.IsOpenDifferentiableOnCondition U' t :=
  ⟨o, h.2.1.mono s, fun ξ m => h.2.2 ξ (s m)⟩
theorem aevalDistinct (P : MvPolynomial (Fin n) ℂ) : Differentiable ℂ fun ξ : Space n => eval ξ P :=
  fun ξ => (AnalyticOnNhd.eval_mvPolynomial P ξ (Set.mem_univ _)).differentiableAt
theorem differentiableAtGtTop {Z : UniformlyEncardCondition n} {h : Space n × ℂ → ℂ} (a : Z.DifferentiableOnCondition h) (k : ℕ) : Z.DifferentiableOnCondition fun p => eval p.1 Z.metricStrictBound ^ k * h p :=
  fun U t s => ((aevalDistinct Z.metricStrictBound).differentiableOn.fun_pow k).fun_mul (a U t s)

theorem starRingEndEqPadicAlgCl (z : ExplicitBoundsAndL2Inputs) (Z : UniformlyEncardCondition n) (a : ℕ) : ∃ e : ℕ, ∀ (h : Space n × ℂ → ℂ) (A : ℝ) (j : ℕ), Z.DifferentiableOnCondition h →
    Z.NNRealCompletionIdentityCondition a (fun p => A + j * Real.log (1 + detIdentity p.1)) h → ∃ S, ∀ p ∈ Z.pts, derivationInProof_2 S p = eval p.1 Z.metricStrictBound ^ e * h p := by
  obtain ⟨E, E', p⟩ := z.pointwise n 0 0 a Z (fun _ => Polynomial.C (Z.metricStrictBound ^ 0)) rfl
  obtain ⟨e, g⟩ := z.birationalInProof_6 n Z
  refine ⟨e + E, fun h A j b c => ?_⟩
  obtain ⟨B, hB⟩ := p h _ 0 j A b c fun p _ => by simp
  obtain ⟨S, -, hS⟩ := g _ (differentiableAtGtTop b E) ⟨1 + B, j + E', fun p m => by
    have x := hB p m
    have y := one_le_pow₀ (n := j + E') (logBound_2 p.1)
    rw [pow_zero, mul_one] at x
    nlinarith [sq_nonneg (‖eval p.1 Z.metricStrictBound ^ E * h p‖ - 1), norm_nonneg (eval p.1 Z.metricStrictBound ^ E * h p)]⟩
  exact ⟨S, fun p m => (hS p m).trans (by ring)⟩
end BoundSetLIntegralMonoTheory
open BoundSetLIntegralMonoTheory

theorem qualitativeNaturalAbc_12 : ExplicitBoundsAndL2Inputs → SpaceNNRealCondition_2 → SpacePtsCondition_5 := fun z sg n c Z W π B ad lp grImpl => by
  obtain ⟨a, l, h, B₁, hh, ⟨q₀, m₀, ne⟩, ms⟩ := sg n (2 * n + 1) Z W ad
  obtain ⟨e, evalIdentity_4⟩ := starRingEndEqPadicAlgCl z Z a
  obtain ⟨B', d, B1Impl, hd⟩ := rankLePow Z.metricStrictBound
  have valuationLePow := fun q (m : q ∈ Z.pts) => bound' (Nat.succ_ne_zero (2 * n)) (ad.1 q m)
    (bound (2 * n + 1) (logBound_2 q.1) B1Impl (hd q.1) (grImpl q m))
  have K0 : 0 < ((|B| + B' ^ c) * B' ^ c) ^ (2 * n + 1) := by positivity
  generalize ((|B| + B' ^ c) * B' ^ c) ^ (2 * n + 1) = K at valuationLePow K0
  generalize (c + d * c + d * c) * (2 * n + 1) = k at valuationLePow
  generalize c * (2 * n + 1) = b at valuationLePow
  obtain ⟨S, hS⟩ := evalIdentity_4 _ (Real.log K) (k + l) (differentiableAtGtTop hh b) ⟨B₁, fun U t s => le_trans (setLIntegral_mono' s.1.measurableSet fun ξ m => ENNReal.ofReal_le_ofReal
    (expBound (completionIdentityPos Z a (s.2.2 ξ m)).le (lt_max_of_lt_right one_pos) (one_pos.trans_le (logBound_2 ξ)) K0 (valuationLePow _ (s.2.2 ξ m)).1)) (ms 1 one_pos U t s)⟩
  refine ⟨S, ⟨q₀, m₀, (hS _ m₀).trans_ne (mul_ne_zero (pow_ne_zero _ m₀.2) (mul_ne_zero (pow_ne_zero _ m₀.2) ne))⟩, fun q m w => ?_, fun hπ pos => ?_⟩
  · obtain ⟨a', ha⟩ := (z.openPartialHomeomorphEqTarget n 0 0 Z Fin.elim0).2.2.exists
    obtain ⟨-, -, t, s, e', -⟩ := ha q m
    obtain ⟨y, _⟩ := q
    obtain rfl : t y = _ := e'
    have ackBound_4 := completionIdentityPos Z a' m
    obtain ⟨C, hC⟩ := lp _ t s y (mem_ball_self ackBound_4) w
    have cn : Continuous fun ξ : Space n => detIdentity ξ := by unfold detIdentity; fun_prop
    have c1 : ContinuousAt (fun ξ => Z.completionIdentity a ξ) y :=
      ((aevalDistinct Z.metricStrictBound).continuous.norm.continuousAt.div₀ ((cn.const_add 2).pow a).continuousAt (pow_pos (by linarith [logBound_2 y]) _).ne').pow a
    have c2 : ContinuousAt (fun ξ => h (ξ, t ξ)) y := (hh _ t s).continuousOn.continuousAt (ball_mem_nhds y ackBound_4)
    have c3Impl : ContinuousAt (fun ξ : Space n => (l : ℝ) * Real.log (1 + detIdentity ξ)) y :=
      ((cn.const_add 1).continuousAt.log (one_pos.trans_le (logBound_2 y)).ne').const_mul _
    have ofNatCond : ContinuousAt (fun ξ => Z.completionIdentity a ξ * ‖h (ξ, t ξ)‖ ^ 2) y := c1.mul (c2.norm.pow 2)
    have g0Impl : 0 < Z.completionIdentity a y := completionIdentityPos (q := (y, t y)) Z a m
    have : h (y, t y) = 0 := by
      by_contra ne
      have pairIdentity : 0 < Z.completionIdentity a y * ‖h (y, t y)‖ ^ 2 := mul_pos g0Impl (pow_pos (norm_pos_iff.2 ne) 2)
      refine existsBetweenMulPos (B := B₁) (W := fun ξ => W (ξ, t ξ)) ackBound_4 ofNatCond c3Impl pairIdentity hC fun r hr ε ε0 => ?_
      exact ms ε ε0 (ball y r) t (intermediateFieldGt s isOpen_ball (ball_subset_ball hr))
    rw [hS _ m, this, mul_zero, mul_zero]
  · obtain ⟨S', hS'⟩ := evalIdentity_4 (fun p => eval p.1 Z.metricStrictBound ^ b * π p * h p) (Real.log K) (k + l) (fun U t s => (differentiableAtGtTop hπ b U t s).fun_mul (hh U t s))
      ⟨B₁, fun U t s => integralLeB (W := fun ξ => W (ξ, t ξ)) (fun ξ m => pos _ (s.2.2 ξ m)) _ fun ε ε0 => by
        have o := (ad.2.2.1 U t s).isOpen_inter_preimage s.1 (isOpen_Ioi (a := ε))
        refine le_trans (setLIntegral_mono' o.measurableSet fun ξ m => ENNReal.ofReal_le_ofReal ?_) (ms ε ε0 _ t (intermediateFieldGt s o Set.inter_subset_left))
        refine expBound (completionIdentityPos Z a (s.2.2 ξ m.1)).le (lt_max_of_lt_right ε0) (one_pos.trans_le (logBound_2 ξ)) K0 ?_
        rw [max_eq_left (le_of_lt m.2)]
        exact (valuationLePow _ (s.2.2 ξ m.1)).2⟩
    exact ⟨S', fun q m => by rw [hS' q m, hS q m]; ring⟩

end ProjectiveVarieties
