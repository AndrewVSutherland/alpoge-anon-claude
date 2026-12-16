import Mathlib
import P.EllipticTranscendence.ModularGroupAction.ArithmeticActionIdentity
import P.EllipticTranscendence.HolomorphicPointCounting.CountableIdentity

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory

open Filter Topology UpperHalfPlane Metric
open scoped MatrixGroups

theorem yBound {α : Type*} (s : Finset α) (f : α → ℝ) : ∃ Y : ℝ, ∀ a ∈ s, f a ≤ Y :=
  ⟨∑ a ∈ s, |f a|, fun a ha =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun a => |f a|) (fun _ _ => abs_nonneg _) ha)⟩

theorem valueNeZero_199 (u : ℂ) : eeImpl u ≠ 0 := Complex.exp_ne_zero _

theorem differentiableInProof_4 : Differentiable ℂ eeImpl := fun u =>
  ((differentiableAt_id.const_mul (2 * Real.pi * Complex.I))).cexp

theorem addEqPow_15 (e : ℕ) (u w : ℂ) : eeImpl ((e : ℂ) * u + w) = eeImpl u ^ e * eeImpl w := by
  unfold eeImpl
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  ring

theorem normBoundInProof_22 {ε : ℝ} (hε : 0 < ε) : ∃ Y : ℝ, 0 ≤ Y ∧ ∀ u : ℂ, Y ≤ u.im → ‖eeImpl u‖ < ε := by
  refine ⟨|Real.log ε| + 1, by positivity, fun u hu => ?_⟩
  rw [normEqExp]
  calc Real.exp (-2 * Real.pi * u.im) < Real.exp (Real.log ε) := by
        apply Real.exp_lt_exp.mpr
        have h1 : -|Real.log ε| ≤ Real.log ε := neg_abs_le _
        have h2 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
        have h3 : 0 ≤ u.im := by linarith [abs_nonneg (Real.log ε)]
        nlinarith [mul_nonneg (sub_nonneg.mpr h2) h3]
    _ = ε := Real.exp_log hε

theorem cDistinct_7 (hJ1 : LamAlgebraicNumbersCondition) (c : ℂ) : ∃ z ∈ HsInProof, upperHalfPlaneOfComplex z ≠ c := by
  obtain ⟨ContainsSpecialLinearPtsCondition, C, hY⟩ := hJ1.2.2.2.2.2
  have hm := le_max_right ContainsSpecialLinearPtsCondition (0 : ℝ)
  have hm' := le_max_left ContainsSpecialLinearPtsCondition (0 : ℝ)
  have ha := abs_nonneg C
  have hb := abs_nonneg (Real.log ‖c‖)
  set y : ℝ := max ContainsSpecialLinearPtsCondition 0 + |C| + |Real.log ‖c‖| + 1 with hy
  have toExtInProof_21 : (Complex.I * (y : ℂ)).im = y := by simp
  have hy0 : 0 < y := by linarith
  refine ⟨Complex.I * y, by show 0 < (Complex.I * (y : ℂ)).im; rw [toExtInProof_21]; exact hy0, fun h => ?_⟩
  have hb2 := (hY (Complex.I * y) (by rw [toExtInProof_21]; linarith)).2
  rw [h, toExtInProof_21] at hb2
  have h2 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  nlinarith [le_abs_self C, le_abs_self (Real.log ‖c‖), mul_nonneg (sub_nonneg.mpr h2) hy0.le]

theorem infiniteInProof_2 (hJ1 : LamAlgebraicNumbersCondition) {U : Set ℂ} (hUo : IsOpen U) (hSphereMembership_3 : U ⊆ HsInProof)
    (hNeInProof : U.Nonempty) : (upperHalfPlaneOfComplex '' U).Infinite := by
  intro hfin
  obtain ⟨w, hw⟩ := hNeInProof
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo w hw
  have hcont : ContinuousOn upperHalfPlaneOfComplex (ball w ε) := hJ1.1.1.continuousOn.mono (hball.trans hSphereMembership_3)
  have hconst : ∀ x ∈ ball w ε, upperHalfPlaneOfComplex x = upperHalfPlaneOfComplex w := fun x hx =>
    (convex_ball w ε).isPreconnected.constant_of_mapsTo hfin.isDiscrete hcont
      (fun y hy => ⟨y, hball hy, rfl⟩) hx (mem_ball_self hε)
  have hA : AnalyticOnNhd ℂ (fun z => upperHalfPlaneOfComplex z - upperHalfPlaneOfComplex w) HsInProof :=
    (hJ1.1.1.sub (differentiableOn_const _)).analyticOnNhd JInvariantUnlikelyIntersections.A.LePureIffOfNhdsWithinTheory.isOpenInProof_2
  have logHeightLeFinrank : (fun z => upperHalfPlaneOfComplex z - upperHalfPlaneOfComplex w) =ᶠ[𝓝 w] 0 := by
    filter_upwards [ball_mem_nhds w hε] with x hx
    simp [hconst x hx]
  have heq := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    JInvariantUnlikelyIntersections.A.LePureIffOfNhdsWithinTheory.isPreconnectedInProof (hSphereMembership_3 hw) logHeightLeFinrank
  obtain ⟨z, hz, hNeInProof⟩ := cDistinct_7 hJ1 (upperHalfPlaneOfComplex w)
  exact hNeInProof (sub_eq_zero.mp (heq hz))

theorem meromorphicAtGtMvPolynomial_3 {n : ℕ} (m : Fin n → ℂ → ℂ) (hm : ∀ k, MeromorphicAt (m k) 0)
    (F : MvPolynomial (Fin n) ℂ) :
    MeromorphicAt (fun q => MvPolynomial.eval (fun k => m k q) F) 0 := by
  induction F using MvPolynomial.induction_on with
  | C a => simpa using MeromorphicAt.const a 0
  | add p r hp hr =>
    have h : (fun q => MvPolynomial.eval (fun k => m k q) (p + r)) =
        (fun q => MvPolynomial.eval (fun k => m k q) p) +
          (fun q => MvPolynomial.eval (fun k => m k q) r) := by
      funext q
      simp
    rw [h]
    exact hp.add hr
  | mul_X p k hp =>
    have h : (fun q => MvPolynomial.eval (fun k => m k q) (p * MvPolynomial.X k)) =
        (fun q => MvPolynomial.eval (fun k => m k q) p) * m k := by
      funext q
      simp
    rw [h]
    exact hp.mul (hm k)

theorem differentiableOnGtMvPolynomial {n : ℕ} {U : Set ℂ} (m : Fin n → ℂ → ℂ) (hm : ∀ k, DifferentiableOn ℂ (m k) U)
    (F : MvPolynomial (Fin n) ℂ) :
    DifferentiableOn ℂ (fun q => MvPolynomial.eval (fun k => m k q) F) U := by
  induction F using MvPolynomial.induction_on with
  | C a => simpa using differentiableOn_const a
  | add p r hp hr =>
    refine (hp.add hr).congr ?_
    intro x _
    simp
  | mul_X p k hp =>
    refine (hp.mul (hm k)).congr ?_
    intro x _
    simp

theorem differentiableOnGt_11 (hJ1 : LamAlgebraicNumbersCondition) {n : ℕ} (P : cardCharZero n) (k : Fin n) :
    DifferentiableOn ℂ (fun u => upperHalfPlaneOfComplex (P.β u k)) HsInProof := by
  intro u hu
  have hφ : DifferentiableAt ℂ (P.φ k) (eeImpl u) :=
    (P.diff k).differentiableAt (isOpen_ball.mem_nhds (ballMembership_2 hu))
  have h1 : DifferentiableAt ℂ (fun u => (P.e k : ℂ) * u + P.φ k (eeImpl u)) u :=
    (differentiableAt_id.const_mul _).add (hφ.comp u (differentiableInProof_4 u))
  have h2 : DifferentiableAt ℂ upperHalfPlaneOfComplex (P.β u k) :=
    hJ1.1.1.differentiableAt (JInvariantUnlikelyIntersections.A.LePureIffOfNhdsWithinTheory.isOpenInProof_2.mem_nhds (ltOfLtOfLeMem P hu k))
  exact (h2.comp u h1).differentiableWithinAt

theorem existsMeromorphicAt (hJ1 : LamAlgebraicNumbersCondition) {n : ℕ} (P : cardCharZero n) (k : Fin n) :
    ∃ m : ℂ → ℂ, MeromorphicAt m 0 ∧ ∃ Y : ℝ, ∀ u : ℂ, Y ≤ u.im → upperHalfPlaneOfComplex (P.β u k) = m (eeImpl u) := by
  have hφ : AnalyticAt ℂ (P.φ k) 0 :=
    (P.diff k).analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  by_cases he : P.e k = 0
  · have hH : P.φ k 0 ∈ HsInProof := lt_of_lt_of_le P.hValuePos_16 (P.hBallBound k 0 h0)
    have hj : AnalyticAt ℂ upperHalfPlaneOfComplex (P.φ k 0) :=
      hJ1.1.1.analyticAt (JInvariantUnlikelyIntersections.A.LePureIffOfNhdsWithinTheory.isOpenInProof_2.mem_nhds hH)
    refine ⟨fun q => upperHalfPlaneOfComplex (P.φ k q), (hj.comp hφ).meromorphicAt, 0, fun u _ => ?_⟩
    simp [cardCharZero.β, he]
  · obtain ⟨ContainsSpecialLinearPtsCondition, C, hY⟩ := hJ1.2.2.2.2.2
    have hee : AnalyticAt ℂ eeImpl (P.φ k 0) := differentiableInProof_4.analyticAt _
    have hinImpl : AnalyticAt ℂ (fun q => q ^ P.e k * eeImpl (P.φ k q)) 0 :=
      (analyticAt_id.pow _).mul (hee.comp hφ)
    have hLogEqAddNonneg : (fun q : ℂ => q ^ P.e k * eeImpl (P.φ k q)) 0 = 0 := by simp [he]
    have hh : AnalyticAt ℂ (fun q => haveILimUnder (q ^ P.e k * eeImpl (P.φ k q))) 0 :=
      AnalyticAt.comp_of_eq (g := haveILimUnder) hJ1.2.2.2.1 hinImpl hLogEqAddNonneg
    refine ⟨fun q => (haveILimUnder (q ^ P.e k * eeImpl (P.φ k q)))⁻¹, hh.meromorphicAt.inv, max ContainsSpecialLinearPtsCondition 1,
      fun u hu => ?_⟩
    have hu1 : 1 ≤ u.im := le_trans (le_max_right _ _) hu
    have huH : u ∈ HsInProof := show 0 < u.im by linarith
    have himImpl := ballMembershipMulNonnegLe P huH k
    have hbe : (P.β u k).im = (P.e k : ℝ) * u.im + (P.φ k (eeImpl u)).im := by
      simp [cardCharZero.β, Complex.add_im, Complex.mul_im]
    have he1 : (1 : ℝ) ≤ P.e k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr he
    have hInjectiveEqMvPolynomial := P.hBallBound k (eeImpl u) (ballMembership_2 huH)
    have hgeImpl : ContainsSpecialLinearPtsCondition ≤ (P.β u k).im := by
      rw [hbe]
      nlinarith [le_max_left ContainsSpecialLinearPtsCondition 1, P.hValuePos_16, mul_le_mul_of_nonneg_right he1 (by linarith : (0:ℝ) ≤ u.im)]
    have h1 := (hY (P.β u k) hgeImpl).1
    have h2 : eeImpl (P.β u k) = eeImpl u ^ P.e k * eeImpl (P.φ k (eeImpl u)) := addEqPow_15 _ _ _
    rw [h2] at h1
    exact eq_inv_of_mul_eq_one_left h1

theorem mvPolynomialNeZero_4 (hJ1 : LamAlgebraicNumbersCondition) {n : ℕ} (P : cardCharZero n) (F : MvPolynomial (Fin n) ℂ) :
    (∀ u ∈ HsInProof, MvPolynomial.eval (ballInProof (P.β u)) F = 0) ∨
      ∃ Y : ℝ, ∀ u : ℂ, Y ≤ u.im → MvPolynomial.eval (ballInProof (P.β u)) F ≠ 0 := by
  choose m hm hDerivationMembership hSubgroupZModEqSubmodule using existsMeromorphicAt hJ1 P
  obtain ⟨hMap_4, hHahnSeriesIdentity⟩ := yBound Finset.univ hDerivationMembership
  have key : ∀ u : ℂ, hMap_4 ≤ u.im →
      MvPolynomial.eval (ballInProof (P.β u)) F = MvPolynomial.eval (fun k => m k (eeImpl u)) F := by
    intro u hu
    rw [show ballInProof (P.β u) = fun k => m k (eeImpl u) from
      funext fun k => hSubgroupZModEqSubmodule k u ((hHahnSeriesIdentity k (Finset.mem_univ _)).trans hu)]
  rcases (meromorphicAtGtMvPolynomial_3 m hm F).eventually_eq_zero_or_eventually_ne_zero with h | h
  · left
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
    obtain ⟨hMap_6, _, hee⟩ := normBoundInProof_22 hε
    set Y := max (max hMap_4 hMap_6) 1 with hAlgebraMapEqAeval
    have hz : ∀ u : ℂ, Y < u.im → MvPolynomial.eval (ballInProof (P.β u)) F = 0 := fun u hu => by
      have h1 : hMap_4 ≤ u.im := by linarith [le_max_left hMap_4 hMap_6, le_max_left (max hMap_4 hMap_6) 1]
      have h2 : hMap_6 ≤ u.im := by linarith [le_max_right hMap_4 hMap_6, le_max_left (max hMap_4 hMap_6) 1]
      rw [key u h1]
      exact hball (by rw [dist_zero_right]; exact hee u h2)
        (Set.mem_compl_singleton_iff.mpr (valueNeZero_199 u))
    have hA : AnalyticOnNhd ℂ (fun u => MvPolynomial.eval (ballInProof (P.β u)) F) HsInProof :=
      (differentiableOnGtMvPolynomial (fun k u => upperHalfPlaneOfComplex (P.β u k)) (fun k => differentiableOnGt_11 hJ1 P k) F).analyticOnNhd
        JInvariantUnlikelyIntersections.A.LePureIffOfNhdsWithinTheory.isOpenInProof_2
    have hLeMaxRightIdentity_40 : (1 : ℝ) ≤ Y := le_max_right _ _
    have hu0 : (Complex.I * ((Y + 1 : ℝ) : ℂ)).im = Y + 1 := by simp
    have logHeightLeFinrank : (fun u => MvPolynomial.eval (ballInProof (P.β u)) F) =ᶠ[𝓝 (Complex.I * ((Y + 1 : ℝ) : ℂ))] 0 := by
      have hO : {u : ℂ | Y < u.im} ∈ 𝓝 (Complex.I * ((Y + 1 : ℝ) : ℂ)) :=
        (isOpen_lt continuous_const Complex.continuous_im).mem_nhds (by
          show Y < (Complex.I * ((Y + 1 : ℝ) : ℂ)).im
          rw [hu0]
          linarith)
      filter_upwards [hO] with u hu using hz u hu
    intro u hu
    exact hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero JInvariantUnlikelyIntersections.A.LePureIffOfNhdsWithinTheory.isPreconnectedInProof
      (show 0 < (Complex.I * ((Y + 1 : ℝ) : ℂ)).im by rw [hu0]; linarith) logHeightLeFinrank hu
  · right
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
    obtain ⟨hMap_6, _, hee⟩ := normBoundInProof_22 hε
    refine ⟨max hMap_4 hMap_6, fun u hu => ?_⟩
    rw [key u (le_trans (le_max_left _ _) hu)]
    exact hball (by rw [dist_zero_right]; exact hee u (le_trans (le_max_right _ _) hu))
      (Set.mem_compl_singleton_iff.mpr (valueNeZero_199 u))

theorem existsMvPolynomialEval (hJ1 : LamAlgebraicNumbersCondition) {n : ℕ} (B : Finset (cardCharZero n))
    (G : Finset (MvPolynomial (Fin n) ℂ)) :
    ∃ Y : ℝ, ∀ P ∈ B, ∀ u : ℂ, Y ≤ u.im → ballInProof (P.β u) ∈ mvPolynomialEval_6 G →
      ∀ u' ∈ HsInProof, ballInProof (P.β u') ∈ mvPolynomialEval_6 G := by
  have h : ∀ (P : cardCharZero n) (F : MvPolynomial (Fin n) ℂ), ∃ Y : ℝ,
      (∀ u ∈ HsInProof, MvPolynomial.eval (ballInProof (P.β u)) F = 0) ∨
        ∀ u : ℂ, Y ≤ u.im → MvPolynomial.eval (ballInProof (P.β u)) F ≠ 0 := by
    intro P F
    rcases mvPolynomialNeZero_4 hJ1 P F with h | ⟨Y, hY⟩
    exacts [⟨0, Or.inl h⟩, ⟨Y, Or.inr hY⟩]
  choose PosDefCondition hTendstoIdentity_2 using h
  obtain ⟨Y, hY⟩ := yBound (B ×ˢ G) (fun p => PosDefCondition p.1 p.2)
  refine ⟨Y, fun P hP u hu hV u' hu' F hF => ?_⟩
  rcases hTendstoIdentity_2 P F with h | h
  · exact h u' hu'
  · exact absurd (hV F hF) (h u ((hY (P, F) (Finset.mem_product.mpr ⟨hP, hF⟩)).trans hu))

theorem overInProof_4 {n : ℕ} (V : MvPolynomialPolynomialConstBallData n) (P : cardCharZero n) (i : Fin n)
    (hconst : ∀ k, k ∉ V.S → P.e k = 0 ∧ ∃ z : ℂ, ∀ u ∈ HsInProof, P.β u k = z)
    (hinf : (upperHalfPlaneOfComplex '' ((fun u => P.β u i) '' HsInProof)).Infinite)
    (hV : ∀ u ∈ HsInProof, ballInProof (P.β u) ∈ V.V) : Over P V := by
  refine ⟨hV, hconst, fun k hk ⟨w, hw⟩ => hinf ?_⟩
  refine ((V.fibre k hk (upperHalfPlaneOfComplex w)).image (fun x => x i)).subset ?_
  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  exact ⟨ballInProof (P.β u), ⟨hV u hu, by simp [ballInProof, hw u hu]⟩, rfl⟩

end JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory
