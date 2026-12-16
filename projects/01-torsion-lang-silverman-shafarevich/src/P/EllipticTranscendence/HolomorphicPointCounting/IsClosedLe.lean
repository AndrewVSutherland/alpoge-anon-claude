import Mathlib
import P.EllipticTranscendence.HolomorphicPointCounting.DifferentiableOnBallCondition
import P.EllipticTranscendence.HolomorphicPointCounting.CardSigmaCardFin
import P.EllipticTranscendence.HolomorphicPointCounting.BallClosedBall
import P.EllipticTranscendence.HolomorphicPointCounting.CountableIdentity

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.A.MemBallMaxSynthPendingDepthTheory

open Metric JInvariantUnlikelyIntersections.A.MaxSynthPendingDepthSubsingletonTheory

noncomputable section

theorem subStrictBound_11 {z ζ : ℂ} {s : ℝ} (h : z ∈ ball ζ s) : |z.re - ζ.re| < s ∧ |z.im - ζ.im| < s := by
  rw [mem_ball, dist_eq_norm] at h
  exact ⟨lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (z - ζ)) h,
    lt_of_le_of_lt (by simpa using Complex.abs_im_le_norm (z - ζ)) h⟩

theorem ballInclusionInProof {ζ : ℂ} {s : ℝ} (h : s ≤ ζ.im) : ball ζ s ⊆ HsInProof := fun z hz => by
  have := (subStrictBound_11 hz).2
  show 0 < z.im
  rw [abs_lt] at this
  linarith

def isClosedLe (y1Impl : ℝ) : Set ℂ := {u | 0 ≤ u.re ∧ u.re ≤ 1 ∧ y1Impl ≤ u.im ∧ u.im ≤ y1Impl + 1}

theorem isCompactInProof_8 (y1Impl : ℝ) : IsCompact (isClosedLe y1Impl) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact ((isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re continuous_const).inter
      ((isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le Complex.continuous_im continuous_const))))
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨|y1Impl| + 2, fun u hu => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hu
    rw [mem_closedBall, dist_zero_right]
    refine (Complex.norm_le_abs_re_add_abs_im u).trans ?_
    rw [abs_of_nonneg h1]
    have : |u.im| ≤ |y1Impl| + 1 := by
      rw [abs_le]
      constructor <;> cases abs_cases y1Impl <;> linarith
    linarith

theorem interLeMax (h6Impl : CardBallCondition) (h7 : DifferentiableOnBallCondition_5) (N δ : ℕ) (g : Fin N → ℂ → ℂ) (m p : ℕ)
    (hg : ∀ j, DifferentiableOn ℂ (g j) (ball 0 1)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)]
      (c : ∀ a, ℂ → J a → ℂ) (w : ∀ a, J a → Fin (δ + 1) → Fin N → ℂ) (r η : ℝ),
      Fintype.card ι ≤ p → (∀ a, Fintype.card (J a) ≤ m) →
      (∀ a α, ∀ u ∈ HsInProof, c a u α = ballInProof_5 g (w a α) u) →
      (∀ a, ∃ α, ∃ u ∈ HsInProof, c a u α ≠ 0) →
      0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 → ∀ y0Impl y1Impl : ℝ,
      MvPolynomialSubmoduleSubgroupData c r η (R ∩ {u | y0Impl ≤ u.im ∧ u.im ≤ y1Impl})
        ((max (y1Impl - y0Impl) 0 + 2) * (D * r⁻¹ ^ 2 * Real.log (1 / η))) := by
  obtain ⟨μ, κ, hMulLeMulOfNonnegLeftIdentity⟩ := h7 N δ g hg
  set realInProof_50 := max κ 1 with hOneStrictBound_3
  have hLeMaxRightIdentity : 1 ≤ realInProof_50 := le_max_right _ _
  obtain ⟨evalNeEvalEval, toAffineInProof_5⟩ := h6Impl μ realInProof_50 m p
  have hθ : 0 < aevalIdentity_4 μ realInProof_50 := aevalIdentityPos μ realInProof_50 hLeMaxRightIdentity
  have hOneLeExp : aevalIdentity_4 μ realInProof_50 ≤ 1 := aevalIdentityLeOne μ realInProof_50 hLeMaxRightIdentity
  have hε : 0 < aevalIdentity_4 μ realInProof_50 * (1 / 4) / 2 := by positivity
  obtain ⟨t, htsImpl, htf, hcov⟩ := finite_cover_balls_of_compact (isCompactInProof_8 1) hε
  refine ⟨max ((htf.toFinset.card : ℝ) * evalNeEvalEval) 0, le_max_right _ _, ?_⟩
  intro ι _ J _ c w r η hι hJImpl hc hNeInProof hr0 hr1 hValueNonneg_21 hOneBound_22 y0Impl y1Impl
  have differentiableOnEqExp : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [le_div_iff₀ hValueNonneg_21]; linarith)
  have hNBound_4 : 0 ≤ r⁻¹ ^ 2 * Real.log (1 / η) := by positivity
  have hball : ∀ naturalInProof_46 ∈ R, MvPolynomialSubmoduleSubgroupData c r η (ball naturalInProof_46 (aevalIdentity_4 μ realInProof_50 * (1 / 4) / 2))
      (evalNeEvalEval * r⁻¹ ^ 2 * Real.log (1 / η)) := by
    intro naturalInProof_46 hValueNonneg_2
    obtain ⟨hCoeffIdentity_11, hAbsReLeNormIdentity_2, himImpl⟩ := hValueNonneg_2
    have hsub3 : ball naturalInProof_46 (3 * (1 / 4)) ⊆ HsInProof := ballInclusionInProof (by linarith)
    apply toAffineInProof_5 ι J c naturalInProof_46 (1 / 4) r η hι hJImpl (by norm_num) ?_ ?_ hr0 hr1 hValueNonneg_21 hOneBound_22
    · intro a α
      by_cases hz : ∃ u ∈ HsInProof, ballInProof_5 g (w a α) u ≠ 0
      · right
        intro ζ hζ
        obtain ⟨hr, hi⟩ := subStrictBound_11 hζ
        rw [abs_lt] at hr hi
        have hSubringIdentity_7 : ζ ∈ subsemiringMvPolynomial := ⟨by nlinarith, by nlinarith, by nlinarith⟩
        have htd := leTransDistNonneg _ _ _ _ _ _ _ (hMulLeMulOfNonnegLeftIdentity (w a α) hz ζ hSubringIdentity_7) le_rfl (le_max_left κ 1)
        refine memBallSelfNhds JInvariantUnlikelyIntersections.A.LePureIffOfNhdsWithinTheory.isOpenInProof_2 (by norm_num) (ballInclusionInProof ?_) (fun u hu => (hc a α u hu).symm) htd
        have : (3 : ℝ) / 4 ≤ ζ.im := hSubringIdentity_7.2.2
        linarith
      · left
        push Not at hz
        intro z hz'
        rw [hc a α z (hsub3 hz')]
        exact hz z (hsub3 hz')
    · intro a
      obtain ⟨α, u, hu, hUNeDivNeZero⟩ := hNeInProof a
      refine ⟨α, ?_⟩
      have hz : ∃ u ∈ HsInProof, ballInProof_5 g (w a α) u ≠ 0 := ⟨u, hu, by rwa [← hc a α u hu]⟩
      have hSubringIdentity_7 : naturalInProof_46 ∈ subsemiringMvPolynomial := ⟨by linarith, by linarith, by linarith⟩
      obtain ⟨-, -, l, -, halImpl, -⟩ := hMulLeMulOfNonnegLeftIdentity (w a α) hz naturalInProof_46 hSubringIdentity_7
      by_contra hallImpl
      push Not at hallImpl
      apply halImpl
      refine valueEqZero_504 (s := 3 * (1 / 4)) (by norm_num) (fun z hz' => ?_) l
      rw [← hc a α z (hsub3 hz')]
      exact hallImpl z hz'
  have prodMulDistribHprod : ∀ y1Impl : ℝ, 1 ≤ y1Impl → MvPolynomialSubmoduleSubgroupData c r η (isClosedLe y1Impl)
      (max ((htf.toFinset.card : ℝ) * evalNeEvalEval) 0 * r⁻¹ ^ 2 * Real.log (1 / η)) := by
    intro y1Impl hy1
    let e := htf.toFinset.equivFin
    let isMaximalIffAlgebraMap : Fin htf.toFinset.card → ℂ :=
      fun j => ((e.symm j : htf.toFinset) : ℂ) + ((y1Impl - 1 : ℝ) : ℂ) * Complex.I
    have hctr : ∀ j, isMaximalIffAlgebraMap j ∈ R := fun j => by
      obtain ⟨h1, h2, h3, -⟩ := htsImpl (htf.mem_toFinset.1 (e.symm j).2)
      refine ⟨?_, ?_, ?_⟩ <;> simp [isMaximalIffAlgebraMap] <;> linarith
    have hU := cardSigmaCardFin_2 ι J c r η htf.toFinset.card
      (fun j => ball (isMaximalIffAlgebraMap j) (aevalIdentity_4 μ realInProof_50 * (1 / 4) / 2))
      (fun _ => evalNeEvalEval * r⁻¹ ^ 2 * Real.log (1 / η)) (fun j => hball (isMaximalIffAlgebraMap j) (hctr j))
    refine memIUnion c r η hU ?_ ?_
    · intro z hz
      obtain ⟨h1, h2, h3, h4⟩ := hz
      have hz1Impl : z - ((y1Impl - 1 : ℝ) : ℂ) * Complex.I ∈ isClosedLe 1 := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
      obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.1 (hcov hz1Impl)
      refine Set.mem_iUnion.2 ⟨e ⟨x, htf.mem_toFinset.2 hx⟩, ?_⟩
      show z ∈ ball (((e.symm (e ⟨x, htf.mem_toFinset.2 hx⟩) : htf.toFinset) : ℂ) +
        ((y1Impl - 1 : ℝ) : ℂ) * Complex.I) _
      rw [Equiv.symm_apply_apply]
      rw [mem_ball, dist_eq_norm] at hzx ⊢
      convert hzx using 2
      simp only
      ring
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have := le_max_left ((htf.toFinset.card : ℝ) * evalNeEvalEval) 0
      nlinarith
  obtain ⟨S, hS, hValuationIdentity_2⟩ := sMembership_7 1 y0Impl y1Impl one_pos
  have := cardSigmaCardFin c r η (R ∩ {u | y0Impl ≤ u.im ∧ u.im ≤ y1Impl}) (fun u => ⌊u.im / 1⌋) S
    (max (y1Impl - y0Impl) 0 + 2) (max ((htf.toFinset.card : ℝ) * evalNeEvalEval) 0 * r⁻¹ ^ 2 * Real.log (1 / η))
    (fun u hu => hValuationIdentity_2 u.im hu.2.1 hu.2.2) (by simpa using hS) (by positivity) ?_
  · convert this using 1
  · intro n _
    refine memIUnion c r η (prodMulDistribHprod (max (n : ℝ) 1) (le_max_right _ _)) ?_ le_rfl
    rintro u ⟨⟨⟨h1, h2, h3⟩, -⟩, hn⟩
    simp only [div_one] at hn
    have hfl := Int.floor_le u.im
    have hlt := Int.lt_floor_add_one u.im
    rw [hn] at hfl hlt
    have hn1 : (1 : ℝ) ≤ n := by
      have : (1 : ℤ) ≤ n := by
        rw [← hn]
        exact Int.le_floor.2 (by simpa using h3)
      exact_mod_cast this
    rw [max_eq_left hn1]
    exact ⟨h1, h2, hfl, by linarith⟩

end

end JInvariantUnlikelyIntersections.A.MemBallMaxSynthPendingDepthTheory
