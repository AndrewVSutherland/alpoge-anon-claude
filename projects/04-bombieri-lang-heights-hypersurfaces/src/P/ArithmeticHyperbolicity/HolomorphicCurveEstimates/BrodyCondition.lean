import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.ToSpaceImpl
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.DifferentiableOnEqBall
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.SpaceEqBall
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.SpaceNeDeriv

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic.Hyperbolic

private lemma addIdentity_284 (hG : DepLamAllDepData) {N : ℕ} {y : Space N} (hy : y ≠ 0) (V : Space N) {c : ℂ}
    (hc : c ≠ 0) (a : ℂ) : measurableEqCons (c • y) (c • V + a • y) = measurableEqCons y V :=
  (((hG N 0).2 y hy).2 V).2.2.2 c a hc

private lemma normLeDetIdentity_2 {N : ℕ} (v : Space N) (i : Fin N) : ‖v i‖ ^ 2 ≤ detIdentity v :=
  Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)

private lemma normLeSqrt_2 {N : ℕ} {v : Space N} {b : ℝ} (h : detIdentity v ≤ b) : ‖v‖ ≤ Real.sqrt b :=
  (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i =>
    (le_abs_self _).trans (Real.abs_le_sqrt ((normLeDetIdentity_2 v i).trans h))

private lemma normIdentity_3 {N : ℕ} (c : ℂ) (v : Space N) : detIdentity (c • v) = ‖c‖ ^ 2 * detIdentity v := by
  simp [detIdentity, Finset.mul_sum, mul_pow]

private lemma continuousDetIdentity {N : ℕ} : Continuous (detIdentity : Space N → ℝ) := by
  unfold detIdentity; fun_prop

private lemma detIdentityEqZero_2 {N : ℕ} : detIdentity (0 : Space N) = 0 := by simp [detIdentity]

private lemma arithmeticPos_2 {N : ℕ} {v : Space N} (hvImpl : v ≠ 0) : 0 < detIdentity v := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h; push Not at h; exact hvImpl (funext h)
  exact (by positivity : 0 < ‖v i‖ ^ 2).trans_le (normLeDetIdentity_2 v i)

private lemma tendstoGtSpanUniv {N : ℕ} {y V : Space N} (hy : y ≠ 0) {spanUniv_3 VsImpl : ℕ → Space N}
    (h1 : Tendsto spanUniv_3 atTop (𝓝 y)) (h2 : Tendsto VsImpl atTop (𝓝 V)) :
    Tendsto (fun k => measurableEqCons (spanUniv_3 k) (VsImpl k)) atTop (𝓝 (measurableEqCons y V)) := by
  have hNeInProof : detIdentity y ^ 2 ≠ 0 := (pow_pos (arithmeticPos_2 hy) 2).ne'
  have hn : Continuous (detIdentity : Space N → ℝ) := continuousDetIdentity
  have hElim : Continuous (fun p : Space N × Space N => star p.1 ⬝ᵥ p.2) :=
    (continuous_fst.star).dotProduct continuous_snd
  have hnum : Continuous (fun p : Space N × Space N => detIdentity p.1 * detIdentity p.2 - ‖star p.1 ⬝ᵥ p.2‖ ^ 2) :=
    ((hn.comp continuous_fst).mul (hn.comp continuous_snd)).sub ((continuous_norm.comp hElim).pow 2)
  have hden : Continuous (fun p : Space N × Space N => detIdentity p.1 ^ 2) := (hn.comp continuous_fst).pow 2
  have hd : ContinuousAt (fun p : Space N × Space N => measurableEqCons p.1 p.2) (y, V) :=
    hnum.continuousAt.div hden.continuousAt hNeInProof
  have h3 : Tendsto (fun k => (spanUniv_3 k, VsImpl k)) atTop (𝓝 (y, V)) := Filter.Tendsto.prodMk_nhds h1 h2
  have h4 := Filter.Tendsto.comp (ContinuousAt.tendsto hd) h3
  exact h4

private lemma valueEqZero_1489 {N : ℕ} (hG : DepLamAllDepData) {y V : Space N} (hy : y ≠ 0)
    (h : ∀ i j, V i * y j = V j * y i) : measurableEqCons y V = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
    by_contra h'; push Not at h'; exact hy (funext h')
  have hV : V = (V i / y i) • y := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination h j i
  have h1 := addIdentity_284 hG hy 0 one_ne_zero (V i / y i)
  simp only [one_smul, smul_zero, zero_add] at h1
  rw [hV, h1]
  simp [measurableEqCons, dotProduct, detIdentity]

private lemma mIdentity_55 : ∃ cenImpl : ℕ → ℂ, ∀ m m' : ℕ, ∀ z,
    z ∈ ball (cenImpl m) ((m : ℝ) + 1) → z ∈ ball (cenImpl m') ((m' : ℝ) + 1) → m = m' := by
  refine ⟨fun m => ((4 * ((m : ℝ) + 1) ^ 2 : ℝ) : ℂ), ?_⟩
  have key : ∀ m m' : ℕ, m < m' → ∀ z, z ∈ ball (((4 * ((m : ℝ) + 1) ^ 2 : ℝ) : ℂ)) ((m : ℝ) + 1) →
      z ∉ ball (((4 * ((m' : ℝ) + 1) ^ 2 : ℝ) : ℂ)) ((m' : ℝ) + 1) := by
    intro m m' hmm z h1 h2
    rw [mem_ball] at h1 h2
    have h3 := dist_triangle_left (((4 * ((m : ℝ) + 1) ^ 2 : ℝ) : ℂ)) (((4 * ((m' : ℝ) + 1) ^ 2 : ℝ) : ℂ)) z
    rw [dist_eq_norm (((4 * ((m : ℝ) + 1) ^ 2 : ℝ) : ℂ)), ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at h3
    have hm : ((m : ℝ) + 1) ≤ (m' : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hmm
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [abs_of_nonpos (by nlinarith)] at h3
    nlinarith
  intro m m' z h1 h2
  rcases lt_trichotomy m m' with h | h | h
  · exact absurd h2 (key m m' h z h1)
  · exact h
  · exact absurd h1 (key m' m h z h2)

theorem brodyCondition_2 : BrodyCondition_2 := by
  intro hL hH hG hBallMembership N S hS hNo
  obtain ⟨hS0, hSc, hToSubringIdentity⟩ := hS
  by_contra hcon
  push Not at hcon
  have hgex : ∀ k : ℕ, ∃ g : ℂ → Space N, DifferentiableOn ℂ g (ball 0 ((k : ℝ) + 1)) ∧
      (∀ z ∈ ball (0 : ℂ) ((k : ℝ) + 1), g z ∈ S) ∧ measurableEqCons (g 0) (deriv g 0) = 1 ∧
      ∀ z ∈ ball (0 : ℂ) ((k : ℝ) + 1), measurableEqCons (g z) (deriv g z) ≤ 16 := by
    intro k
    obtain ⟨X, hX, hBallMembership_5, eqnsInProof_3⟩ := hcon (64 * ((k : ℝ) + 1) ^ 2)
    exact ScompNonemptyClosedBallTheory.spaceEqBall hS0 hX hBallMembership_5 (by positivity) eqnsInProof_3.le
  choose g hgd hgSImpl hg0 ballInProof_15 using hgex
  have hN : (1 : ℝ) ≤ N := by
    have h0 : g 0 0 ≠ 0 := fun h => hS0 (h ▸ hgSImpl 0 0 (mem_ball_self (by positivity)))
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN; exact absurd (Subsingleton.elim _ _) h0
    · exact_mod_cast hN
  have hlift : ∀ m k : ℕ, m < k → ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 ((m : ℝ) + 1)) ∧
      (h 0).im = 0 ∧ ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1),
        Real.exp (-(16 + 1) * ((m : ℝ) + 1) ^ 2) ≤ detIdentity (exp (h z) • g k z) ∧
        detIdentity (exp (h z) • g k z) ≤ N := by
    intro m k hmkImpl
    have : (m : ℝ) + 1 < (k : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hmkImpl
    exact AnalyticAtLogFderivSubTheory.differentiableOnEqBall hL hG hBallMembership hS0 (by positivity) this (by norm_num)
      (hgd k) (hgSImpl k) (ballInProof_15 k)
  choose! h hNatDegreeEqPolynomial listHeightLog coneInProof_47 using hlift
  set G : ℕ → ℕ → ℂ → Space N := fun m k z => exp (h m k z) • g k z with hGdef
  set ψ : ℕ → ℕ → ℂ → ℂ := fun m k z => h (m + 1) k z - h m k z with hDerivativeEqPow
  have hAddEqExp_3 : ∀ m k z, G (m + 1) k z = exp (ψ m k z) • G m k z := by
    intro m k z
    simp only [hGdef, hDerivativeEqPow, smul_smul, ← Complex.exp_add, sub_add_cancel]
  have differentiableAtInProof_33 : ∀ m k : ℕ, m < k → DifferentiableOn ℂ (G m k) (ball 0 ((m : ℝ) + 1)) := by
    intro m k hmkImpl
    have hsub : ball (0 : ℂ) ((m : ℝ) + 1) ⊆ ball 0 ((k : ℝ) + 1) :=
      ball_subset_ball (by exact_mod_cast (Nat.succ_le_succ hmkImpl.le))
    exact (hNatDegreeEqPolynomial m k hmkImpl).cexp.smul ((hgd k).mono hsub)
  have hBallMembership_3 : ∀ m k : ℕ, m < k → ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1), G m k z ∈ S := by
    intro m k hmkImpl z hz
    have hsub : ball (0 : ℂ) ((m : ℝ) + 1) ⊆ ball 0 ((k : ℝ) + 1) :=
      ball_subset_ball (by exact_mod_cast (Nat.succ_le_succ hmkImpl.le))
    exact hToSubringIdentity _ (hgSImpl k z (hsub hz)) _ (Complex.exp_ne_zero _)
  have differentiableOnInProof_13 : ∀ m k : ℕ, m + 1 < k → DifferentiableOn ℂ (ψ m k) (ball 0 ((m : ℝ) + 1)) := by
    intro m k hmkImpl
    have hsub : ball (0 : ℂ) ((m : ℝ) + 1) ⊆ ball 0 (((m + 1 : ℕ) : ℝ) + 1) :=
      ball_subset_ball (by push_cast; linarith)
    exact ((hNatDegreeEqPolynomial (m + 1) k hmkImpl).mono hsub).sub (hNatDegreeEqPolynomial m k (by omega))
  set A : ℕ → ℝ := fun m => Real.log N + 17 * ((m : ℝ) + 2) ^ 2 + 1 with hAEqAdd
  have hLogBound_38 : 0 ≤ Real.log N := Real.log_nonneg hN
  have hToRealEqENNReal : ∀ m, 0 < A m := fun m => by simp only [hAEqAdd]; positivity
  have hByIdentity_529 : ∀ m k : ℕ, m + 1 < k → ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1), |(ψ m k z).re| ≤ A m := by
    intro m k hmkImpl z hz
    have hz' : z ∈ ball (0 : ℂ) (((m + 1 : ℕ) : ℝ) + 1) := ball_subset_ball (by push_cast; linarith) hz
    obtain ⟨l1, u1⟩ := coneInProof_47 m k (by omega) z hz
    obtain ⟨l2Impl, primrecGtUnpair⟩ := coneInProof_47 (m + 1) k hmkImpl z hz'
    change _ ≤ detIdentity (G m k z) at l1
    change detIdentity (G m k z) ≤ _ at u1
    change _ ≤ detIdentity (G (m + 1) k z) at l2Impl
    change detIdentity (G (m + 1) k z) ≤ _ at primrecGtUnpair
    set x := (ψ m k z).re
    have hrel : detIdentity (G (m + 1) k z) = Real.exp (2 * x) * detIdentity (G m k z) := by
      rw [hAddEqExp_3, normIdentity_3, Complex.norm_exp, sq, ← Real.exp_add, two_mul]
    set a := detIdentity (G m k z)
    have hNpos : (0 : ℝ) < N := by linarith
    have hN' : (N : ℝ) = Real.exp (Real.log N) := (Real.exp_log hNpos).symm
    push_cast at l2Impl
    have up : Real.exp (2 * x + (-(16 + 1) * ((m : ℝ) + 1) ^ 2)) ≤ Real.exp (Real.log N) := by
      rw [Real.exp_add, ← hN']
      calc Real.exp (2 * x) * Real.exp (-(16 + 1) * ((m : ℝ) + 1) ^ 2) ≤ Real.exp (2 * x) * a :=
            mul_le_mul_of_nonneg_left l1 (Real.exp_pos _).le
        _ ≤ N := hrel ▸ primrecGtUnpair
    have lo : Real.exp (-(16 + 1) * ((m : ℝ) + 1 + 1) ^ 2) ≤ Real.exp (2 * x + Real.log N) := by
      rw [Real.exp_add, ← hN']
      calc Real.exp (-(16 + 1) * ((m : ℝ) + 1 + 1) ^ 2) ≤ Real.exp (2 * x) * a := hrel ▸ l2Impl
        _ ≤ Real.exp (2 * x) * N := mul_le_mul_of_nonneg_left u1 (Real.exp_pos _).le
    rw [Real.exp_le_exp] at up lo
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [abs_le]; simp only [hAEqAdd]; constructor <;> nlinarith
  obtain ⟨cenImpl, hdisj⟩ := mIdentity_55
  obtain ⟨idx, hidx⟩ : ∃ idx : ℂ → ℕ, ∀ m : ℕ, ∀ z ∈ ball (cenImpl m) ((m : ℝ) + 1), idx z = m := by
    classical
    refine ⟨fun z => if hz : ∃ m : ℕ, z ∈ ball (cenImpl m) ((m : ℝ) + 1) then hz.choose else 0, ?_⟩
    intro m z hz
    have hex : ∃ m : ℕ, z ∈ ball (cenImpl m) ((m : ℝ) + 1) := ⟨m, hz⟩
    simp only [hex, dite_true]
    exact hdisj _ _ _ hex.choose_spec hz
  set Ω : Set ℂ := ⋃ m : ℕ, ball (cenImpl m) ((m : ℝ) + 1) with spaceBall
  have mvPowerSeriesPderiv : IsOpen Ω := isOpen_iUnion fun _ => isOpen_ball
  have hBallEqBy_8 : ∀ m : ℕ, ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1), z + cenImpl m ∈ ball (cenImpl m) ((m : ℝ) + 1) := by
    intro m z hz
    rw [mem_ball, dist_eq_norm, add_sub_cancel_right]; rwa [mem_ball_zero_iff] at hz
  have hshift : ∀ m : ℕ, ∀ z ∈ ball (cenImpl m) ((m : ℝ) + 1), z - cenImpl m ∈ ball (0 : ℂ) ((m : ℝ) + 1) := by
    intro m z hz
    rw [mem_ball_zero_iff, ← dist_eq_norm]; exact hz
  set H : ℕ → ℂ → Space N := fun k z => G (idx z) k (z - cenImpl (idx z)) with hPInProof_3
  have hHeq : ∀ m k, ∀ z ∈ ball (cenImpl m) ((m : ℝ) + 1), H k z = G m k (z - cenImpl m) := by
    intro m k z hz; simp only [hPInProof_3, hidx m z hz]
  have hBallGt_2 : ∀ y ∈ Ω, ∃ m : ℕ, ∃ s > 0, ∃ r < (m : ℝ) + 1, ball y s ⊆ ball (cenImpl m) ((m : ℝ) + 1) ∧
      ∀ z ∈ ball y s, ‖z - cenImpl m‖ ≤ r := by
    intro y hy
    obtain ⟨m, hm⟩ := mem_iUnion.1 hy
    have hd := mem_ball.1 hm
    refine ⟨m, ((m : ℝ) + 1 - dist y (cenImpl m)) / 2, by linarith, dist y (cenImpl m) + ((m : ℝ) + 1 - dist y (cenImpl m)) / 2,
      by linarith, ball_subset_ball' (by linarith), fun z hz => ?_⟩
    rw [← dist_eq_norm]
    linarith [dist_triangle z y (cenImpl m), mem_ball.1 hz]
  have differentiableOnBall_4 : ∀ m k : ℕ, m < k → DifferentiableOn ℂ (H k) (ball (cenImpl m) ((m : ℝ) + 1)) := by
    intro m k hmkImpl
    refine DifferentiableOn.congr ?_ (fun z hz => hHeq m k z hz)
    exact (differentiableAtInProof_33 m k hmkImpl).comp (differentiableOn_id.sub_const _) (fun z hz => hshift m z hz)
  obtain ⟨SubalgebraMatrixCondition_2, σ1, hσ1, hBall_21, logDiscr_22⟩ := MeasurableSpaceTopologicalSpace.strictMonoGtAtTop_4 hH mvPowerSeriesPderiv H (by
    intro y hy
    obtain ⟨m, s, hs, r, hr, hsub, -⟩ := hBallGt_2 y hy
    refine ⟨s, hs, Real.sqrt N, ?_⟩
    filter_upwards [eventually_gt_atTop m] with k hk
    refine ⟨(differentiableOnBall_4 m k hk).mono hsub, fun z hz => ?_⟩
    rw [hHeq m k z (hsub hz)]
    exact normLeSqrt_2 (coneInProof_47 m k hk _ (hshift m z (hsub hz))).2)
  set Ψ : ℕ → ℂ → ℂ := fun k z => ψ (idx z) (σ1 k) (z - cenImpl (idx z)) with idxCen
  have hBallEqCen : ∀ m k, ∀ z ∈ ball (cenImpl m) ((m : ℝ) + 1), Ψ k z = ψ m (σ1 k) (z - cenImpl m) := by
    intro m k z hz; simp only [idxCen, hidx m z hz]
  obtain ⟨hBall_19, σ2, hσ2, hBall_23, hBall_20⟩ := MeasurableSpaceTopologicalSpace.strictMonoGtAtTop_3 hH mvPowerSeriesPderiv Ψ (by
    intro y hy
    obtain ⟨m, s, hs, r, hr, hsub, hnorm⟩ := hBallGt_2 y hy
    have hR : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hrR : 0 < (m : ℝ) + 1 - r := by linarith
    refine ⟨s, hs, 2 * A m * ((m : ℝ) + 1) / ((m : ℝ) + 1 - r) + A m * (2 * ((m : ℝ) + 1)) / ((m : ℝ) + 1 - r),
      ?_⟩
    filter_upwards [(hσ1.tendsto_atTop).eventually (eventually_gt_atTop (m + 1))] with k hk
    have hdm : DifferentiableOn ℂ (ψ m (σ1 k)) (ball 0 ((m : ℝ) + 1)) := differentiableOnInProof_13 m (σ1 k) hk
    refine ⟨DifferentiableOn.congr (hdm.comp (differentiableOn_id.sub_const _)
      (fun z hz => hshift m z (hsub hz))) (fun z hz => hBallEqCen m k z (hsub hz)), fun z hz => ?_⟩
    rw [hBallEqCen m k z (hsub hz)]
    set w := z - cenImpl m
    have hw : w ∈ ball (0 : ℂ) ((m : ℝ) + 1) := hshift m z (hsub hz)
    have hwr : ‖w‖ ≤ r := hnorm z hz
    have hmaps : MapsTo (ψ m (σ1 k)) (ball 0 ((m : ℝ) + 1)) {z | z.re ≤ A m} :=
      fun x hx => (abs_le.1 (hByIdentity_529 m (σ1 k) hk x hx)).2
    have hBC := Complex.borelCaratheodory (hToRealEqENNReal m) hdm hmaps hR hw
    have h00Impl : ‖ψ m (σ1 k) 0‖ ≤ A m := by
      have himImpl : (ψ m (σ1 k) 0).im = 0 := by
        simp only [hDerivativeEqPow, Complex.sub_im, listHeightLog (m + 1) (σ1 k) hk, listHeightLog m (σ1 k) (by omega), sub_zero]
      rw [← Complex.re_add_im (ψ m (σ1 k) 0), himImpl]
      simpa using hByIdentity_529 m (σ1 k) hk 0 (mem_ball_self hR)
    have hw0 : 0 ≤ ‖w‖ := norm_nonneg _
    have isCoprimeAlgebraMap_2 := hToRealEqENNReal m
    calc ‖ψ m (σ1 k) w‖ ≤ 2 * A m * ‖w‖ / ((m : ℝ) + 1 - ‖w‖) + ‖ψ m (σ1 k) 0‖ * ((m : ℝ) + 1 + ‖w‖) /
          ((m : ℝ) + 1 - ‖w‖) := hBC
      _ ≤ _ := by gcongr <;> linarith)
  set σ : ℕ → ℕ := fun k => σ1 (σ2 k) with hRoots_5
  have hσ : StrictMono σ := hσ1.comp hσ2
  have hTendstoLocallyUniformlyOnIdentity : TendstoLocallyUniformlyOn (fun k => H (σ k)) SubalgebraMatrixCondition_2 atTop Ω := fun u hu x hx => by
    obtain ⟨t, ht, logHeightLeFinrank⟩ := logDiscr_22 u hu x hx
    exact ⟨t, ht, hσ2.tendsto_atTop.eventually logHeightLeFinrank⟩
  set L : ℕ → ℂ → Space N := fun m z => SubalgebraMatrixCondition_2 (z + cenImpl m) with hLdef
  set Φ : ℕ → ℂ → ℂ := fun m z => hBall_19 (z + cenImpl m) with depInProof_147
  have hBallMembership_14 : ∀ m : ℕ, ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1),
      Tendsto (fun k => G m (σ k) z) atTop (𝓝 (L m z)) := by
    intro m z hz
    have := hTendstoLocallyUniformlyOnIdentity.tendsto_at (mem_iUnion.2 ⟨m, hBallEqBy_8 m z hz⟩)
    refine this.congr fun k => ?_
    rw [hHeq m _ _ (hBallEqBy_8 m z hz), add_sub_cancel_right]
  have hBallMembership_15 : ∀ m : ℕ, ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1),
      Tendsto (fun k => ψ m (σ k) z) atTop (𝓝 (Φ m z)) := by
    intro m z hz
    have := hBall_20.tendsto_at (mem_iUnion.2 ⟨m, hBallEqBy_8 m z hz⟩)
    refine this.congr fun k => ?_
    rw [hBallEqCen m _ _ (hBallEqBy_8 m z hz), add_sub_cancel_right]
  have hDifferentiableOnStrictBound : ∀ m : ℕ, DifferentiableOn ℂ (L m) (ball 0 ((m : ℝ) + 1)) := fun m =>
    hBall_21.comp (differentiableOn_id.add_const _) (fun z hz => mem_iUnion.2 ⟨m, hBallEqBy_8 m z hz⟩)
  have hNatDegreeLeG : ∀ m : ℕ, DifferentiableOn ℂ (Φ m) (ball 0 ((m : ℝ) + 1)) := fun m =>
    hBall_23.comp (differentiableOn_id.add_const _) (fun z hz => mem_iUnion.2 ⟨m, hBallEqBy_8 m z hz⟩)
  have hIndexNeSubgroup : ∀ m : ℕ, ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1), L m z ≠ 0 := by
    intro m z hz h0
    have hlim := (continuousDetIdentity.tendsto _).comp (hBallMembership_14 m z hz)
    have hgeImpl : Real.exp (-(16 + 1) * ((m : ℝ) + 1) ^ 2) ≤ detIdentity (L m z) :=
      ge_of_tendsto hlim ((hσ.tendsto_atTop.eventually (eventually_gt_atTop m)).mono
        fun k hk => (coneInProof_47 m (σ k) hk z hz).1)
    rw [h0, detIdentityEqZero_2] at hgeImpl
    exact absurd hgeImpl (not_le.2 (Real.exp_pos _))
  have hBallMembership : ∀ m : ℕ, ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1), L m z ∈ S := by
    intro m z hz
    have hmem : L m z ∈ insert 0 S := hSc.mem_of_tendsto (hBallMembership_14 m z hz)
      ((hσ.tendsto_atTop.eventually (eventually_gt_atTop m)).mono
        fun k hk => Set.mem_insert_of_mem _ (hBallMembership_3 m (σ k) hk z hz))
    exact (Set.mem_insert_iff.1 hmem).resolve_left (hIndexNeSubgroup m z hz)
  have hrel : ∀ m : ℕ, ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1), L (m + 1) z = exp (Φ m z) • L m z := by
    intro m z hz
    have hz' : z ∈ ball (0 : ℂ) (((m + 1 : ℕ) : ℝ) + 1) := ball_subset_ball (by push_cast; linarith) hz
    refine tendsto_nhds_unique (hBallMembership_14 (m + 1) z hz') ?_
    simp only [hAddEqExp_3]
    exact ((Complex.continuous_exp.tendsto _).comp (hBallMembership_15 m z hz)).smul (hBallMembership_14 m z hz)
  obtain ⟨f, hfd, hfSImpl, c, a, hc, rEqZero, hfd0⟩ :=
    TendstoUniformlyOnCauchyPowerTheory.spaceNeDeriv (fun y hy c hc => hToSubringIdentity y hy c hc) L Φ hDifferentiableOnStrictBound hBallMembership hNatDegreeLeG hrel
  have hMemBallSelfIdentity_2 : (0 : ℂ) ∈ ball (0 : ℂ) (((0 : ℕ) : ℝ) + 1) := mem_ball_self (by norm_num)
  have hAddNonnegIdentity_2 := hIndexNeSubgroup 0 0 hMemBallSelfIdentity_2
  have hDerivIdentity_9 : measurableEqCons (L 0 0) (deriv (L 0) 0) = 1 := by
    have hU : ball (cenImpl 0) (((0 : ℕ) : ℝ) + 1) ⊆ Ω := subset_iUnion (fun m : ℕ => ball (cenImpl m) ((m : ℝ) + 1)) 0
    have hderiv := ((hTendstoLocallyUniformlyOnIdentity.mono hU).deriv ((hσ.tendsto_atTop.eventually (eventually_gt_atTop 0)).mono
      fun k hk => differentiableOnBall_4 0 (σ k) hk) isOpen_ball).tendsto_at (hBallEqBy_8 0 0 hMemBallSelfIdentity_2)
    have algebraMapInProof_150 : deriv (L 0) 0 = deriv SubalgebraMatrixCondition_2 (0 + cenImpl 0) := by
      simp only [hLdef]; exact deriv_comp_add_const _ _ _
    rw [algebraMapInProof_150]
    refine tendsto_nhds_unique (tendstoGtSpanUniv hAddNonnegIdentity_2 (hBallMembership_14 0 0 hMemBallSelfIdentity_2) hderiv) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hσ.tendsto_atTop.eventually (eventually_gt_atTop 0)] with k hk
    have logHeightLeFinrank : H (σ k) =ᶠ[𝓝 (0 + cenImpl 0)] fun z => G 0 (σ k) (z - cenImpl 0) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (hBallEqBy_8 0 0 hMemBallSelfIdentity_2)) fun z hz => hHeq 0 _ z hz
    simp only [Function.comp_apply]
    rw [logHeightLeFinrank.deriv_eq, deriv_comp_sub_const, zero_add, sub_self]
    have hDifferentiableAtIdentity_21 : DifferentiableAt ℂ (h 0 (σ k)) 0 :=
      (hNatDegreeEqPolynomial 0 (σ k) hk).differentiableAt (isOpen_ball.mem_nhds hMemBallSelfIdentity_2)
    have hDifferentiableAtIdentity_13 : DifferentiableAt ℂ (g (σ k)) 0 :=
      (hgd (σ k)).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (by positivity)))
    have hD : HasDerivAt (fun z => exp (h 0 (σ k) z) • g (σ k) z) _ 0 :=
      hDifferentiableAtIdentity_21.hasDerivAt.cexp.smul hDifferentiableAtIdentity_13.hasDerivAt
    simp only [hGdef]
    rw [hD.deriv, addIdentity_284 hG (fun h0 => hS0 (h0 ▸ hgSImpl (σ k) 0 (mem_ball_self (by positivity))))
      _ (Complex.exp_ne_zero _), hg0]
  have hBall_15 : f 0 ≠ 0 := fun h0 => hS0 (h0 ▸ hfSImpl 0)
  have hparImpl : ∀ i j, deriv f 0 i * f 0 j = deriv f 0 j * f 0 i := by
    intro i j
    have hD := (hfd 0).hasDerivAt
    have hi := (hasDerivAt_pi.1 hD i).mul_const (f 0 j)
    have hj := (hasDerivAt_pi.1 hD j).mul_const (f 0 i)
    have heq : (fun z => f z i * f 0 j) = fun z => f z j * f 0 i := funext fun z => hNo f hfd hfSImpl z 0 i j
    rw [heq] at hi
    exact hi.unique hj
  have hzeroImpl := valueEqZero_1489 hG hBall_15 hparImpl
  rw [rEqZero, hfd0, addIdentity_284 hG hAddNonnegIdentity_2 _ hc, hDerivIdentity_9] at hzeroImpl
  exact one_ne_zero hzeroImpl

end Arithmetic.Hyperbolic
