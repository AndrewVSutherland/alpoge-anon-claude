import P.MilnorWoodMethod.RotationNumberBounds.LevelBoundValuationIdentityOrderData
import P.MilnorWoodMethod.RotationNumberBounds.BGtFderivIdentity

noncomputable section

open Set Filter Topology

namespace Arithmetic.MilnorWood.CoeffCondition
open Hyperbolic (Space detIdentity)

private def ArithmeticCoeffConditionCondition_5 (h : ℂ → ℝ) : Prop :=
  ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s‖ ^ N * h s ≤ C

private lemma normLeOneInProof_13 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s‖ ≤ 1 := by
  refine nhdsWithin_le_nhds ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) zero_lt_one] with s hs
  simpa using hs

private lemma ArithmeticCoeffConditionCondition_5.mono {h h' : ℂ → ℝ} (hb : ArithmeticCoeffConditionCondition_5 h) (hle : ∀ᶠ s in 𝓝[≠] (0 : ℂ), h' s ≤ h s) :
    ArithmeticCoeffConditionCondition_5 h' := by
  obtain ⟨N, C, hC, hb⟩ := hb
  refine ⟨N, C, hC, ?_⟩
  filter_upwards [hb, hle] with s hs hs'
  exact (mul_le_mul_of_nonneg_left hs' (pow_nonneg (norm_nonneg s) N)).trans hs

private lemma ArithmeticCoeffConditionCondition_5.const {c : ℝ} (hc : 0 ≤ c) : ArithmeticCoeffConditionCondition_5 fun _ => c :=
  ⟨0, c, hc, Eventually.of_forall fun s => by simp⟩

private lemma ArithmeticCoeffConditionCondition_5.powBoundInProof_45 {h : ℂ → ℝ} (hb : ArithmeticCoeffConditionCondition_5 h) :
    ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ M, N ≤ M → ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s‖ ^ M * h s ≤ C := by
  obtain ⟨N, C, hC, hb⟩ := hb
  refine ⟨N, C, hC, fun M hM => ?_⟩
  filter_upwards [hb, normLeOneInProof_13] with s hs h1
  have ht0Impl : 0 ≤ ‖s‖ ^ (M - N) := pow_nonneg (norm_nonneg s) _
  have ht1Impl : ‖s‖ ^ (M - N) ≤ 1 := pow_le_one₀ (norm_nonneg s) h1
  have he : ‖s‖ ^ M * h s = ‖s‖ ^ (M - N) * (‖s‖ ^ N * h s) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hM]
  rw [he]
  nlinarith [mul_nonneg ht0Impl (sub_nonneg.2 hs), mul_nonneg (sub_nonneg.2 ht1Impl) hC]

private lemma ArithmeticCoeffConditionCondition_5.add {h h' : ℂ → ℝ} (hb : ArithmeticCoeffConditionCondition_5 h) (hb' : ArithmeticCoeffConditionCondition_5 h') :
    ArithmeticCoeffConditionCondition_5 (h + h') := by
  obtain ⟨N, C, hC, hN⟩ := hb.powBoundInProof_45
  obtain ⟨N', C', hC', hN'⟩ := hb'.powBoundInProof_45
  refine ⟨N + N', C + C', add_nonneg hC hC', ?_⟩
  filter_upwards [hN _ (Nat.le_add_right N N'), hN' _ (Nat.le_add_left N' N)] with s hs hs'
  simp only [Pi.add_apply, mul_add]
  linarith

private lemma ArithmeticCoeffConditionCondition_5.mprInProof {ι : Type} (t : Finset ι) (h : ι → ℂ → ℝ) (hb : ∀ i ∈ t, ArithmeticCoeffConditionCondition_5 (h i)) :
    ArithmeticCoeffConditionCondition_5 fun s => ∑ i ∈ t, h i s := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ArithmeticCoeffConditionCondition_5.mono (ArithmeticCoeffConditionCondition_5.const le_rfl) (Eventually.of_forall fun s => by simp)
  | insert i t hi ih =>
    refine ArithmeticCoeffConditionCondition_5.mono ((hb i (Finset.mem_insert_self i t)).add
      (ih fun j hj => hb j (Finset.mem_insert_of_mem hj))) (Eventually.of_forall fun s => le_of_eq ?_)
    rw [Finset.sum_insert hi]
    rfl

private lemma ArithmeticCoeffConditionCondition_5.mul {h h' : ℂ → ℝ} (hb : ArithmeticCoeffConditionCondition_5 h) (hb' : ArithmeticCoeffConditionCondition_5 h') (h0 : ∀ s, 0 ≤ h' s) :
    ArithmeticCoeffConditionCondition_5 (h * h') := by
  obtain ⟨N, C, hC, hN⟩ := hb
  obtain ⟨N', C', hC', hN'⟩ := hb'
  refine ⟨N + N', C * C', mul_nonneg hC hC', ?_⟩
  filter_upwards [hN, hN'] with s hs hs'
  have he : ‖s‖ ^ (N + N') * (h * h') s = (‖s‖ ^ N * h s) * (‖s‖ ^ N' * h' s) := by
    simp only [Pi.mul_apply, pow_add]
    ring
  rw [he]
  exact mul_le_mul hs hs' (mul_nonneg (pow_nonneg (norm_nonneg s) _) (h0 s)) hC

private lemma ArithmeticCoeffConditionCondition_5.pow {h : ℂ → ℝ} (hb : ArithmeticCoeffConditionCondition_5 h) (h0 : ∀ s, 0 ≤ h s) (k : ℕ) :
    ArithmeticCoeffConditionCondition_5 fun s => h s ^ k := by
  induction k with
  | zero => exact ArithmeticCoeffConditionCondition_5.mono (ArithmeticCoeffConditionCondition_5.const zero_le_one) (Eventually.of_forall fun s => by simp)
  | succ k ih =>
    exact ArithmeticCoeffConditionCondition_5.mono (ih.mul hb h0) (Eventually.of_forall fun s => le_of_eq (pow_succ _ _))

private lemma ArithmeticCoeffConditionCondition_5.normGt_11 {g : ℂ → ℂ} (hg : MeromorphicAt g 0) : ArithmeticCoeffConditionCondition_5 fun s => ‖g s‖ := by
  obtain ⟨N, hN⟩ := hg
  refine ⟨N, ‖(0 - 0 : ℂ) ^ N • g 0‖ + 1, by positivity, nhdsWithin_le_nhds ?_⟩
  filter_upwards [hN.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))] with s hs
  simpa [norm_smul, norm_pow] using hs.le

private lemma meromorphicAtInProof_4 {h : ℂ → ℂ} (hd : ∀ᶠ s in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ h s)
    (hb : ArithmeticCoeffConditionCondition_5 fun s => ‖h s‖) : MeromorphicAt h 0 := by
  obtain ⟨N, C, hC, hb⟩ := hb
  refine ⟨N + 1, ?_⟩
  set S : Set ℂ := {z | z ∈ ({0}ᶜ : Set ℂ) → DifferentiableAt ℂ h z}
  have hS : S ∈ 𝓝 (0 : ℂ) := eventually_nhdsWithin_iff.1 hd
  have hdiff : DifferentiableOn ℂ (fun z => (z - 0) ^ (N + 1) • h z) (S \ {0}) := fun z hz =>
    (((differentiableAt_id.sub_const 0).pow _).smul (hz.1 hz.2)).differentiableWithinAt
  have hcont : ContinuousAt (fun z : ℂ => (z - 0) ^ (N + 1) • h z) 0 := by
    refine continuousWithinAt_compl_self.1 ?_
    show Tendsto _ _ _
    have h0 : (fun z : ℂ => (z - 0) ^ (N + 1) • h z) 0 = 0 := by simp
    rw [h0]
    refine squeeze_zero_norm' ?_ (?_ : Tendsto (fun z : ℂ => ‖z‖ * C) (𝓝[≠] 0) (𝓝 0))
    · filter_upwards [hb] with z hz
      rw [sub_zero, norm_smul, norm_pow, pow_succ, mul_comm (‖z‖ ^ N) ‖z‖, mul_assoc]
      exact mul_le_mul_of_nonneg_left hz (norm_nonneg z)
    · have : Tendsto (fun z : ℂ => ‖z‖ * C) (𝓝 0) (𝓝 (‖(0 : ℂ)‖ * C)) :=
        (continuous_norm.tendsto 0).mul_const C
      simpa using this.mono_left nhdsWithin_le_nhds
  exact ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff hS).1 ⟨hdiff, hcont⟩).analyticAt hS

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private lemma continuousAtMembership_3 {U : SpaceMvPolynomialIsCoveringMapOnData X n} {σ : ℂ → X} (hσ : U.PowerSeriesCoeffCondition σ) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt σ s ∧ σ s ∈ U.Ω ∧ ∀ᶠ t in 𝓝 s, σ t ∈ U.Ω := by
  have h2 := eventually_eventually_nhdsWithin.2 hσ.1
  filter_upwards [hσ.1, h2, self_mem_nhdsWithin] with s hs hs' hs0
  refine ⟨hs.1, hs.2, ?_⟩
  rw [nhdsWithin_eq_nhds.2 (isOpen_compl_singleton.mem_nhds hs0)] at hs'
  exact hs'.mono fun t ht => ht.2

private lemma meromorphicAtGtMvPolynomial_2 {U : SpaceMvPolynomialIsCoveringMapOnData X n} {σ : ℂ → X} (hσ : U.PowerSeriesCoeffCondition σ) (Q : MvPolynomial (Fin n) ℂ) :
    MeromorphicAt (fun s => MvPolynomial.eval (U.p (σ s)) Q) 0 := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    have e : (fun s => MvPolynomial.eval (U.p (σ s)) (MvPolynomial.C c)) = fun _ => c := by
      funext s
      simp
    rw [e]
    exact MeromorphicAt.const c 0
  | add p q hp hq =>
    have e : (fun s => MvPolynomial.eval (U.p (σ s)) (p + q)) =
        (fun s => MvPolynomial.eval (U.p (σ s)) p) + fun s => MvPolynomial.eval (U.p (σ s)) q := by
      funext s
      simp
    rw [e]
    exact hp.add hq
  | mul_X p i hp =>
    have e : (fun s => MvPolynomial.eval (U.p (σ s)) (p * MvPolynomial.X i)) =
        (fun s => MvPolynomial.eval (U.p (σ s)) p) * fun s => U.p (σ s) i := by
      funext s
      simp
    rw [e]
    exact hp.mul (hσ.2 i)

private lemma differentiableAtInProof_28 {U : SpaceMvPolynomialIsCoveringMapOnData X n} (hS : FderivMvPolynomialCondition) (hU : U.MvPolynomialEvalCondition) {f : X → ℂ}
    (hf : U.OpensDifferentiableAtToMulData f) {σ : ℂ → X} {s : ℂ} (hc : ContinuousAt σ s) (hx : σ s ∈ U.Ω) (logHeightLeFinrank : ∀ᶠ t in 𝓝 s, σ t ∈ U.Ω)
    (hp : DifferentiableAt ℂ (fun t => U.p (σ t)) s) : DifferentiableAt ℂ (f ∘ σ) s := by
  have SL := hS n X U hU
  obtain ⟨O, τ, hτ, valuationInProof_92, hInlEqBy, hd⟩ := (SL.2.2.2.2.1 f).1 hf (σ s) hx
  have hloc := SL.2.2.2.1 O τ hτ (U.p (σ s)) valuationInProof_92
  rw [hInlEqBy] at hloc
  have htend : Tendsto σ (𝓝 s) (𝓝[U.Ω] (σ s)) := tendsto_nhdsWithin_iff.2 ⟨hc, logHeightLeFinrank⟩
  have hcomp : DifferentiableAt ℂ ((f ∘ τ) ∘ fun t => U.p (σ t)) s :=
    (hd.differentiableAt (hτ.1.mem_nhds valuationInProof_92)).comp s hp
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [htend.eventually hloc] with t ht
  simp only [Function.comp_apply, ht]

private lemma meromorphicAtInProof_5 (bGt : ModelCondition) {U : SpaceMvPolynomialIsCoveringMapOnData X n} (hU : U.MvPolynomialEvalCondition) {σ : ℂ → X}
    (hσ : U.PowerSeriesCoeffCondition σ) {f : X → ℂ} (hf : U.MvPolynomialEvalCondition_3 f) : MeromorphicAt (f ∘ σ) 0 := by
  have mvPowerSeriesPderiv := continuousAtMembership_3 hσ
  have han : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ i, AnalyticAt ℂ (fun s => U.p (σ s) i) s :=
    Filter.eventually_all.2 fun i => (hσ.2 i).eventually_analyticAt
  refine meromorphicAtInProof_4 ?_ ?_
  · filter_upwards [mvPowerSeriesPderiv, han] with s hs ha
    exact differentiableAtInProof_28 bGt.fderivIdentity_2 hU hf.1 hs.1 hs.2.1 hs.2.2
      (differentiableAt_pi.2 fun i => (ha i).differentiableAt)
  · obtain ⟨a, C, hC⟩ := hf.2
    set M := a * (U.Δ.totalDegree + 1)
    have hinv : ArithmeticCoeffConditionCondition_5 fun s => ‖(MvPolynomial.eval (U.p (σ s)) U.Δ)⁻¹‖ ^ a :=
      (ArithmeticCoeffConditionCondition_5.normGt_11 (meromorphicAtGtMvPolynomial_2 hσ U.Δ).inv).pow (fun s => norm_nonneg _) a
    have hContDiffEqContDiffId : ArithmeticCoeffConditionCondition_5 fun s => detIdentity (U.p (σ s)) :=
      ArithmeticCoeffConditionCondition_5.mprInProof Finset.univ (fun i s => ‖U.p (σ s) i‖ ^ 2) fun i _ =>
        (ArithmeticCoeffConditionCondition_5.normGt_11 (hσ.2 i)).pow (fun s => norm_nonneg _) 2
    have hValueNonneg_35 : ArithmeticCoeffConditionCondition_5 fun s => max C 0 * (1 + detIdentity (U.p (σ s))) ^ M := by
      refine ArithmeticCoeffConditionCondition_5.mono ((ArithmeticCoeffConditionCondition_5.const (le_max_right C 0)).mul
        (((ArithmeticCoeffConditionCondition_5.const zero_le_one).add hContDiffEqContDiffId).pow (fun s => ?_) M) (fun s => ?_))
        (Eventually.of_forall fun s => le_rfl)
      · exact add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => by positivity)
      · exact pow_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => by positivity)) _
    refine ArithmeticCoeffConditionCondition_5.mono (hinv.mul hValueNonneg_35 fun s => mul_nonneg (le_max_right C 0)
      (pow_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => by positivity)) _)) ?_
    filter_upwards [mvPowerSeriesPderiv] with s hs
    have hx := hs.2.1
    have hΔ : ‖MvPolynomial.eval (U.p (σ s)) U.Δ‖ ≠ 0 := norm_ne_zero_iff.2 (hU.2.1 _ hx)
    have hsq : 0 ≤ 1 + detIdentity (U.p (σ s)) := add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => by positivity)
    have e : ‖(f ∘ σ) s‖ = ‖(MvPolynomial.eval (U.p (σ s)) U.Δ)⁻¹‖ ^ a *
        (‖MvPolynomial.eval (U.p (σ s)) U.Δ‖ ^ a * ‖f (σ s)‖) := by
      rw [norm_inv, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hΔ), one_mul]
      rfl
    rw [e]
    exact mul_le_mul_of_nonneg_left ((hC _ hx).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hsq _))) (by positivity)

private lemma spaceNeZero_2 {r : ℕ} {w : ℂ → Space r}
    (hMeromorphicAtGt : ∀ i, MeromorphicAt (fun s => w s i) 0) (hNeInProof : ∃ᶠ s in 𝓝[≠] (0 : ℂ), w s ≠ 0) :
    ∃ (m : ℤ) (V : ℂ → Space r) (v : Space r), (∀ s ≠ 0, ∀ i, w s i = s ^ m * V s i) ∧
      Tendsto V (𝓝[≠] 0) (𝓝 v) ∧ v ≠ 0 := by
  classical
  set S := Finset.univ.filter fun i => meromorphicOrderAt (fun s => w s i) 0 ≠ ⊤ with hS
  have hSneImpl : S.Nonempty := by
    by_contra hS0
    rw [Finset.not_nonempty_iff_eq_empty] at hS0
    have htop : ∀ i, ∀ᶠ s in 𝓝[≠] (0 : ℂ), w s i = 0 := by
      intro i
      have hi : i ∉ S := by simp [hS0]
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      exact meromorphicOrderAt_eq_top_iff.mp hi
    obtain ⟨s, hs, hs0⟩ := (hNeInProof.and_eventually (Filter.eventually_all.mpr htop)).exists
    exact hs (funext hs0)
  have hex : ∀ i, ∃ k : ℤ, i ∈ S → meromorphicOrderAt (fun s => w s i) 0 = k := by
    intro i
    by_cases hi : i ∈ S
    · have hi' : meromorphicOrderAt (fun s => w s i) 0 ≠ ⊤ := (Finset.mem_filter.mp hi).2
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hi'
      exact ⟨k, fun _ => hk.symm⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose ord hordImpl using hex
  obtain ⟨j₀, hMulLeAdd, hExistsMemEqInfOrd⟩ := Finset.exists_mem_eq_inf' hSneImpl ord
  have hminImpl : ∀ i ∈ S, ord j₀ ≤ ord i := fun i hi => hExistsMemEqInfOrd ▸ Finset.inf'_le _ hi
  have hlim : ∀ i, ∃ idealInProof_6 : ℂ, Tendsto (fun s => s ^ (-ord j₀) * w s i) (𝓝[≠] 0) (𝓝 idealInProof_6) ∧ (i = j₀ → idealInProof_6 ≠ 0) := by
    intro i
    by_cases hi : i ∈ S
    · obtain ⟨g, hg, hg0, hgeqImpl⟩ := (meromorphicOrderAt_eq_int_iff (hMeromorphicAtGt i)).mp (hordImpl i hi)
      have hk : 0 ≤ ord i - ord j₀ := sub_nonneg.mpr (hminImpl i hi)
      refine ⟨(0 : ℂ) ^ (ord i - ord j₀).toNat * g 0, ?_, fun h => ?_⟩
      · have hcont : ContinuousAt (fun s : ℂ => s ^ (ord i - ord j₀).toNat * g s) 0 :=
          (continuousAt_id.pow _).mul hg.continuousAt
        refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [hgeqImpl, self_mem_nhdsWithin] with s hs hs0
        have hs0Impl : s ≠ 0 := by simpa using hs0
        rw [hs, sub_zero, smul_eq_mul, ← mul_assoc, ← zpow_add₀ hs0Impl, ← zpow_natCast,
          Int.toNat_of_nonneg hk, show -ord j₀ + ord i = ord i - ord j₀ by ring]
      · subst h
        simp [hg0]
    · refine ⟨0, ?_, fun h => (hi (h ▸ hMulLeAdd)).elim⟩
      have hi' : meromorphicOrderAt (fun s => w s i) 0 = ⊤ := by
        simpa [hS] using hi
      apply tendsto_const_nhds.congr'
      filter_upwards [meromorphicOrderAt_eq_top_iff.mp hi'] with s hs
      simp [hs]
  choose v hvImpl using hlim
  refine ⟨ord j₀, fun s i => s ^ (-ord j₀) * w s i, v, fun s hs i => ?_,
    tendsto_pi_nhds.mpr fun i => (hvImpl i).1, fun h => (hvImpl j₀).2 rfl (congrFun h j₀)⟩
  show w s i = s ^ ord j₀ * (s ^ (-ord j₀) * w s i)
  rw [← mul_assoc, ← zpow_add₀ hs, add_neg_cancel, zpow_zero, one_mul]

private lemma logGt_23 {r : ℕ} {w V : ℂ → Space r} {v : Space r} {m : ℤ}
    (hwV : ∀ s ≠ 0, ∀ i, w s i = s ^ m * V s i) (hV : Tendsto V (𝓝[≠] 0) (𝓝 v)) (hvImpl : v ≠ 0) :
    LogCondition_2 w (fun y => Real.log (detIdentity y)) m := by
  have hcont : Continuous (fun y : Space r => detIdentity y) := by
    unfold detIdentity
    fun_prop
  have hpos : 0 < detIdentity v := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hvImpl
    have hi' : v i ≠ 0 := hi
    unfold detIdentity
    exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, by positivity⟩
  have hN : Tendsto (fun s => detIdentity (V s)) (𝓝[≠] 0) (𝓝 (detIdentity v)) := (hcont.tendsto v).comp hV
  have differentiableOnEqExp : Tendsto (fun s => Real.log (detIdentity (V s))) (𝓝[≠] 0) (𝓝 (Real.log (detIdentity v))) :=
    (Real.continuousAt_log hpos.ne').tendsto.comp hN
  refine ⟨|Real.log (detIdentity v)| + 1, ?_⟩
  filter_upwards [hN.eventually (lt_mem_nhds hpos), differentiableOnEqExp.eventually (Metric.closedBall_mem_nhds _ one_pos),
    self_mem_nhdsWithin] with s hVs hs hs0
  have hs0Impl : s ≠ 0 := hs0
  have hs' : 0 < ‖s‖ := norm_pos_iff.mpr hs0Impl
  have hContDiffEqContDiffId : detIdentity (w s) = (‖s‖ ^ m) ^ 2 * detIdentity (V s) := by
    unfold detIdentity
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hwV s hs0Impl i, norm_mul, norm_zpow, mul_pow]
  have hidImpl : Real.log (detIdentity (w s)) - (m : ℝ) * Real.log (‖s‖ ^ 2) = Real.log (detIdentity (V s)) := by
    rw [hContDiffEqContDiffId, Real.log_mul (by positivity) hVs.ne']
    simp only [Real.log_pow, Real.log_zpow]
    push_cast
    ring
  rw [hidImpl]
  rw [Real.dist_eq] at hs
  linarith [abs_sub_abs_le_abs_sub (Real.log (detIdentity (V s))) (Real.log (detIdentity v))]

private lemma existsSpaceMeromorphicAt (bGt : ModelCondition) {U : SpaceMvPolynomialIsCoveringMapOnData X n} (hU : U.MvPolynomialEvalCondition) {σ : ℂ → X}
    (hσ : U.PowerSeriesCoeffCondition σ) {B : X → ℝ} (hB : U.LinearIndependentCondition B) : ∃ a : ℤ, LogCondition_2 σ B a := by
  obtain ⟨r, W, hW, supportCoeff_38⟩ := hB
  set w : ℂ → Space r := fun s i => W i (σ s) with hw
  have hMeromorphicAtGt : ∀ i, MeromorphicAt (fun s => w s i) 0 := fun i =>
    meromorphicAtInProof_5 bGt hU hσ (hW i)
  have logHeightLeFinrank : ∀ᶠ s in 𝓝[≠] (0 : ℂ), σ s ∈ U.Ω := hσ.1.mono fun s hs => hs.2
  have hNeInProof : ∃ᶠ s in 𝓝[≠] (0 : ℂ), w s ≠ 0 := by
    refine (logHeightLeFinrank.mono fun s hs => ?_).frequently
    intro h0
    have h1 := (supportCoeff_38 (σ s) hs).1
    have h2 : sNeMass W (σ s) = detIdentity (w s) := rfl
    rw [h2, h0] at h1
    simp [detIdentity] at h1
  obtain ⟨m, V, v, hwV, hV, hvImpl⟩ := spaceNeZero_2 hMeromorphicAtGt hNeInProof
  obtain ⟨c, hc⟩ := logGt_23 hwV hV hvImpl
  refine ⟨m, c, ?_⟩
  filter_upwards [hc, logHeightLeFinrank] with s hs filterUpwardsInProof_9
  rw [(supportCoeff_38 (σ s) filterUpwardsInProof_9).2]
  exact hs

omit [TopologicalSpace X] in
private lemma eventuallyOfForall_4 (σ : ℂ → X) : LogCondition_2 σ 0 0 :=
  ⟨0, Eventually.of_forall fun s => by simp⟩

omit [TopologicalSpace X] in
private lemma hcAnd_3 {σ : ℂ → X} {φ ψ : X → ℝ} {a b : ℝ} (hφ : LogCondition_2 σ φ a) (hψ : LogCondition_2 σ ψ b) :
    LogCondition_2 σ (φ + ψ) (a + b) := by
  obtain ⟨c, hc⟩ := hφ
  obtain ⟨c', hc'⟩ := hψ
  refine ⟨c + c', (hc.and hc').mono fun s hs => ?_⟩
  have h := abs_add_le (φ (σ s) - a * Real.log (‖s‖ ^ 2)) (ψ (σ s) - b * Real.log (‖s‖ ^ 2))
  simp only [Pi.add_apply]
  rw [show φ (σ s) + ψ (σ s) - (a + b) * Real.log (‖s‖ ^ 2) =
    (φ (σ s) - a * Real.log (‖s‖ ^ 2)) + (ψ (σ s) - b * Real.log (‖s‖ ^ 2)) by ring]
  exact h.trans (add_le_add hs.1 hs.2)

omit [TopologicalSpace X] in
private lemma filterUpwardsLog {σ : ℂ → X} {φ : X → ℝ} {a : ℝ} (hφ : LogCondition_2 σ φ a) (t : ℝ) :
    LogCondition_2 σ (t • φ) (t * a) := by
  obtain ⟨c, hc⟩ := hφ
  refine ⟨|t| * c, hc.mono fun s hs => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [show t * φ (σ s) - t * a * Real.log (‖s‖ ^ 2) = t * (φ (σ s) - a * Real.log (‖s‖ ^ 2)) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_left hs (abs_nonneg t)

theorem bGtMeromorphicAt : ModelConditionCondition_47 := by
  intro bGt n X _ U hU
  refine ⟨fun σ hσ => ⟨fun f hf => meromorphicAtInProof_5 bGt hU hσ hf, ?_, ?_⟩,
    fun k Y _ V ι hV hι hmaps hcoord => ⟨?_, fun f hf => HtendInvApplyTheory.bGtFderivIdentity bGt hU hV hι hmaps hcoord hf, ?_, ?_⟩⟩
  · rintro φ ⟨B, B', hB, hB', rfl⟩
    obtain ⟨a, ha⟩ := existsSpaceMeromorphicAt bGt hU hσ hB
    obtain ⟨b, hb⟩ := existsSpaceMeromorphicAt bGt hU hσ hB'
    refine ⟨a - b, ?_⟩
    have h := hcAnd_3 ha (filterUpwardsLog hb (-1))
    rw [neg_one_smul, ← sub_eq_add_neg] at h
    push_cast
    convert h using 1
    ring
  · intro φ hφ
    induction hφ using Submodule.span_induction with
    | mem B hB =>
      obtain ⟨a, ha⟩ := existsSpaceMeromorphicAt bGt hU hσ hB
      exact ⟨a, ha⟩
    | zero => exact ⟨0, eventuallyOfForall_4 σ⟩
    | add φ ψ _ _ hφ hψ =>
      obtain ⟨a, ha⟩ := hφ
      obtain ⟨b, hb⟩ := hψ
      exact ⟨a + b, hcAnd_3 ha hb⟩
    | smul t φ _ hφ =>
      obtain ⟨a, ha⟩ := hφ
      exact ⟨t * a, filterUpwardsLog ha t⟩
  · intro σ hσ
    refine ⟨?_, fun i => meromorphicAtInProof_5 bGt hV hσ (hcoord i)⟩
    filter_upwards [eventually_eventually_nhdsWithin.2 hσ.1, self_mem_nhdsWithin] with s hs hs0
    rw [nhdsWithin_eq_nhds.2 (isOpen_compl_singleton.mem_nhds hs0)] at hs
    obtain ⟨hc, hm⟩ := hs.self_of_nhds
    exact ⟨(hι _ hm).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hc, hs.mono fun t ht => ht.2⟩), hmaps hm⟩
  · rintro B ⟨r, W, hW, supportCoeff_38⟩
    exact ⟨r, fun i => W i ∘ ι, fun i => HtendInvApplyTheory.bGtFderivIdentity bGt hU hV hι hmaps hcoord (hW i),
      fun y hy => supportCoeff_38 (ι y) (hmaps hy)⟩
  · intro φ hφ
    have transcendentalAlgebraMap_9 : ∀ B, U.LinearIndependentCondition B → V.LinearIndependentCondition (B ∘ ι) := fun B ⟨r, W, hW, supportCoeff_38⟩ =>
      ⟨r, fun i => W i ∘ ι, fun i => HtendInvApplyTheory.bGtFderivIdentity bGt hU hV hι hmaps hcoord (hW i),
        fun y hy => supportCoeff_38 (ι y) (hmaps hy)⟩
    induction hφ using Submodule.span_induction with
    | mem B hB => exact Submodule.subset_span (transcendentalAlgebraMap_9 B hB)
    | zero => exact Submodule.zero_mem _
    | add φ ψ _ _ hφ hψ => exact Submodule.add_mem _ hφ hψ
    | smul t φ _ hφ => exact Submodule.smul_mem _ t hφ

end Arithmetic.MilnorWood.CoeffCondition
