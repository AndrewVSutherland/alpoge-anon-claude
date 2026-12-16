import P.MilnorWoodMethod.TowerVolumeBounds.OrderOneCentersIsolated
import P.MilnorWoodMethod.TowerVolumeBounds.HcontHdiff
import P.MilnorWoodMethod.TowerVolumeBounds.DimBound
import P.MilnorWoodMethod.TowerVolumeBounds.NormLeExp

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.Core
open Hyperbolic (Space detIdentity)

variable {X : Type} [TopologicalSpace X]

private def logDetIdentity_4 {N r : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X N) (ξ : Fin r → Space N) (e : Fin r → X → ℂ) (x : X) : ℝ :=
  ∑ j, (Real.log (detIdentity (U.p x - ξ j) + ‖1 - e j x‖ ^ 2) - Real.log (1 + detIdentity (U.p x) + ‖1 - e j x‖ ^ 2))

private lemma detIdentityNonneg {N : ℕ} (v : Space N) : 0 ≤ detIdentity v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma detIdentityBound {N : ℕ} (v ξ : Space N) : detIdentity (v - ξ) ≤ 2 * detIdentity v + 2 * detIdentity ξ := by
  unfold detIdentity
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have h1 := norm_sub_le (v k) (ξ k)
  have h2 := norm_nonneg (v k - ξ k)
  simp only [Pi.sub_apply]
  have h3 : ‖v k - ξ k‖ ^ 2 ≤ (‖v k‖ + ‖ξ k‖) ^ 2 := pow_le_pow_left₀ h2 h1 2
  nlinarith [sq_nonneg (‖v k‖ - ‖ξ k‖)]

private lemma matrixIdentityNonneg {N : ℕ} (v ξ : Space N) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (detIdentity (v - ξ) + t) / (1 + detIdentity v + t) := by
  have := detIdentityNonneg (v - ξ); have := detIdentityNonneg v
  positivity

private lemma detIdentityBound_24 {N : ℕ} (v ξ : Space N) {t : ℝ} (ht : 0 ≤ t) :
    (detIdentity (v - ξ) + t) / (1 + detIdentity v + t) ≤ detIdentity (v - ξ) + t := by
  have := detIdentityNonneg (v - ξ); have := detIdentityNonneg v
  exact div_le_self (by positivity) (by linarith)

private lemma logHeightBound_3 {N : ℕ} (v ξ : Space N) {t : ℝ} (ht : 0 ≤ t) :
    (detIdentity (v - ξ) + t) / (1 + detIdentity v + t) ≤ 2 + 2 * detIdentity ξ := by
  have h0 := detIdentityNonneg v; have h1 := detIdentityNonneg ξ; have h2 := detIdentityBound v ξ
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg h1 h0, mul_nonneg h1 ht]

omit [TopologicalSpace X] in
private lemma expEqDetIdentity_3 {N r : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X N) (ξ : Fin r → Space N) (e : Fin r → X → ℂ)
    (μ : ℕ) {w : X} (hpos : ∀ j, 0 < detIdentity (U.p w - ξ j) + ‖1 - e j w‖ ^ 2) :
    Real.exp (μ * logDetIdentity_4 U ξ e w) =
      ∏ j, ((detIdentity (U.p w - ξ j) + ‖1 - e j w‖ ^ 2) / (1 + detIdentity (U.p w) + ‖1 - e j w‖ ^ 2)) ^ μ := by
  unfold logDetIdentity_4
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  have ha := hpos j
  have hb : 0 < 1 + detIdentity (U.p w) + ‖1 - e j w‖ ^ 2 := by have := detIdentityNonneg (U.p w); positivity
  rw [← Real.log_div ha.ne' hb.ne', Real.exp_nat_mul, Real.exp_log (div_pos ha hb)]

private lemma isIntegralDistinct_3 (hl : ModelCondition) (hc : GeneratorsCondition) {N : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X N} (hU : U.MvPolynomialEvalCondition) {x₀ : X}
    (hx : x₀ ∈ U.Ω) : ∃ e : X → ℂ, U.MvPolynomialEvalCondition_3 e ∧ e x₀ = 1 ∧ ∀ x ∈ U.detLogIff (U.p x₀), x ≠ x₀ → e x = 0 := by
  obtain ⟨c, hc'⟩ := hc.separation N X U hU
  obtain ⟨f, hf, hf1, rEqZero⟩ := hc' x₀ hx
  obtain ⟨-, -, -, -, -, -, hα, -, -⟩ := hl.detIdentityZeroLeOne N X U hU
  have primeFactorsInProof_6 : U.ContinuousOnClosedBallCondition ((c : ℝ) • U.α) := Submodule.smul_mem _ _ (Submodule.subset_span hα)
  obtain ⟨-, -, hmodImpl, -⟩ := (hl.sliceInProof N X U hU).2 _ primeFactorsInProof_6
  exact ⟨f, hmodImpl f (Or.inr hf), hf1, rEqZero⟩

private lemma subGt_44 (hl : ModelCondition) {N : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X N} (hU : U.MvPolynomialEvalCondition) {f : X → ℂ}
    (hf : U.MvPolynomialEvalCondition_3 f) : U.MvPolynomialEvalCondition_3 fun x => 1 - f x := by
  obtain ⟨aevalEqEvalEval, hring, -⟩ := hl.detIdentityZeroLeOne N X U hU
  have h := (hring _ _ (aevalEqEvalEval (MvPolynomial.C 1)) ((hring _ _ (aevalEqEvalEval (MvPolynomial.C (-1))) hf).2)).1
  convert h using 1
  funext x
  simp; ring

private lemma subGt_48 (hl : ModelCondition) {N : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X N} (hU : U.MvPolynomialEvalCondition) (k : Fin N) (c : ℂ) :
    U.MvPolynomialEvalCondition_3 fun x => U.p x k - c := by
  obtain ⟨aevalEqEvalEval, -⟩ := hl.detIdentityZeroLeOne N X U hU
  convert aevalEqEvalEval (MvPolynomial.X k - MvPolynomial.C c) using 1
  funext x; simp

private lemma mvPolynomialGt_42 (hl : ModelCondition) {N : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X N} (hU : U.MvPolynomialEvalCondition) :
    U.MvPolynomialEvalCondition_3 fun _ => (1 : ℂ) := by
  obtain ⟨aevalEqEvalEval, -⟩ := hl.detIdentityZeroLeOne N X U hU
  simpa using aevalEqEvalEval (MvPolynomial.C 1)

omit [TopologicalSpace X] in
private lemma detIdentityIdentity_18 {N : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X N) (ξ : Space N) (e : X → ℂ) (x : X) :
    sNeMass (Fin.cons (fun x => 1 - e x) (fun k x => U.p x k - ξ k) : Fin (N + 1) → X → ℂ) x =
      detIdentity (U.p x - ξ) + ‖1 - e x‖ ^ 2 := by
  unfold sNeMass detIdentity
  rw [Fin.sum_univ_succ]
  simp [add_comm]

omit [TopologicalSpace X] in
private lemma detIdentityIdentity_17 {N : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X N) (e : X → ℂ) (x : X) :
    sNeMass (Fin.cons (fun _ => 1) (Fin.cons (fun x => 1 - e x) (fun k x => U.p x k)) : Fin (N + 2) → X → ℂ) x =
      1 + detIdentity (U.p x) + ‖1 - e x‖ ^ 2 := by
  unfold sNeMass detIdentity
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp; ring

private lemma fune (hl : ModelCondition) {N r : ℕ} {U V : SpaceMvPolynomialIsCoveringMapOnData X N} {J : X → ℂ} (hU : U.IsConnectedCondition)
    (hUV : U.CoeffCondition_4 V J) (ξ : Fin r → Space N) (e : Fin r → X → ℂ) (he : ∀ j, U.MvPolynomialEvalCondition_3 (e j))
    (hpos : ∀ j, ∀ x ∈ V.Ω, 0 < detIdentity (U.p x - ξ j) + ‖1 - e j x‖ ^ 2) : V.IsCoveringMapOnCondition (logDetIdentity_4 U ξ e) := by
  have hV : V.MvPolynomialEvalCondition := hUV.1
  have hmodImpl : ∀ f, U.MvPolynomialEvalCondition_3 f → V.MvPolynomialEvalCondition_3 f := hUV.2.2.2.1
  obtain ⟨-, -, -, -, -, h0, -, haddImpl, -⟩ := hl.detIdentityZeroLeOne N X V hV
  have hsum : ∀ B : Fin r → X → ℝ, (∀ j, V.LinearIndependentCondition (B j)) → V.LinearIndependentCondition fun x => ∑ j, B j x := by
    intro B hB
    have : (fun x => ∑ j, B j x) = ∑ j, B j := by funext x; simp [Finset.sum_apply]
    rw [this]
    exact Finset.sum_induction _ V.LinearIndependentCondition (fun a b ha hb => haddImpl a b ha hb) h0 fun j _ => hB j
  refine ⟨fun x => ∑ j, Real.log (detIdentity (U.p x - ξ j) + ‖1 - e j x‖ ^ 2),
    fun x => ∑ j, Real.log (1 + detIdentity (U.p x) + ‖1 - e j x‖ ^ 2), hsum _ fun j => ?_, hsum _ fun j => ?_, ?_⟩
  · refine ⟨N + 1, Fin.cons (fun x => 1 - e j x) (fun k x => U.p x k - ξ j k), fun i => ?_, fun x hx => ?_⟩
    · refine Fin.cases ?_ (fun k => ?_) i
      · simpa using hmodImpl _ (subGt_44 hl hU.1 (he j))
      · simpa using hmodImpl _ (subGt_48 hl hU.1 k (ξ j k))
    · rw [detIdentityIdentity_18]; exact ⟨hpos j x hx, rfl⟩
  · refine ⟨N + 2, Fin.cons (fun _ => 1) (Fin.cons (fun x => 1 - e j x) (fun k x => U.p x k)),
      fun i => ?_, fun x hx => ?_⟩
    · refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun k => ?_) i) i
      · simpa using hmodImpl _ (mvPolynomialGt_42 hl hU.1)
      · simpa using hmodImpl _ (subGt_44 hl hU.1 (he j))
      · simpa using hmodImpl _ (subGt_48 hl hU.1 k 0)
    · rw [detIdentityIdentity_17]; exact ⟨by have := detIdentityNonneg (U.p x); positivity, rfl⟩
  · funext x
    simp [logDetIdentity_4, Finset.sum_sub_distrib]

private lemma mvPolynomialNeZero_13 {n : ℕ} (k : Fin n) (c : ℂ) : (MvPolynomial.X k - MvPolynomial.C c : MvPolynomial (Fin n) ℂ) ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval fun _ => c + 1) h
  simp at this

private lemma pointEqGenus (hl : ModelCondition) {n r : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)} (hU : U.IsConnectedCondition) (x : Fin r → X) :
    ∃ V : SpaceMvPolynomialIsCoveringMapOnData X (n + 1), U.CoeffCondition_4 V 1 ∧ V.p = U.p ∧ ∀ i, x i ∉ V.Ω := by
  set P : MvPolynomial (Fin (n + 1)) ℂ := ∏ i, (MvPolynomial.X 0 - MvPolynomial.C (U.p (x i) 0)) with hP
  obtain ⟨aevalEqEvalEval, -⟩ := hl.detIdentityZeroLeOne (n + 1) X U hU.1
  have hPNeBot : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => mvPolynomialNeZero_13 0 _
  have hMulNeMulNeZero_13 : U.Δ * P ≠ 0 := mul_ne_zero hU.1.1 hPNeBot
  obtain ⟨ξ, hξ⟩ : ∃ ξ, MvPolynomial.eval ξ (U.Δ * P) ≠ 0 := by
    by_contra h
    push Not at h
    exact hMulNeMulNeZero_13 (MvPolynomial.funext fun ξ => by simpa using h ξ)
  rw [MvPolynomial.eval_mul, mul_ne_zero_iff] at hξ
  have hS := hl.fderivIdentity_2 (n + 1) X U hU.1
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  have hdegImpl : 0 < U.asIdealEqP := by
    rw [← hS.2.1 _ (hU.1.2.1 x₀ hx₀)]
    exact Set.ncard_pos (hU.1.2.2.2 _) |>.mpr ⟨x₀, hx₀, rfl⟩
  obtain ⟨w, hw⟩ : (U.detLogIff ξ).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    rw [hS.2.1 ξ hξ.1]; omega
  have hg : U.MvPolynomialEvalCondition_3 fun y => MvPolynomial.eval (U.p y) P := aevalEqEvalEval P
  obtain ⟨⟨V, hUV, hp, hV⟩, -⟩ := hl.sliceInProof_4 (n + 1) X U _ hU hg ⟨w, hw.1, by rw [hw.2]; exact hξ.2⟩
  refine ⟨V, hUV, hp, fun i hi => hV _ hi ?_⟩
  rw [hP, MvPolynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)


private lemma isEvenlyCoveredToIsEvenlyCovered {m : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X m) : U.ChartMvPolynomialChartAtSourceData id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  have h : IsEvenlyCovered (id : X → X) x Unit :=
    ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ,
      ((Homeomorph.Set.univ X).trans (Homeomorph.prodUnique X Unit).symm).trans
        ((Homeomorph.Set.univ X).symm.prodCongr (Homeomorph.refl Unit)), fun y => rfl⟩
  exact h.to_isEvenlyCovered_preimage

theorem spaceInProof_4 : ModelConditionCondition_17 := by
  intro hl hc hT n r X _ U x hU hx hxU
  choose e he using fun i => isIntegralDistinct_3 hl hc hU.1 (hxU i)
  obtain ⟨V, hUV, hp, hxV⟩ := pointEqGenus hl hU x
  set ξ : Fin r → Space (n + 1) := fun i => U.p (x i) with hξ
  have hVU : V.Ω ⊆ U.Ω := by
    obtain ⟨_, _, ⟨h, _, mvPowerSeriesPderiv, _⟩, _⟩ := hUV
    rw [mvPowerSeriesPderiv]; exact fun w hw => hw.1
  have hpos : ∀ j, ∀ w ∈ V.Ω, 0 < detIdentity (U.p w - ξ j) + ‖1 - e j w‖ ^ 2 := by
    intro j w hw
    by_contra hle
    push Not at hle
    have h0 := detIdentityNonneg (U.p w - ξ j)
    have h0Impl := sq_nonneg ‖1 - e j w‖
    have h1 : detIdentity (U.p w - ξ j) = 0 := by linarith
    have h2 : ‖1 - e j w‖ ^ 2 = 0 := by linarith
    have hAevalEqPow : U.p w = ξ j := by
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖(U.p w - ξ j) i‖)).1 h1
      funext i
      have h4 := h3 i (Finset.mem_univ i)
      rwa [sq_eq_zero_iff, norm_eq_zero, Pi.sub_apply, sub_eq_zero] at h4
    have hej : e j w = 1 := by
      rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h2
      exact h2.symm
    by_cases hwx : w = x j
    · exact hxV j (hwx ▸ hw)
    · have h5 := (he j).2.2 w ⟨hVU hw, hAevalEqPow⟩ hwx
      rw [hej] at h5
      exact one_ne_zero h5
  have hML := (hl.detIdentityZeroLeOne _ _ U hU.1).2.2.2.2.2.2.2.2
  have pderivInProof_11 := hl.change _ _ U V 1 hU hUV
  have hint := fune hl hU hUV ξ e (fun j => (he j).1) hpos
  refine ⟨V, logDetIdentity_4 U ξ e, hUV, hp, hint, ?_, ?_⟩
  · intro Λ μ hΛ f hf
    obtain ⟨hfhol, hfz, C, hC⟩ := hf
    have hCardLePow_2 : ContinuousOn Λ U.Ω := (hML Λ hΛ).1
    have hq : ∀ w ∈ V.Ω, ‖f w‖ ^ 2 ≤ max C 0 * (Real.exp (Λ w) * ∏ j, ((detIdentity (U.p w - ξ j) + ‖1 - e j w‖ ^ 2) /
        (1 + detIdentity (U.p w) + ‖1 - e j w‖ ^ 2)) ^ μ) := by
      intro w hw
      have h1 := hC w hw
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.exp_add,
        expEqDetIdentity_3 U ξ e μ (fun j => hpos j w hw)] at h1
      refine h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)
      exact mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun j _ =>
        pow_nonneg (matrixIdentityNonneg _ _ (sq_nonneg _)) _)
    have hK : ∀ w, ∏ j, ((detIdentity (U.p w - ξ j) + ‖1 - e j w‖ ^ 2) / (1 + detIdentity (U.p w) + ‖1 - e j w‖ ^ 2)) ^ μ ≤
        ∏ j, (2 + 2 * detIdentity (ξ j)) ^ μ := fun w =>
      Finset.prod_le_prod₀ (fun j _ => pow_nonneg (matrixIdentityNonneg _ _ (sq_nonneg _)) _)
        (fun j _ => pow_le_pow_left₀ (matrixIdentityNonneg _ _ (sq_nonneg _)) (logHeightBound_3 _ _ (sq_nonneg _)) _)
    have hfVImpl : f ∈ (V.pull id).isBoundedAtImInftyGtModularForm (Λ ∘ id) := by
      refine ⟨hfhol, hfz, max C 0 * ∏ j, (2 + 2 * detIdentity (ξ j)) ^ μ, fun w hw => (hq w hw).trans ?_⟩
      rw [mul_comm (Real.exp _), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hK w) (le_max_right _ _)) (Real.exp_pos _).le
    obtain ⟨-, -, -, -, hcont⟩ := pderivInProof_11.2.2.2 X id 1 (isEvenlyCoveredToIsEvenlyCovered U)
    obtain ⟨-, fIdentity, -, -⟩ := hcont (Λ ∘ id) hCardLePow_2
    obtain ⟨g, hg, hgf⟩ := fIdentity f hfVImpl
    refine ⟨g, hg, hgf, fun i => ?_⟩
    obtain ⟨-, hVneImpl, ⟨h, hh, mvPowerSeriesPderiv, -⟩, -⟩ := hUV
    have hD : U.Ω ⊆ closure V.Ω := by
      have hS := hl.fderivIdentity_2 _ _ U hU.1
      obtain ⟨w, hw⟩ := hVneImpl
      have hw' := hw
      rw [mvPowerSeriesPderiv] at hw'
      rw [mvPowerSeriesPderiv]
      exact (hS.2.2.2.2.2.2.1 hU.2.isPreconnected h hh.1 ⟨w, hw'.1, hw'.2⟩).1
    set K : ℝ := ∏ j ∈ Finset.univ.erase i, (2 + 2 * detIdentity (ξ j)) ^ μ
    refine MemNhdsWithinContinuousWithinAtTheory.hcontHdiff hl.fderivIdentity_2 hU.1 hD hVU (hxU i) hg.1 (he i).1.1 (he i).2.1 hCardLePow_2
      (C := max C 0 * K) μ fun w hw => ?_
    rw [hgf hw]
    refine (hq w hw).trans ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hnn : ∀ j, 0 ≤ ((detIdentity (U.p w - ξ j) + ‖1 - e j w‖ ^ 2) / (1 + detIdentity (U.p w) + ‖1 - e j w‖ ^ 2)) ^ μ :=
      fun j => pow_nonneg (matrixIdentityNonneg _ _ (sq_nonneg _)) _
    have h1 : ((detIdentity (U.p w - ξ i) + ‖1 - e i w‖ ^ 2) / (1 + detIdentity (U.p w) + ‖1 - e i w‖ ^ 2)) ^ μ ≤
        (detIdentity (U.p w - U.p (x i)) + ‖1 - e i w‖ ^ 2) ^ μ :=
      pow_le_pow_left₀ (matrixIdentityNonneg _ _ (sq_nonneg _)) (detIdentityBound_24 _ _ (sq_nonneg _)) _
    have h2 : ∏ j ∈ Finset.univ.erase i, ((detIdentity (U.p w - ξ j) + ‖1 - e j w‖ ^ 2) /
        (1 + detIdentity (U.p w) + ‖1 - e j w‖ ^ 2)) ^ μ ≤ K :=
      Finset.prod_le_prod₀ (fun j _ => hnn j)
        (fun j _ => pow_le_pow_left₀ (matrixIdentityNonneg _ _ (sq_nonneg _)) (logHeightBound_3 _ _ (sq_nonneg _)) _)
    have hK0 : 0 ≤ K := Finset.prod_nonneg fun j _ => pow_nonneg (by linarith [detIdentityNonneg (ξ j)]) _
    calc max C 0 * (Real.exp (Λ w) * (((detIdentity (U.p w - ξ i) + ‖1 - e i w‖ ^ 2) /
          (1 + detIdentity (U.p w) + ‖1 - e i w‖ ^ 2)) ^ μ * ∏ j ∈ Finset.univ.erase i,
          ((detIdentity (U.p w - ξ j) + ‖1 - e j w‖ ^ 2) / (1 + detIdentity (U.p w) + ‖1 - e j w‖ ^ 2)) ^ μ))
        ≤ max C 0 * (Real.exp (Λ w) * ((detIdentity (U.p w - U.p (x i)) + ‖1 - e i w‖ ^ 2) ^ μ * K)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul h1 h2
            (Finset.prod_nonneg fun j _ => hnn j) (pow_nonneg ?_ _)) (Real.exp_pos _).le) (le_max_right _ _)
          exact add_nonneg (detIdentityNonneg _) (sq_nonneg _)
      _ = max C 0 * K * Real.exp (Λ w) * (detIdentity (U.p w - U.p (x i)) + ‖1 - e i w‖ ^ 2) ^ μ := by ring
  · intro X' _ π d μ L hπ hL
    have hCoverIdentity : V.MvPolynomialEvalCondition := hUV.1
    have hLinearMapEqBy : V.ChartMvPolynomialChartAtSourceData π d := (pderivInProof_11.2.2.2 X' π d hπ).1
    have hVC := hl.cover _ _ _ V π d hCoverIdentity hLinearMapEqBy
    have boundInProof_9 := hl.cover _ _ _ U π d hU.1 hπ
    have primeFactorsInProof_6 : V.ContinuousOnClosedBallCondition (L + (μ : ℝ) • logDetIdentity_4 U ξ e) := by
      refine Submodule.add_mem _ (pderivInProof_11.2.2.1 L hL) (Submodule.smul_mem _ _ ?_)
      obtain ⟨B, B', hB, hB', htargetInProof⟩ := hint
      rw [htargetInProof]
      exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')
    refine NcardDefFiniteOfEncardEqCoeTheory.dimBound_18 hl hT hU hUV x hxU π d μ hπ hL (hVC.2.2.2.2.2.1 _ primeFactorsInProof_6) ?_
    intro f hf hvan
    obtain ⟨-, -, C₀, hC₀⟩ := hf
    have hPullIdentity_10 := (hl.detIdentityZeroLeOne _ _ (U.pull π) boundInProof_9.1).2.2.2.2.2.2.2.2
    have hsep : ∀ j w, π w ∈ U.detLogIff (ξ j) → e j (π w) = 1 → π w = x j := by
      intro j w hw h1
      by_contra hNeInProof
      rw [(he j).2.2 (π w) hw hNeInProof] at h1
      exact zero_ne_one h1
    obtain ⟨C, sizesInProof_6⟩ := KmaxNormLeNormSubAddTheory.normLeExp_26 hl.fderivIdentity_2 boundInProof_9.1 ξ (fun j => e j ∘ π)
      (fun j => hU.1.2.1 _ (hxU j)) (fun j => boundInProof_9.2.2.1 _ (he j).1.1)
      (fun j w hw => by
        by_cases h : π w = x j
        · right; simp only [Function.comp_apply, h]; exact (he j).2.1
        · left; exact (he j).2.2 (π w) ⟨hw.1, hw.2⟩ h)
      (fun j k w hwjImpl hj hwk hk => hx ((hsep j w ⟨hwjImpl.1, hwjImpl.2⟩ hj).symm.trans (hsep k w ⟨hwk.1, hwk.2⟩ hk)))
      (hPullIdentity_10 _ (boundInProof_9.2.2.2.2.2.1 L hL)).1 hC₀ μ
      (fun j w hw h1 => hvan j w (hsep j w ⟨hw.1, hw.2⟩ h1))
    refine ⟨C, fun w hw => (sizesInProof_6 w (hVU hw)).trans_eq ?_⟩
    simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.exp_add]
    rw [expEqDetIdentity_3 U ξ e μ (fun j => hpos j (π w) hw)]
    rfl

end Arithmetic.MilnorWood.Core
