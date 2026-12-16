import Mathlib
set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolydiscPointCounting.ZeroPowLeOneDerivAddConstTheory
open Complex Filter Topology Function Metric
open scoped Real

def CardCondition (η : ℝ) : Set ℂ := {z | -η < z.im}
theorem isOpenCardCondition (η : ℝ) : IsOpen (CardCondition η) := isOpen_lt continuous_const continuous_im
def expIdentity_5 (z : ℂ) : ℂ := exp (2 * π * I * z)
theorem expIdentityEqExp (z : ℂ) : ‖expIdentity_5 z‖ = Real.exp (-(2 * π * z.im)) := by simp [expIdentity_5, norm_exp]
theorem expIdentityIdentity_20 (z : ℂ) : expIdentity_5 (z + 1) = expIdentity_5 z := by simp [expIdentity_5, mul_add, exp_add]
theorem expIdentityNeZero_2 (z : ℂ) : expIdentity_5 z ≠ 0 := exp_ne_zero _
@[fun_prop] theorem differentiableExpIdentity : Differentiable ℂ expIdentity_5 := by unfold expIdentity_5; fun_prop

theorem peel {η B : ℝ} {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F (CardCondition η)) (hb : ∀ z ∈ CardCondition η, ‖F z‖ ≤ B ∧ F (z + 1) = F z) :
    ∃ a, ‖a‖ ≤ B ∧ ∀ z ∈ CardCondition η, ‖F z - a‖ ≤ 2 * B / Real.exp (2 * π * η) * ‖expIdentity_5 z‖ := by
  classical
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb ((1 - η : ℝ) * I) (by simp [CardCondition])).1
  set G := (CardCondition η).indicator F with hG
  have hp : Periodic G ((1 : ℝ) : ℂ) := fun z => by
    by_cases h : z ∈ CardCondition η
    · have h' : z + ((1 : ℝ) : ℂ) ∈ CardCondition η := by simpa [CardCondition] using h
      rw [hG, Set.indicator_of_mem h, Set.indicator_of_mem h']; exact (hb z h).2
    · have h' : z + ((1 : ℝ) : ℂ) ∉ CardCondition η := by simpa [CardCondition] using h
      rw [hG, Set.indicator_of_notMem h, Set.indicator_of_notMem h']
  have hDLeCard : ∀ z ∈ CardCondition η, DifferentiableAt ℂ G z := fun z hz =>
    (hd.differentiableAt ((isOpenCardCondition η).mem_nhds hz)).congr_of_eventuallyEq
      (eventually_of_mem ((isOpenCardCondition η).mem_nhds hz) fun w hw => Set.indicator_of_mem hw _)
  have hbG : ∀ z, ‖G z‖ ≤ B := fun z => by
    by_cases h : z ∈ CardCondition η
    · rw [hG, Set.indicator_of_mem h]; exact (hb z h).1
    · rw [hG, Set.indicator_of_notMem h]; simpa using hB
  have h0 := Periodic.differentiableAt_cuspFunction_zero one_pos hp
    ((tendsto_comap.eventually (eventually_gt_atTop (-η))).mono hDLeCard)
    (Asymptotics.IsBigO.of_bound B (Eventually.of_forall fun z => by simpa using hbG z))
  set Φ := Periodic.cuspFunction 1 G with hΦ
  have hn : ∀ q ≠ 0, ‖Φ q‖ ≤ B := fun q hq => by rw [hΦ, Periodic.cuspFunction_eq_of_nonzero _ _ hq]; exact hbG _
  have ha : ‖Φ 0‖ ≤ B := le_of_tendsto (h0.continuousAt.norm.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
    (eventually_of_mem self_mem_nhdsWithin hn)
  have hD : DifferentiableOn ℂ Φ (ball 0 (Real.exp (2 * π * η))) := fun q hq => by
    rcases eq_or_ne q 0 with rfl | h
    · exact h0.differentiableWithinAt
    rw [← Periodic.qParam_right_inv one_ne_zero h]
    refine (Periodic.differentiableAt_cuspFunction one_ne_zero hp (hDLeCard _ ?_)).differentiableWithinAt
    have := (Real.log_lt_iff_lt_exp (norm_pos_iff.2 h)).2 (mem_ball_zero_iff.1 hq)
    change -η < _
    rw [Periodic.im_invQParam, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]; linarith
  refine ⟨Φ 0, ha, fun z hz => ?_⟩
  have e : Φ (expIdentity_5 z) = F z := by
    have := Periodic.eq_cuspFunction one_ne_zero hp z
    rw [hG, Set.indicator_of_mem hz] at this
    simpa [Periodic.qParam, expIdentity_5] using this
  have := dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 2 * B) hD (fun q _ => by
    rcases eq_or_ne q 0 with rfl | h
    · simpa using hB
    · rw [mem_closedBall, dist_eq_norm]; linarith [norm_sub_le (Φ q) (Φ 0), hn q h])
    (z := expIdentity_5 z) (by
      rw [mem_ball_zero_iff, expIdentityEqExp, Real.exp_lt_exp]
      have : -η < z.im := hz
      nlinarith [Real.pi_pos])
  rwa [e, dist_eq_norm, dist_zero_right] at this

theorem tendstoGtExpIdentity : Tendsto (fun n : ℕ => ‖expIdentity_5 (n * I)‖) atTop (𝓝 0) := by
  simp only [expIdentityEqExp]
  refine Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ?_)
  simpa using tendsto_natCast_atTop_atTop.const_mul_atTop Real.two_pi_pos

section
variable {a : ℕ}
def ComapIdentitySubmoduleCondition_2 (η : ℝ) (a : ℕ) : Set (Fin a → ℂ) := {z | ∀ j, -η < (z j).im}
theorem updateMembership_4 {η : ℝ} {z : Fin a → ℂ} (hz : z ∈ ComapIdentitySubmoduleCondition_2 η a) (j : Fin a) {w : ℂ} (hw : w ∈ CardCondition η) : update z j w ∈ ComapIdentitySubmoduleCondition_2 η a := fun l => by
  rcases eq_or_ne l j with rfl | h
  · simpa [CardCondition] using hw
  · simpa [h] using hz l
theorem mvPolynomialGtToNat {γ : ℂ → Fin a → ℂ} {u : ℂ → ℂ} (hγ : Differentiable ℂ γ) (hu : Differentiable ℂ u) (j : Fin a) :
    Differentiable ℂ fun w => update (γ w) j (u w) := differentiable_pi.2 fun l => by
  rcases eq_or_ne l j with rfl | h
  · simpa using hu
  · simpa [h] using differentiable_pi.1 hγ l
structure SubringLamCondition (S : Finset (Fin a)) (B : ℝ) (f : (Fin a → ℂ) → ℂ) : Prop where
  comapIffValuation : ∀ γ : ℂ → Fin a → ℂ, Differentiable ℂ γ → Set.MapsTo γ (CardCondition (3 / 4)) (ComapIdentitySubmoduleCondition_2 (3 / 4) a) →
    DifferentiableOn ℂ (fun w => f (γ w)) (CardCondition (3 / 4))
  valuationLePow : ∀ z ∈ ComapIdentitySubmoduleCondition_2 (3 / 4) a, ‖f z‖ ≤ B ∧ ∀ j ∈ S, f (z + Pi.single j 1) = f z
  dp : ∀ z ∈ ComapIdentitySubmoduleCondition_2 (3 / 4) a, ∀ z' ∈ ComapIdentitySubmoduleCondition_2 (3 / 4) a, (∀ j ∈ S, z j = z' j) → f z = f z'

theorem singleMembership_9 {η : ℝ} {z : Fin a → ℂ} (hz : z ∈ ComapIdentitySubmoduleCondition_2 η a) (j : Fin a) : z + Pi.single j 1 ∈ ComapIdentitySubmoduleCondition_2 η a := fun l => by
  rcases eq_or_ne l j with rfl | h
  · simpa using hz l
  · simpa [h] using hz l

theorem SubringLamCondition.peel {S : Finset (Fin a)} {j : Fin a} (hj : j ∉ S) {B : ℝ} {f : (Fin a → ℂ) → ℂ} (h : SubringLamCondition (insert j S) B f) :
    ∃ c, SubringLamCondition S B c ∧ SubringLamCondition (insert j S) (2 * B / Real.exp (2 * π * (3 / 4))) fun z => (f z - c z) / expIdentity_5 (z j) := by
  have hI : ∀ n : ℕ, (n : ℂ) * I ∈ CardCondition (3 / 4) := fun n => by
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    simp only [CardCondition, Set.mem_ofPred_eq, mul_im, natCast_re, I_im, natCast_im, I_re]; linarith
  have h1 : ∀ z ∈ ComapIdentitySubmoduleCondition_2 (3 / 4) a, ∃ c, ‖c‖ ≤ B ∧ ∀ w ∈ CardCondition (3 / 4), ‖f (update z j w) - c‖ ≤ _ * ‖expIdentity_5 w‖ := fun z hz =>
    ZeroPowLeOneDerivAddConstTheory.peel (h.comapIffValuation _ (mvPolynomialGtToNat (differentiable_const z) differentiable_id j) fun w hw => updateMembership_4 hz j hw) fun w hw =>
      ⟨(h.valuationLePow _ (updateMembership_4 hz j hw)).1, by
        refine Eq.trans (congrArg f (funext fun l => ?_)) ((h.valuationLePow _ (updateMembership_4 hz j hw)).2 j (Finset.mem_insert_self _ _))
        rcases eq_or_ne l j with rfl | h
        · simp
        · simp [h]⟩
  choose! c hc hf using h1
  have hU : TendstoUniformlyOn (fun (n : ℕ) z => f (update z j (n * I))) c atTop (ComapIdentitySubmoduleCondition_2 (3 / 4) a) := by
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    have := tendstoGtExpIdentity.const_mul (2 * B / Real.exp (2 * π * (3 / 4)))
    rw [mul_zero] at this
    filter_upwards [this.eventually (gt_mem_nhds hε)] with n hn z hz
    rw [dist_comm, dist_eq_norm]; exact (hf z hz _ (hI n)).trans_lt hn
  have hq : ∀ z ∈ ComapIdentitySubmoduleCondition_2 (3 / 4) a, ∀ z' ∈ ComapIdentitySubmoduleCondition_2 (3 / 4) a, (∀ w ∈ CardCondition (3 / 4), f (update z j w) = f (update z' j w)) → c z = c z' :=
    fun z hz z' hz' e => tendsto_nhds_unique (hU.tendsto_at hz) ((hU.tendsto_at hz').congr fun n => (e _ (hI n)).symm)
  have hS : SubringLamCondition S B c := by
    refine ⟨fun γ hγ hm => ?_, fun z hz => ⟨hc z hz, fun l hl => hq _ (singleMembership_9 hz l) _ hz fun w hw => ?_⟩,
      fun z hz z' hz' e => hq z hz z' hz' fun w hw => h.dp _ (updateMembership_4 hz j hw) _ (updateMembership_4 hz' j hw) fun l hl => ?_⟩
    · exact ((hU.comp γ).mono hm).tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall fun n =>
        h.comapIffValuation _ (mvPolynomialGtToNat hγ (differentiable_const _) j) fun w hw => updateMembership_4 (hm hw) j (hI n)) (isOpenCardCondition _)
    · refine Eq.trans (congrArg f (funext fun i => ?_)) ((h.valuationLePow _ (updateMembership_4 hz j hw)).2 l (Finset.mem_insert_of_mem hl))
      rcases eq_or_ne i j with rfl | h
      · have : i ≠ l := fun e => hj (e ▸ hl)
        simp [this]
      · simp [h]
    · rcases eq_or_ne l j with rfl | h
      · simp
      · simpa [h] using e l ((Finset.mem_insert.1 hl).resolve_left h)
  refine ⟨c, hS, fun γ hγ hm => ?_, fun z hz => ⟨?_, fun l hl => ?_⟩, fun z hz z' hz' e => ?_⟩
  · exact ((h.comapIffValuation γ hγ hm).sub (hS.comapIffValuation γ hγ hm)).div (differentiableExpIdentity.comp (differentiable_pi.1 hγ j)).differentiableOn fun _ _ => expIdentityNeZero_2 _
  · rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (expIdentityNeZero_2 _))]
    simpa using hf z hz _ (hz j)
  · rw [(h.valuationLePow z hz).2 l hl]
    rcases eq_or_ne l j with rfl | e
    · rw [hS.dp _ (singleMembership_9 hz l) _ hz fun i hi => by have : i ≠ l := fun e => hj (e ▸ hi); simp [this]]
      simp [expIdentityIdentity_20]
    · rw [(hS.valuationLePow z hz).2 l ((Finset.mem_insert.1 hl).resolve_left e)]
      simp [e.symm]
  · rw [h.dp z hz z' hz' e, hS.dp z hz z' hz' fun i hi => e i (Finset.mem_insert_of_mem hi), e j (Finset.mem_insert_self _ _)]

theorem zMembership_37 {z : Fin a → ℂ} (hz : z ∈ ComapIdentitySubmoduleCondition_2 (1 / 2) a) : z ∈ ComapIdentitySubmoduleCondition_2 (3 / 4) a := fun j => by linarith [hz j]

theorem expBound_86 : 4 ≤ Real.exp (π / 2) := by
  have h := Real.add_one_le_exp (π / 2 - 1)
  have : Real.exp (π / 2) = Real.exp 1 * Real.exp (π / 2 - 1) := by rw [← Real.exp_add]; ring_nf
  nlinarith [Real.exp_one_gt_d9, Real.pi_gt_d2]

open MvPolynomial hiding eval in
theorem totalDegreeLeCard_3 (L : ℕ) (S : Finset (Fin a)) : ∀ B f, SubringLamCondition S B f → ∃ P : MvPolynomial (Fin a) ℂ, P.totalDegree ≤ S.card * L ∧
    ∀ z ∈ ComapIdentitySubmoduleCondition_2 (1 / 2) a, ‖f z - MvPolynomial.eval (fun j => expIdentity_5 (z j)) P‖ ≤ 3 ^ S.card * B / 2 ^ L := by
  have h0 : (0 : Fin a → ℂ) ∈ ComapIdentitySubmoduleCondition_2 (3 / 4) a := fun j => by norm_num
  induction S using Finset.induction_on with
  | empty =>
    refine fun B f h => ⟨C (f 0), by simp, fun z hz => ?_⟩
    have := (norm_nonneg _).trans (h.valuationLePow 0 h0).1
    rw [h.dp z (zMembership_37 hz) 0 h0 (by simp), eval_C, sub_self, norm_zero]; positivity
  | insert j S hj ih =>
    have key : ∀ (l : ℕ) B f, SubringLamCondition (insert j S) B f → ∃ P : MvPolynomial (Fin a) ℂ, P.totalDegree ≤ S.card * L + l ∧
        ∀ z ∈ ComapIdentitySubmoduleCondition_2 (1 / 2) a, ‖f z - MvPolynomial.eval (fun j => expIdentity_5 (z j)) P‖ ≤ B * (1 / 2 ^ l + 2 * (3 ^ S.card / 2 ^ L)) := by
      intro l
      induction l with
      | zero =>
        refine fun B f h => ⟨0, by simp, fun z hz => ?_⟩
        have := (norm_nonneg _).trans (h.valuationLePow 0 h0).1
        have h2 : (0 : ℝ) ≤ B * (3 ^ S.card / 2 ^ L) := by positivity
        rw [map_zero, sub_zero]; have := (h.valuationLePow z (zMembership_37 hz)).1
        norm_num; linarith
      | succ l ihl =>
        intro B f h
        have hB := (norm_nonneg _).trans (h.valuationLePow 0 h0).1
        obtain ⟨c, hc, hf⟩ := h.peel hj
        obtain ⟨P, derivationSubmodule, hP⟩ := ih B c hc
        obtain ⟨Q, matrixLog_2, hQ⟩ := ihl _ _ hf
        refine ⟨P + X j * Q, (totalDegree_add _ _).trans (max_le (by omega) ((totalDegree_mul _ _).trans ?_)), fun z hz => ?_⟩
        · rw [totalDegree_X]; omega
        have e : f z - MvPolynomial.eval (fun j => expIdentity_5 (z j)) (P + X j * Q) = c z - MvPolynomial.eval (fun j => expIdentity_5 (z j)) P +
            expIdentity_5 (z j) * ((f z - c z) / expIdentity_5 (z j) - MvPolynomial.eval (fun j => expIdentity_5 (z j)) Q) := by
          have := expIdentityNeZero_2 (z j)
          simp only [map_add, map_mul, eval_X]; field_simp; ring
        have h4 : ‖expIdentity_5 (z j)‖ * (2 * B / Real.exp (2 * π * (3 / 4))) ≤ B / 2 := by
          have h5 : ‖expIdentity_5 (z j)‖ * Real.exp (π / 2) ≤ Real.exp (2 * π * (3 / 4)) := by
            rw [expIdentityEqExp, ← Real.exp_add, Real.exp_le_exp]; nlinarith [hz j, Real.pi_pos]
          rw [← mul_div_assoc, div_le_iff₀ (Real.exp_pos _)]
          nlinarith [mul_le_mul_of_nonneg_left expBound_86 (norm_nonneg (expIdentity_5 (z j)))]
        rw [e]
        refine (norm_add_le _ _).trans ((add_le_add (hP z hz) ((norm_mul _ _).le.trans
          ((mul_le_mul_of_nonneg_left (hQ z hz) (norm_nonneg _)).trans ((mul_assoc _ _ _).ge.trans
            (mul_le_mul_of_nonneg_right h4 (by positivity)))))).trans (le_of_eq ?_))
        ring
    intro B f h
    have hB := (norm_nonneg _).trans (h.valuationLePow 0 h0).1
    obtain ⟨P, derivationSubmodule, hP⟩ := key L B f h
    rw [Finset.card_insert_of_notMem hj]
    refine ⟨P, by rw [add_mul, one_mul]; exact derivationSubmodule, fun z hz => (hP z hz).trans ?_⟩
    have h3 : (1 : ℝ) ≤ 3 ^ S.card := one_le_pow₀ (by norm_num)
    rw [le_div_iff₀ (by positivity), pow_succ]
    field_simp
    nlinarith

theorem totalDegreeLeMvPolynomial_3 (L : ℕ) (f : (Fin a → ℂ) → ℂ) (B : ℝ) (hf : AnalyticOnNhd ℂ f (ComapIdentitySubmoduleCondition_2 (3 / 4) a))
    (hb : ∀ z ∈ ComapIdentitySubmoduleCondition_2 (3 / 4) a, ‖f z‖ ≤ B ∧ ∀ j, f (z + Pi.single j 1) = f z) : ∃ P : MvPolynomial (Fin a) ℂ, P.totalDegree ≤ a * L ∧
    ∀ z ∈ ComapIdentitySubmoduleCondition_2 (1 / 2) a, ‖f z - MvPolynomial.eval (fun j => expIdentity_5 (z j)) P‖ ≤ (9 * (L + 1)) ^ a * B / 2 ^ L := by
  obtain ⟨P, derivationSubmodule, hP⟩ := totalDegreeLeCard_3 L Finset.univ B f ⟨fun γ hγ hm => hf.differentiableOn.comp hγ.differentiableOn hm,
    fun z hz => ⟨(hb z hz).1, fun j _ => (hb z hz).2 j⟩, fun z _ z' _ e => congrArg f (funext fun j => e j (Finset.mem_univ j))⟩
  rw [Finset.card_univ, Fintype.card_fin] at derivationSubmodule hP
  refine ⟨P, derivationSubmodule, fun z hz => (hP z hz).trans ?_⟩
  have := (norm_nonneg _).trans (hb z (zMembership_37 hz)).1
  have : (0 : ℝ) ≤ L := L.cast_nonneg
  gcongr; linarith
end

section
open Polynomial Finset
theorem tLeNatAbs {T : ℂ[X]} {c : ℝ} (h : ∀ i, ‖T.coeff i‖ ≤ c) {μ : ℂ} (hμ : ‖μ‖ ≤ 1) (m i : ℕ) : ‖(T * (C μ * X) ^ m).coeff i‖ ≤ c := by
  have hc := (norm_nonneg _).trans (h 0)
  rw [mul_pow, ← C_pow, mul_left_comm, coeff_C_mul, norm_mul, norm_pow, coeff_mul_X_pow']
  refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hμ)).trans ?_
  split_ifs
  · exact h _
  · simpa using hc

theorem lift {ι : Type} (n : ℕ) (μ : ι → ℂ) (hμ : ∀ i, ‖μ i‖ ≤ 1) (s : Finset ι) : ∀ (T : ℂ[X]) (c : ℝ), (∀ i, ‖T.coeff i‖ ≤ c) →
    ∃ A : ℂ[X], A.natDegree ≤ n + s.card ∧ ∏ i ∈ s, (1 - C (μ i) * X) ∣ A ∧ X ^ n ∣ A - T ∧
      ∀ i, ‖A.coeff i‖ ≤ (2 * n) ^ s.card * c := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro T c h
    have hc := (norm_nonneg _).trans (h 0)
    have e : ∀ i, (∑ j ∈ range n, monomial j (T.coeff j)).coeff i = if i < n then T.coeff i else 0 := fun i => by
      simp [coeff_monomial]
    refine ⟨∑ j ∈ range n, monomial j (T.coeff j), natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_, by simp,
      X_pow_dvd_iff.2 fun i hi => ?_, fun i => ?_⟩
    · rw [e, ite_eq_right (by omega)]
    · rw [coeff_sub, e, ite_eq_left hi, sub_self]
    · rw [e]; split_ifs
      · simpa using h i
      · simpa using hc
  | insert j s hj ih =>
    intro T c h
    obtain ⟨A, dA, h1, h2, h3⟩ := ih (T * ∑ m ∈ range n, (C (μ j) * X) ^ m) (n * c) fun i => by
      rw [mul_sum, finsetSum_coeff]
      exact (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ fun m _ => tLeNatAbs h (hμ j) m i).trans (by simp))
    rw [card_insert_of_notMem hj, prod_insert hj]
    refine ⟨(1 - C (μ j) * X) * A, natDegree_mul_le.trans ?_, mul_dvd_mul_left _ h1, ?_, fun i => ?_⟩
    · have : (1 - C (μ j) * X).natDegree ≤ 1 := by compute_degree
      omega
    · have e : (1 - C (μ j) * X) * A - T = (1 - C (μ j) * X) * (A - T * ∑ m ∈ range n, (C (μ j) * X) ^ m) -
          X ^ n * (C (μ j) ^ n * T) := by
        rw [mul_sub, mul_left_comm _ T, mul_neg_geom_sum]; ring
      rw [e]; exact dvd_sub (h2.mul_left _) (dvd_mul_right _ _)
    · have e : (1 - C (μ j) * X) * A = A - A * (C (μ j) * X) ^ 1 := by ring
      rw [e, coeff_sub]
      exact (norm_sub_le _ _).trans ((add_le_add (h3 i) (tLeNatAbs h3 (hμ j) 1 i)).trans (le_of_eq (by ring)))

def endInProof_3 (l : ℂ) : Module.End ℂ ℂ[X] := derivative + algebraMap ℂ _ l
def lam (k : ℕ) : ℂ := -(2 * π * I * k)

theorem derivativeEqZero {n : ℕ} {q : ℂ[X]} (hq : q.natDegree < n) : ((derivative : Module.End ℂ ℂ[X]) ^ n) q = 0 := by
  rw [Module.End.pow_apply]; exact iterate_derivative_eq_zero hq

theorem aevalElim {n : ℕ} {l : ℂ} (hl : l ≠ 0) {A q : ℂ[X]} (h : (1 - C l⁻¹ * X) ^ n ∣ A) (hq : q.natDegree < n) :
    aeval (endInProof_3 l) A q = 0 := by
  obtain ⟨B, rfl⟩ := h
  have e : aeval (endInProof_3 l) (1 - C l⁻¹ * X) = (-l⁻¹) • (derivative : Module.End ℂ ℂ[X]) := by
    rw [map_sub, map_one, map_mul, aeval_C, aeval_X, endInProof_3, mul_add, ← map_mul, inv_mul_cancel₀ hl, map_one, neg_smul, Algebra.smul_def]
    abel
  rw [mul_comm, map_mul, map_pow, e, _root_.smul_pow, Module.End.mul_apply, LinearMap.smul_apply, derivativeEqZero hq, smul_zero, map_zero]

theorem mvPolynomialIffMatrix {n j : ℕ} {A q : ℂ[X]} (h : X ^ n ∣ A - X ^ j) (hq : q.natDegree < n) : aeval (endInProof_3 0) A q = derivative^[j] q := by
  obtain ⟨B, e⟩ := h
  rw [sub_eq_iff_eq_add.1 e, mul_comm, endInProof_3, map_zero, add_zero, map_add, map_mul, map_pow, map_pow, aeval_X, LinearMap.add_apply,
    Module.End.mul_apply, derivativeEqZero hq, map_zero, zero_add, Module.End.pow_apply]

theorem aevalIdentity_6 {n : ℕ} {q : ℂ[X]} (hq : q.natDegree < n) (z : ℂ) :
    ∑ j ∈ range n, (-z) ^ j / j.factorial * (derivative^[j] q).eval z = q.eval 0 := by
  rw [← neg_add_cancel z, ← taylor_eval, eval_eq_sum_range' (n := n) (by rwa [natDegree_taylor])]
  refine sum_congr rfl fun j _ => ?_
  have : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 j.factorial_ne_zero
  rw [taylor_coeff, ← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul, nsmul_eq_mul]
  field_simp

theorem centerInvariant (n K : ℕ) : ∃ p : ℕ → ℂ[X], (∀ i, (p i).natDegree ≤ n) ∧
    (∀ i z, ‖(p i).eval z‖ ≤ (2 * n) ^ ((K + 1) * n) * Real.exp ‖z‖) ∧ ∀ k < K + 2, ∀ q : ℂ[X], q.natDegree < n → ∀ z,
      ∑ i ∈ range (n * (K + 2) + 1), (p i).eval z * ((endInProof_3 (lam k) ^ i) q).eval z = if k = 0 then q.eval 0 else 0 := by
  have hl : ∀ k, 1 ≤ ‖lam (k + 1)‖ := fun k => by
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    rw [lam, norm_neg, norm_mul, norm_mul, norm_mul, norm_I, norm_real, Complex.norm_natCast, Real.norm_of_nonneg Real.pi_pos.le]
    push_cast; norm_num; nlinarith [Real.pi_gt_three]
  choose A dA h1 h2 h3 using fun j : ℕ => lift n (fun x : ℕ × ℕ => (lam (x.1 + 1))⁻¹)
    (fun x => by rw [norm_inv]; exact inv_le_one_of_one_le₀ (hl _)) (range (K + 1) ×ˢ range n) (X ^ j) 1 fun i => by
      rw [coeff_X_pow]; split_ifs <;> simp
  simp only [card_product, card_range, prod_product, prod_const, mul_one] at dA h1 h3
  have ev : ∀ i z, (∑ j ∈ range n, monomial j ((-1) ^ j / j.factorial * (A j).coeff i)).eval z =
      ∑ j ∈ range n, (-z) ^ j / j.factorial * (A j).coeff i := fun i z => by
    rw [eval_finsetSum]; exact sum_congr rfl fun j _ => by rw [eval_monomial, neg_pow z]; ring
  refine ⟨fun i => ∑ j ∈ range n, monomial j ((-1) ^ j / j.factorial * (A j).coeff i), fun i =>
    natDegree_sum_le_of_forall_le _ _ fun j hj => (natDegree_monomial_le _).trans (mem_range.1 hj).le, fun i z => ?_,
    fun k hk q hq z => ?_⟩
  · rw [ev]
    refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (norm_nonneg z) n) (by positivity)))
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [norm_mul, norm_div, norm_pow, norm_neg, Complex.norm_natCast, mul_comm]
    exact mul_le_mul_of_nonneg_right (h3 j i) (by positivity)
  · have e : ∀ j, ∑ i ∈ range (n * (K + 2) + 1), (-z) ^ j / j.factorial * (A j).coeff i * ((endInProof_3 (lam k) ^ i) q).eval z =
        (-z) ^ j / j.factorial * (aeval (endInProof_3 (lam k)) (A j) q).eval z := fun j => by
      rw [aeval_eq_sum_range' (n := n * (K + 2) + 1) (by have := dA j; nlinarith), LinearMap.sum_apply, eval_finsetSum, mul_sum]
      exact sum_congr rfl fun i _ => by rw [LinearMap.smul_apply, eval_smul, smul_eq_mul, mul_assoc]
    simp only [ev, sum_mul]
    rw [sum_comm]
    simp only [e]
    rcases k with _ | k
    · have : lam 0 = 0 := by simp [lam]
      simp only [this, mvPolynomialIffMatrix (h2 _) hq, aevalIdentity_6 hq, ite_true]
    · have : ∀ j, aeval (endInProof_3 (lam (k + 1))) (A j) q = 0 := fun j => aevalElim (norm_pos_iff.1 (one_pos.trans_le (hl k)))
        ((dvd_prod_of_mem (fun x => (1 - C (lam (x + 1))⁻¹ * X) ^ n) (mem_range.2 (by omega))).trans (h1 j)) hq
      simp [this]

theorem iteratedDerivEqEval {ι : Type} (s : Finset ι) (q : ι → ℂ[X]) (l : ι → ℂ) (i : ℕ) :
    iteratedDeriv i (fun z => ∑ x ∈ s, (q x).eval z * exp (l x * z)) = fun z => ∑ x ∈ s, ((endInProof_3 (l x) ^ i) (q x)).eval z * exp (l x * z) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ, ih]
    funext z
    refine HasDerivAt.deriv (HasDerivAt.fun_sum fun x _ => ?_)
    convert (Polynomial.hasDerivAt ((endInProof_3 (l x) ^ i) (q x)) z).fun_mul ((hasDerivAt_id' z).const_mul (l x)).cexp using 1
    rw [pow_succ', Module.End.mul_apply]
    generalize (endInProof_3 (l x) ^ i) (q x) = u
    simp [endInProof_3]; ring
end

section
open Finset
theorem expIdentity_7 (k : ℕ) (z : ℂ) : exp (lam k * z) = (expIdentity_5 z)⁻¹ ^ k := by
  rw [expIdentity_5, ← exp_neg, ← exp_nat_mul, lam]; congr 1; ring
theorem expIdentity_10 (k : ℕ) (z : ℂ) : ‖exp (lam k * z)‖ = Real.exp (2 * π * k * z.im) := by simp [lam, norm_exp]

theorem polynomialIdentity_2 {B : ℝ} {f : ℂ → ℂ} (k : ℕ) (hd : DifferentiableOn ℂ f (CardCondition (1 / 2)))
    (hb : ∀ z ∈ CardCondition (1 / 2), ‖f z‖ ≤ B * Real.exp (2 * π * k * z.im) ∧ f (z + 1) = f z) :
    ∃ a, ‖a‖ ≤ B ∧ ∀ z ∈ CardCondition (1 / 2), ‖f z - a * exp (lam k * z)‖ ≤ B * Real.exp (2 * π * (k - 1) * z.im) := by
  obtain ⟨a, ha, h⟩ := peel (B := B) (F := fun z => f z / exp (lam k * z)) (hd.div (by fun_prop) fun _ _ => exp_ne_zero _)
    fun z hz => ⟨by rw [norm_div, expIdentity_10, div_le_iff₀ (Real.exp_pos _)]; exact (hb z hz).1,
      by simp only [expIdentity_7, expIdentityIdentity_20, (hb z hz).2]⟩
  refine ⟨a, ha, fun z hz => ?_⟩
  have hB := (norm_nonneg _).trans ha
  have e : f z - a * exp (lam k * z) = (f z / exp (lam k * z) - a) * exp (lam k * z) := by
    have := exp_ne_zero (lam k * z); field_simp
  have h2 : 2 * B / Real.exp (2 * π * (1 / 2)) ≤ B := by
    rw [div_le_iff₀ (Real.exp_pos _)]; nlinarith [Real.add_one_le_exp (2 * π * (1 / 2)), Real.pi_gt_three]
  rw [e, norm_mul, expIdentity_10]
  refine (mul_le_mul_of_nonneg_right ((h z hz).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))) (Real.exp_pos _).le).trans
    (le_of_eq ?_)
  rw [expIdentityEqExp, mul_assoc, ← Real.exp_add]; congr 2; ring

theorem normLeCardCondition {B : ℝ} (K : ℕ) : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (CardCondition (1 / 2)) →
    (∀ z ∈ CardCondition (1 / 2), ‖f z‖ ≤ B * Real.exp (2 * π * K * z.im) ∧ f (z + 1) = f z) → ∃ a : ℕ → ℂ, ‖a 0‖ ≤ B ∧
      ∀ z ∈ CardCondition (1 / 2), ‖f z - ∑ k ∈ range (K + 1), a k * exp (lam k * z)‖ ≤ B * Real.exp (-(2 * π * z.im)) := by
  induction K with
  | zero =>
    intro f hd hb
    obtain ⟨a, ha, h⟩ := polynomialIdentity_2 0 hd hb
    exact ⟨fun _ => a, ha, fun z hz => by simpa using h z hz⟩
  | succ K ih =>
    intro f hd hb
    obtain ⟨a', -, h⟩ := polynomialIdentity_2 (K + 1) hd hb
    obtain ⟨a, ha, h'⟩ := ih (fun z => f z - a' * exp (lam (K + 1) * z)) (hd.sub (by fun_prop)) fun z hz =>
      ⟨by simpa using h z hz, by simp only [expIdentity_7, expIdentityIdentity_20, (hb z hz).2]⟩
    refine ⟨update a (K + 1) a', by simpa using ha, fun z hz => ?_⟩
    rw [sum_range_succ, update_self, sum_congr rfl fun k hk => by rw [update_of_ne (mem_range.1 hk).ne]]
    convert h' z hz using 2; ring

theorem addMemCardCondition_2 {η : ℝ} {z : ℂ} (hz : z ∈ CardCondition η) (k : ℤ) : z + k ∈ CardCondition η := by simpa [CardCondition] using hz
theorem addMemCardCondition {η : ℝ} {z : ℂ} (hz : z ∈ CardCondition η) : z + 1 ∈ CardCondition η := by simpa [CardCondition] using hz
theorem fwdDiffIdentity_3 (m : ℕ) (g : ℂ → ℂ) (z : ℂ) : (fwdDiff 1)^[m + 1] g z = (fwdDiff 1)^[m] g (z + 1) - (fwdDiff 1)^[m] g z := by
  rw [iterate_succ_apply']; rfl

theorem split {η W : ℝ} (n : ℕ) (hW : n + 1 ≤ W) : ∀ (g : ℂ → ℂ) (w : ℝ → ℝ), DifferentiableOn ℂ g (CardCondition η) →
    (∀ z ∈ CardCondition η, (fwdDiff 1)^[n] g z = 0) → (∀ z ∈ CardCondition η, |z.re| ≤ W → ‖g z‖ ≤ w z.im) → ∃ f : ℕ → ℂ → ℂ,
      (∀ i < n, DifferentiableOn ℂ (f i) (CardCondition η) ∧ ∀ z ∈ CardCondition η, ‖f i z‖ ≤ (2 * (W + |z.im|)) ^ n ^ 2 * w z.im ∧ f i (z + 1) = f i z) ∧
        ∀ z ∈ CardCondition η, g z = ∑ i ∈ range n, z ^ i * f i z := by
  induction n with
  | zero => exact fun g w _ h _ => ⟨0, by simp, by simpa using h⟩
  | succ n ih =>
    intro g w hd h0 hb
    push_cast at hW
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have d1 : ∀ m, DifferentiableOn ℂ ((fwdDiff 1)^[m] g) (CardCondition η) := fun m => by
      induction m with
      | zero => exact hd
      | succ m hHdiff => exact ((hHdiff.comp (f := (· + 1)) (by fun_prop) fun z => addMemCardCondition).sub hHdiff).congr fun z _ => fwdDiffIdentity_3 m g z
    have d2 : ∀ (m : ℕ), ∀ z ∈ CardCondition η, 0 ≤ z.re → z.re + m ≤ W → ‖(fwdDiff 1)^[m] g z‖ ≤ 2 ^ m * w z.im := fun m => by
      induction m with
      | zero => exact fun z hz h1 h2 => by simpa using hb z hz (by rw [abs_of_nonneg h1]; simpa using h2)
      | succ m hHdiff =>
        intro z hz h1 h2
        push_cast at h2
        have h3 := hHdiff (z + 1) (addMemCardCondition hz) (by simp; linarith) (by simp; linarith)
        rw [add_im, one_im, add_zero] at h3
        rw [fwdDiffIdentity_3, pow_succ]
        linarith [norm_sub_le ((fwdDiff 1)^[m] g (z + 1)) ((fwdDiff 1)^[m] g z), hHdiff z hz h1 (by linarith)]
    set u : ℂ → ℂ := fun z => (fwdDiff 1)^[n] g z / n.factorial with hu
    have u1 : ∀ z ∈ CardCondition η, u (z + 1) = u z := fun z hz => by
      simp only [hu, sub_eq_zero.1 ((fwdDiffIdentity_3 n g z).symm.trans (h0 z hz))]
    have hPowIdentity_18 : ∀ k : ℤ, ∀ z ∈ CardCondition η, u (z + k) = u z := fun k z hz => by
      induction k using Int.induction_on with
      | zero => simp
      | succ k succInProof_15 => rw [← succInProof_15, ← u1 _ (addMemCardCondition_2 hz k)]; push_cast; rw [add_assoc]
      | pred k succInProof_15 => rw [← succInProof_15, ← u1 _ (addMemCardCondition_2 hz (-k - 1))]; push_cast; congr 1; ring
    have ub : ∀ z ∈ CardCondition η, ‖u z‖ ≤ 2 ^ n * w z.im := fun z hz => by
      have := d2 n _ (addMemCardCondition_2 hz (-⌊z.re⌋)) (by simp; linarith [Int.floor_le z.re]) (by simp; linarith [Int.lt_floor_add_one z.re])
      rw [add_im, intCast_im, add_zero] at this
      rw [← hPowIdentity_18 (-⌊z.re⌋) z hz, hu, norm_div, Complex.norm_natCast]
      exact (div_le_self (norm_nonneg _) (by exact_mod_cast n.factorial_pos)).trans this
    have hw : ∀ z ∈ CardCondition η, 0 ≤ w z.im := fun z hz => nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (ub z hz)) (by positivity)
    have hT : ∀ y : ℝ, 2 ≤ 2 * (W + |y|) := fun y => by linarith [abs_nonneg y]
    have d3 : ∀ m, ∀ z ∈ CardCondition η, (fwdDiff 1)^[m] (fun z => g z - z ^ n * u z) z =
        (fwdDiff 1)^[m] g z - (fwdDiff 1)^[m] (fun z : ℂ => z ^ n) z * u z := fun m => by
      induction m with
      | zero => simp
      | succ m hHdiff => intro z hz; rw [fwdDiffIdentity_3, fwdDiffIdentity_3, fwdDiffIdentity_3, hHdiff z hz, hHdiff _ (addMemCardCondition hz), u1 z hz]; ring
    have isUnitDet : DifferentiableOn ℂ u (CardCondition η) := (d1 n).div_const _
    obtain ⟨f, hf, e⟩ := ih (by linarith) (fun z => g z - z ^ n * u z) (fun y => (2 * (W + |y|)) ^ (n + 1) * w y)
      (hd.sub (DifferentiableOn.mul (by fun_prop) isUnitDet)) (fun z hz => by
        have : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
        rw [d3 n z hz, fwdDiff_iter_eq_factorial, hu, Pi.natCast_apply]; field_simp; ring) fun z hz h => by
        have h1 : ‖z ^ n * u z‖ ≤ (2 * (W + |z.im|)) ^ n * w z.im := by
          rw [norm_mul, norm_pow, mul_pow, mul_comm (2 ^ n), mul_assoc]
          exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ((norm_le_abs_re_add_abs_im z).trans (by linarith)) _) (ub z hz)
            (norm_nonneg _) (pow_nonneg (by linarith [hT z.im]) _)
        have h2 := le_mul_of_one_le_left (hw z hz) (one_le_pow₀ (n := n) (one_le_two.trans (hT z.im)))
        have h3 := mul_le_mul_of_nonneg_right (hT z.im) ((hw z hz).trans h2)
        rw [pow_succ', mul_assoc]
        linarith [norm_sub_le (g z) (z ^ n * u z), hb z hz h]
    refine ⟨update f n u, fun i hi => ?_, fun z hz => ?_⟩
    · rcases eq_or_ne i n with rfl | h
      · rw [update_self]
        exact ⟨isUnitDet, fun z hz => ⟨(ub z hz).trans (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ zero_le_two (hT _) _).trans
          (pow_le_pow_right₀ (one_le_two.trans (hT _)) (by nlinarith))) (hw z hz)), u1 z hz⟩⟩
      · rw [update_of_ne h]
        obtain ⟨h1, h2⟩ := hf i (by omega)
        refine ⟨h1, fun z hz => ⟨(h2 z hz).1.trans ?_, (h2 z hz).2⟩⟩
        rw [← mul_assoc, ← pow_add]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_two.trans (hT _)) (by nlinarith)) (hw z hz)
    · rw [sum_range_succ, update_self, sum_congr rfl fun k hk => by rw [update_of_ne (mem_range.1 hk).ne], ← e z hz]; ring
end

section
open Finset Polynomial
def UoImpl (N : ℕ) (p : ℕ → ℂ[X]) (g : ℂ → ℂ) (z : ℂ) : ℂ := ∑ i ∈ range N, (p i).eval z * iteratedDeriv i g z

theorem isOpenMemTarget {z w : ℂ} {ρ : ℝ} (h : w ∈ closedBall z ρ) : |w.re| ≤ |z.re| + ρ ∧ z.im - ρ ≤ w.im := by
  rw [mem_closedBall, dist_eq_norm] at h
  have h1 := (abs_re_le_norm _).trans h
  have h2 := abs_le.1 ((abs_im_le_norm _).trans h)
  rw [sub_re] at h1; rw [sub_im] at h2
  exact ⟨by linarith [abs_sub_abs_le_abs_sub w.re z.re], by linarith⟩

theorem differentiableOnCardCondition {N : ℕ} {p : ℕ → ℂ[X]} {r : ℂ → ℂ} {η : ℝ} (hd : DifferentiableOn ℂ r (CardCondition η)) : DifferentiableOn ℂ (UoImpl N p r) (CardCondition η) :=
  DifferentiableOn.fun_sum fun i _ => (p i).differentiable.differentiableOn.mul (by
    rw [iteratedDeriv_eq_iterate]; exact ((hd.analyticOnNhd (isOpenCardCondition η)).iterated_deriv i).differentiableOn)

theorem powLeFactorial_12 {x : ℝ} (hx : 0 ≤ x) (m : ℕ) : x ^ m ≤ m.factorial * Real.exp x :=
  (div_le_iff₀' (by exact_mod_cast m.factorial_pos)).1 (Real.pow_div_factorial_le_exp x hx m)

structure matrixInProof_2 (M : ℕ) (Q : ℝ) : Prop where
  p : ∀ a b : ℕ, a ≤ M → b ≤ M → (a : ℝ) ^ b ≤ Q
  f : ∀ b ≤ M, (b.factorial : ℝ) ≤ Q
  e : ∀ x : ℝ, x ≤ M → Real.exp x ≤ Q
  m : 16 ≤ M

theorem dNotMemAdjoin {M : ℕ} (h : 16 ≤ M) : matrixInProof_2 M (M ^ M : ℕ) := by
  have p : ∀ a b : ℕ, a ≤ M → b ≤ M → (a : ℝ) ^ b ≤ (M ^ M : ℕ) := fun a b ha hb => by
    exact_mod_cast (Nat.pow_le_pow_left ha b).trans (Nat.pow_le_pow_right (by omega) hb)
  refine ⟨p, fun b hb => le_trans (by exact_mod_cast b.factorial_le_pow) (p b b hb hb), fun x hx => ?_, h⟩
  refine (Real.exp_le_exp.2 hx).trans (le_trans ?_ (p 3 M (by omega) le_rfl))
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (by have := Real.exp_one_lt_d9; push_cast; linarith) _

theorem matrixInProof_2.le {M : ℕ} {Q : ℝ} (h : matrixInProof_2 M Q) {a : ℕ} (ha : a ≤ M) : (a : ℝ) ≤ Q := by simpa using h.p a 1 ha (by have := h.m; omega)
theorem matrixInProof_2.ex {M : ℕ} {Q : ℝ} (h : matrixInProof_2 M Q) {x y : ℝ} (e : x ≤ M + y) : Real.exp x ≤ Q * Real.exp y :=
  (Real.exp_le_exp.2 e).trans ((Real.exp_add _ _).le.trans (mul_le_mul_of_nonneg_right (h.e _ le_rfl) (Real.exp_pos _).le))

theorem computableGtTail {M N : ℕ} {Q E : ℝ} (h : matrixInProof_2 M Q) (hN : N ≤ M) {p : ℕ → ℂ[X]} (hp : ∀ i z, ‖(p i).eval z‖ ≤ Q * Real.exp ‖z‖)
    {r : ℂ → ℂ} (hd : DifferentiableOn ℂ r (CardCondition (1 / 2))) (hE : 0 ≤ E)
    (hb : ∀ z ∈ CardCondition (1 / 2), |z.re| ≤ 2 → ‖r z‖ ≤ E * Real.exp ((1 - 2 * π) * z.im)) (z : ℂ) (h1 : -(3 / 8) ≤ z.im) (h2 : |z.re| ≤ 9 / 8) :
    ‖UoImpl N p r z‖ ≤ Q ^ 5 * E * Real.exp (-π * z.im) := by
  have hQ : (16 : ℝ) ≤ Q := by exact_mod_cast h.le h.m
  have hM : (16 : ℝ) ≤ M := by exact_mod_cast h.m
  have hs : closedBall z (1 / 16) ⊆ CardCondition (1 / 2) := fun w hw => by have := (isOpenMemTarget hw).2; change (_ : ℝ) < _; linarith
  have : ∀ i ∈ range N, ‖(p i).eval z * iteratedDeriv i r z‖ ≤ Q ^ 4 * E * Real.exp (-π * z.im) := fun i hi => by
    have hi := (mem_range.1 hi).le.trans hN
    have h3 := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (C := E * Real.exp (1 + (1 - 2 * π) * z.im)) i
      (by norm_num : (0 : ℝ) < 1 / 16) (hd.diffContOnCl_ball hs) fun w hw => by
        have := isOpenMemTarget (sphere_subset_closedBall hw)
        refine (hb w (hs (sphere_subset_closedBall hw)) (by linarith)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hE)
        nlinarith [Real.pi_gt_three, Real.pi_le_four]
    have h4 : Real.exp ‖z‖ * Real.exp (1 + (1 - 2 * π) * z.im) ≤ Q * Real.exp (-π * z.im) := by
      rw [← Real.exp_add]
      have := norm_le_abs_re_add_abs_im z
      have : |z.im| ≤ z.im + 1 := abs_le.2 ⟨by linarith, by linarith⟩
      exact h.ex (by nlinarith [Real.pi_gt_three, Real.pi_le_four])
    have h5 : (16 : ℝ) ^ i ≤ Q := by exact_mod_cast h.p 16 i h.m hi
    have h6Impl := h.f i hi
    rw [one_div, inv_pow, div_inv_eq_mul] at h3
    calc _ ≤ Q * Real.exp ‖z‖ * (i.factorial * (E * Real.exp (1 + (1 - 2 * π) * z.im)) * 16 ^ i) :=
          (norm_mul _ _).le.trans (mul_le_mul (hp i z) h3 (norm_nonneg _) (by positivity))
      _ = Q * i.factorial * 16 ^ i * E * (Real.exp ‖z‖ * Real.exp (1 + (1 - 2 * π) * z.im)) := by ring
      _ ≤ Q * Q * Q * E * (Q * Real.exp (-π * z.im)) := by gcongr
      _ = _ := by ring
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ this).trans ?_)
  rw [card_range, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (h.le hN) (by positivity)).trans (le_of_eq (by ring))

theorem normLeDeriv (n K : ℕ) {M : ℕ} {Q : ℝ} (h : matrixInProof_2 M Q) (m1 : n * (K + 2) + 1 ≤ M) (prodEqMul : n ^ 2 ≤ M) (maxLeMaxRightMap : 2 * n + 9 ≤ M)
    (modelInProof : (K + 1) * n ≤ M) : ∃ p : ℕ → ℂ[X], (∀ i, (p i).natDegree ≤ n) ∧
    (∀ q : ℂ[X], q.natDegree < n → ∀ z, UoImpl (n * (K + 2) + 1) p q.eval z = q.eval 0) ∧
    ∀ (g : ℂ → ℂ) (B : ℝ), DifferentiableOn ℂ g (CardCondition (1 / 2)) → (∀ z ∈ CardCondition (1 / 2), (fwdDiff 1)^[n] g z = 0) →
      (∀ z ∈ CardCondition (1 / 2), |z.re| ≤ n + 2 → ‖g z‖ ≤ B * Real.exp (2 * π * K * z.im)) →
      ∀ z : ℂ, -(1 / 4) < z.im → |z.re| < 1 → ‖UoImpl (n * (K + 2) + 1) p g z‖ ≤ Q ^ 13 * B ∧
        ‖deriv (UoImpl (n * (K + 2) + 1) p g) z‖ ≤ Q ^ 13 * B * Real.exp (-π * z.im) := by
  obtain ⟨p, dp, hp, mvPolynomialIff⟩ := centerInvariant n K
  have analyticAtInProof : lam 0 = 0 := by simp [lam]
  have hU : ∀ {ι : Type} (s : Finset ι) (q : ι → ℂ[X]) (k : ι → ℕ), (∀ x ∈ s, (q x).natDegree < n ∧ k x < K + 2) → ∀ z,
      UoImpl (n * (K + 2) + 1) p (fun z => ∑ x ∈ s, (q x).eval z * exp (lam (k x) * z)) z =
        ∑ x ∈ s, if k x = 0 then (q x).eval 0 else 0 := fun s q k hs z => by
    simp only [UoImpl, iteratedDerivEqEval, mul_sum, ← mul_assoc]
    rw [sum_comm]
    refine sum_congr rfl fun x hx => ?_
    rw [← sum_mul, mvPolynomialIff _ (hs x hx).2 _ (hs x hx).1]
    split_ifs with e <;> simp [e, analyticAtInProof]
  refine ⟨p, dp, fun q hq z => by simpa [analyticAtInProof] using hU {()} (fun _ => q) (fun _ => 0) (fun _ _ => ⟨hq, by omega⟩) z,
    fun g B hd h0 hb => ?_⟩
  have hQ : (16 : ℝ) ≤ Q := by exact_mod_cast h.le h.m
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hM : (n : ℝ) + 9 ≤ M := by exact_mod_cast (by omega : n + 9 ≤ M)
  have hB : 0 ≤ B := by simpa using (norm_nonneg _).trans (hb 0 (by simp [CardCondition]) (by simp; linarith))
  have hNLeQ : (n : ℝ) ≤ Q := h.le (by omega)
  have hy : ∀ z ∈ CardCondition (1 / 2), -(1 / 2) < z.im ∧ |z.im| ≤ z.im + 1 := fun z (hz : (_ : ℝ) < _) => ⟨hz, abs_le.2 ⟨by linarith, by linarith⟩⟩
  obtain ⟨f, hf, e⟩ := split n (by linarith) g (fun y => B * Real.exp (2 * π * K * y)) hd h0 hb
  choose! a ha hr using fun i (hi : i < n) => normLeCardCondition (B := Q ^ 3 * B) (K + 1) (f i) (hf i hi).1 fun z hz => ⟨((hf i hi).2 z hz).1.trans (by
    have h1 : (2 : ℝ) ^ n ^ 2 ≤ Q := by exact_mod_cast h.p 2 (n ^ 2) (by omega) prodEqMul
    have h2 := h.f _ prodEqMul
    have h3 := powLeFactorial_12 (x := n + 2 + |z.im|) (by positivity) (n ^ 2)
    have h4 : Real.exp (n + 2 + |z.im|) * Real.exp (2 * π * K * z.im) ≤ Q * Real.exp (2 * π * (K + 1 : ℕ) * z.im) := by
      rw [← Real.exp_add]
      exact h.ex (by rw [Nat.cast_succ K]; nlinarith [hy z hz, Real.pi_gt_three, Real.pi_le_four])
    calc _ ≤ Q * (Q * Real.exp (n + 2 + |z.im|)) * (B * Real.exp (2 * π * K * z.im)) := by
          rw [mul_pow]; gcongr; exact h3.trans (by gcongr)
      _ = Q ^ 2 * B * (Real.exp (n + 2 + |z.im|) * Real.exp (2 * π * K * z.im)) := by ring
      _ ≤ Q ^ 2 * B * (Q * Real.exp (2 * π * (K + 1 : ℕ) * z.im)) := by gcongr
      _ = _ := by ring), ((hf i hi).2 z hz).2⟩
  set s : ℂ → ℂ := fun z => ∑ x ∈ range n ×ˢ range (K + 2), (monomial x.1 (a x.1 x.2)).eval z * exp (lam x.2 * z) with hs
  have sd : Differentiable ℂ s := Differentiable.fun_sum fun x _ => (Polynomial.differentiable _).mul (by fun_prop)
  have fractionRingAlgebraMap : DifferentiableOn ℂ (fun z => g z - s z) (CardCondition (1 / 2)) := hd.sub sd.differentiableOn
  have T := computableGtTail (E := Q ^ 6 * B) h m1 (p := p) (fun i z => (hp i z).trans (by
    gcongr; exact_mod_cast h.p (2 * n) _ (by omega) modelInProof)) fractionRingAlgebraMap (by positivity) fun z hz h2 => by
      have e2 : g z - s z = ∑ i ∈ range n, z ^ i * (f i z - ∑ k ∈ range (K + 1 + 1), a i k * exp (lam k * z)) := by
        simp only [e z hz, hs, sum_product, eval_monomial, ← sum_sub_distrib, mul_sub, mul_sum]
        exact sum_congr rfl fun i _ => congrArg _ (sum_congr rfl fun k _ => by ring)
      have h4 : Real.exp ‖z‖ * Real.exp (-(2 * π * z.im)) ≤ Q * Real.exp ((1 - 2 * π) * z.im) := by
        rw [← Real.exp_add]
        exact h.ex (by linarith [hy z hz, norm_le_abs_re_add_abs_im z])
      rw [e2]
      refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (Q ^ 5 * B * Real.exp ((1 - 2 * π) * z.im)) fun i hi => ?_).trans ?_)
      · have hi := mem_range.1 hi
        have h5 := h.f i (by omega)
        calc _ ≤ Q * Real.exp ‖z‖ * (Q ^ 3 * B * Real.exp (-(2 * π * z.im))) := by
              rw [norm_mul, norm_pow]
              exact mul_le_mul ((powLeFactorial_12 (norm_nonneg z) i).trans (by gcongr)) (hr i hi z hz) (norm_nonneg _) (by positivity)
          _ = Q ^ 4 * B * (Real.exp ‖z‖ * Real.exp (-(2 * π * z.im))) := by ring
          _ ≤ Q ^ 4 * B * (Q * Real.exp ((1 - 2 * π) * z.im)) := by gcongr
          _ = _ := by ring
      · rw [card_range, nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right hNLeQ (by positivity)).trans (le_of_eq (by ring))
  set c : ℂ := ∑ i ∈ range n, a i 0 * 0 ^ i with hc
  have cbImpl : ‖c‖ ≤ Q ^ 4 * B := by
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (Q ^ 3 * B) fun i hi => ?_).trans ?_)
    · rw [norm_mul, norm_pow, norm_zero]
      exact (mul_le_of_le_one_right (norm_nonneg _) (zero_pow_le_one i)).trans (ha i (mem_range.1 hi))
    · rw [card_range, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hNLeQ (by positivity)).trans (le_of_eq (by ring))
  have e3Impl : ∀ z ∈ CardCondition (1 / 2), UoImpl (n * (K + 2) + 1) p g z = UoImpl (n * (K + 2) + 1) p (fun z => g z - s z) z + c := fun z hz => by
    have : UoImpl (n * (K + 2) + 1) p s z = c := (hU _ _ _ (fun x hx => ⟨(natDegree_monomial_le _).trans_lt
      (mem_range.1 (mem_product.1 hx).1), mem_range.1 (mem_product.1 hx).2⟩) z).trans (by simp [hc, sum_product, eval_monomial])
    rw [← this]
    simp only [UoImpl, iteratedDeriv_fun_sub (hd.analyticAt ((isOpenCardCondition _).mem_nhds hz)).contDiffAt (sd.analyticAt z).contDiffAt, mul_sub,
      sum_sub_distrib, sub_add_cancel]
  intro z h1 h2
  have hz : z ∈ CardCondition (1 / 2) := by change (_ : ℝ) < _; linarith
  constructor
  · have h3 : Real.exp (-π * z.im) ≤ Q := h.e _ (by nlinarith [Real.pi_gt_three, Real.pi_le_four])
    rw [e3Impl z hz]
    calc _ ≤ Q ^ 5 * (Q ^ 6 * B) * Q + Q ^ 12 * B := (norm_add_le _ _).trans (add_le_add
          ((T z (by linarith) (by linarith)).trans (by gcongr)) (cbImpl.trans (by gcongr <;> linarith)))
      _ = 2 * (Q ^ 12 * B) := by ring
      _ ≤ Q * (Q ^ 12 * B) := by gcongr; linarith
      _ = _ := by ring
  · have hs : closedBall z (1 / 8) ⊆ CardCondition (1 / 2) := fun w hw => by have := (isOpenMemTarget hw).2; change (_ : ℝ) < _; linarith
    rw [(show _ =ᶠ[𝓝 z] _ from eventually_of_mem ((isOpenCardCondition _).mem_nhds  hz) e3Impl).deriv_eq, deriv_add_const]
    refine (norm_deriv_le_of_forall_mem_sphere_norm_le (C := Q ^ 5      * (Q ^ 6 * B) * (Q * Real.exp (-π * z.im)))
      (by norm_num : (0 : ℝ) < 1 / 8) ((differentiableOnCardCondition fractionRingAlgebraMap).diffContOnCl_ball hs) fun w hw => ?_).trans ?_
    · have := isOpenMemTarget (sphere_subset_closedBall hw)
      exact (T w (by linarith) (by linarith)).trans (mul_le_mul_of_nonneg_left
        (h.ex (by nlinarith [Real.pi_gt_three, Real.pi_le_four])) (by   positivity))
    · calc _ = 8 * (Q ^ 12 * B * Real.exp (-π * z.im)) := by ring
        _ ≤ Q * (Q ^ 12 * B * Real.exp (-π * z.im)) := by gcongr; linarith
        _ = _ := by ring

theorem ackBound {m : ℕ} (h : 9 ≤ m) : ((m ^ 2) ^ m ^ 2) ^ 13 ≤ 2 ^ 2 ^ 2 ^ m := by
  have h1 : 4 * m + 4 ≤ 2 ^ m := by
    induction m, h using Nat.le_induction with
    | base => norm_num
    | succ m _ ih => rw [pow_succ]; omega
  have h2 : m ^ 4 ≤ (2 ^ m) ^ 4 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 4
  calc _ ≤ ((2 ^ m ^ 2) ^ m ^ 2) ^ 13 := Nat.pow_le_pow_left (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _) _
    _ = 2 ^ (13 * m ^ 4) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
    _ ≤ _ := Nat.pow_le_pow_right two_pos (le_trans ?_ (Nat.pow_le_pow_right two_pos h1))
  rw [pow_add, mul_comm 4, pow_mul]; omega
end

theorem logBound_20 (n K : ℕ) : 16 ≤ (n + K + 9) ^ 2 ∧ n * (K + 2) + 1 ≤ (n + K + 9) ^ 2 ∧ n ^ 2 ≤ (n + K + 9) ^ 2 ∧
    2 * n + 9 ≤ (n + K + 9) ^ 2 ∧ (K + 1) * n ≤ (n + K + 9) ^ 2 := by
  have e : (n + K + 9) ^ 2 = n ^ 2 + 2 * (n * K) + K ^ 2 + 18 * n + 18 * K + 81 := by ring
  rw [mul_add, add_mul, mul_comm K]; omega

end PureShimuraBounds.PolydiscPointCounting.ZeroPowLeOneDerivAddConstTheory
