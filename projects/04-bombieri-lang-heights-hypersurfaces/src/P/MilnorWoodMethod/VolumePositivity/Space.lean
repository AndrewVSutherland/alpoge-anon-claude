import P.MilnorWoodMethod.VolumePositivity.DiamondLowerBound

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.VolumePositivity
open Hyperbolic (Space detIdentity)

private def maxBeta {N r : ℕ} (ξ : Fin r → Space N) (v : Space N) : ℝ :=
  ∑ i, (Real.log (detIdentity (v - ξ i)) - Real.log (1 + detIdentity v))

private lemma detIdentityNonneg {N : ℕ} (v : Space N) : 0 ≤ detIdentity v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma detIdentityIdentity_23 {N : ℕ} (v : Space N) : detIdentity (-v) = detIdentity v := by
  unfold Hyperbolic.detIdentity
  simp

private lemma detIdentityLeCard {N : ℕ} (v : Space N) : detIdentity v ≤ N * ‖v‖ ^ 2 := by
  unfold Hyperbolic.detIdentity
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin N, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
    _ = N * ‖v‖ ^ 2 := by simp

private lemma normLeDetIdentity_2 {N : ℕ} (v : Space N) : ‖v‖ ^ 2 ≤ detIdentity v := by
  have h : ‖v‖ ≤ Real.sqrt (detIdentity v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    have hi : ‖v i‖ ^ 2 ≤ detIdentity v :=
      Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    simpa [abs_of_nonneg (norm_nonneg (v i))] using Real.abs_le_sqrt hi
  calc ‖v‖ ^ 2 ≤ Real.sqrt (detIdentity v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = detIdentity v := Real.sq_sqrt (detIdentityNonneg v)

private lemma detIdentityBound_14 {N : ℕ} (a b : Space N) : detIdentity (a - b) ≤ 2 * detIdentity a + 2 * detIdentity b := by
  unfold Hyperbolic.detIdentity
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : ‖(a - b) i‖ ≤ ‖a i‖ + ‖b i‖ := by simpa using norm_sub_le (a i) (b i)
  nlinarith [norm_nonneg ((a - b) i), norm_nonneg (a i), norm_nonneg (b i), sq_nonneg (‖a i‖ - ‖b i‖)]

private lemma detIdentityBound {N : ℕ} (v b : Space N) : detIdentity (v - b) ≤ 2 * (1 + detIdentity b) * (1 + detIdentity v) := by
  have := detIdentityBound_14 v b
  nlinarith [detIdentityNonneg v, detIdentityNonneg b, mul_nonneg (detIdentityNonneg v) (detIdentityNonneg b)]

private lemma detIdentityBound_21 {N : ℕ} (v b : Space N) : 1 + detIdentity v ≤ 2 * (1 + detIdentity b) * (1 + detIdentity (v - b)) := by
  have h := detIdentityBound_14 (v - b) (-b)
  rw [sub_neg_eq_add, sub_add_cancel, detIdentityIdentity_23] at h
  nlinarith [detIdentityNonneg (v - b), detIdentityNonneg b, mul_nonneg (detIdentityNonneg (v - b)) (detIdentityNonneg b)]

private lemma expEqDetIdentity_4 {N r : ℕ} (ξ : Fin r → Space N) (v : Space N) (hvImpl : ∀ i, 0 < detIdentity (v - ξ i)) :
    Real.exp (maxBeta ξ v) = ∏ i, detIdentity (v - ξ i) / (1 + detIdentity v) := by
  have h1 : 0 < 1 + detIdentity v := by linarith [detIdentityNonneg v]
  unfold maxBeta
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Real.exp_sub, Real.exp_log (hvImpl i), Real.exp_log h1]

private lemma maxBetaLeLog {N r : ℕ} (ξ : Fin r → Space N) (v : Space N) (hvImpl : ∀ i, 0 < detIdentity (v - ξ i)) :
    maxBeta ξ v ≤ ∑ j, Real.log (2 * (1 + detIdentity (ξ j))) ∧
      ∀ i, maxBeta ξ v ≤ Real.log (detIdentity (v - ξ i)) + ∑ j, Real.log (2 * (1 + detIdentity (ξ j))) := by
  have hAddEqOneMem : 0 < 1 + detIdentity v := by linarith [detIdentityNonneg v]
  have htermImpl : ∀ j, Real.log (detIdentity (v - ξ j)) - Real.log (1 + detIdentity v) ≤ Real.log (2 * (1 + detIdentity (ξ j))) := by
    intro j
    have hK : 0 < 2 * (1 + detIdentity (ξ j)) := by linarith [detIdentityNonneg (ξ j)]
    rw [sub_le_iff_le_add, ← Real.log_mul hK.ne' hAddEqOneMem.ne']
    exact Real.log_le_log (hvImpl j) (detIdentityBound v (ξ j))
  have hK : ∀ j, 0 ≤ Real.log (2 * (1 + detIdentity (ξ j))) := fun j =>
    Real.log_nonneg (by linarith [detIdentityNonneg (ξ j)])
  have hle : ∀ j, Real.log (detIdentity (v - ξ j)) - Real.log (1 + detIdentity v) ≤ Real.log (detIdentity (v - ξ j)) := fun j => by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + detIdentity v by linarith [detIdentityNonneg v])
    linarith
  unfold maxBeta
  refine ⟨Finset.sum_le_sum fun j _ => htermImpl j, fun i => ?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h2 : ∑ j ∈ Finset.univ.erase i, (Real.log (detIdentity (v - ξ j)) - Real.log (1 + detIdentity v)) ≤
      ∑ j, Real.log (2 * (1 + detIdentity (ξ j))) :=
    (Finset.sum_le_sum fun j _ => htermImpl j).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun j _ _ => hK j)
  linarith [hle i]

private lemma normLeExp_39 {N r : ℕ} (ξ : Fin r → Space N) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ c > (0 : ℝ), ∀ v, (∀ i, 0 < detIdentity (v - ξ i)) →
      ((∀ j, ρ ≤ ‖v - ξ j‖) → c ≤ Real.exp (maxBeta ξ v)) ∧
      ∀ i, ‖v - ξ i‖ < ρ → (∀ j, j ≠ i → ρ ≤ ‖v - ξ j‖) → c * ‖v - ξ i‖ ^ 2 ≤ Real.exp (maxBeta ξ v) := by
  have hK : ∀ j, 0 < 2 * (1 + detIdentity (ξ j)) := fun j => by linarith [detIdentityNonneg (ξ j)]
  have algebraMapInProof_151 : 0 < ρ ^ 2 := pow_pos hρ 2
  have hPowIdentity_620 : 0 < 1 + N * ρ ^ 2 := by positivity
  set b : Fin r → ℝ := fun j =>
    min (ρ ^ 2 / ((1 + ρ ^ 2) * (2 * (1 + detIdentity (ξ j))))) (1 / (2 * (1 + detIdentity (ξ j)) * (1 + N * ρ ^ 2))) with hcposInProof_3
  have hb : ∀ j, 0 < b j := fun j =>
    lt_min (div_pos algebraMapInProof_151 (mul_pos (by positivity) (hK j))) (div_pos one_pos (mul_pos (hK j) hPowIdentity_620))
  refine ⟨∏ j, b j, Finset.prod_pos fun j _ => hb j, fun v hvImpl => ?_⟩
  rw [expEqDetIdentity_4 ξ v hvImpl]
  have hfac : ∀ j, detIdentity (v - ξ j) / (2 * (1 + detIdentity (ξ j)) * (1 + detIdentity (v - ξ j))) ≤ detIdentity (v - ξ j) / (1 + detIdentity v) :=
    fun j => div_le_div_of_nonneg_left (hvImpl j).le (by linarith [detIdentityNonneg v]) (detIdentityBound_21 v (ξ j))
  have hfarImpl : ∀ j, ρ ≤ ‖v - ξ j‖ → b j ≤ detIdentity (v - ξ j) / (1 + detIdentity v) := by
    intro j hj
    have ht : ρ ^ 2 ≤ detIdentity (v - ξ j) := (pow_le_pow_left₀ hρ.le hj 2).trans (normLeDetIdentity_2 _)
    refine (min_le_left _ _).trans (le_trans ?_ (hfac j))
    rw [div_le_div_iff₀ (mul_pos (by positivity) (hK j)) (mul_pos (hK j) (by linarith))]
    nlinarith [hK j]
  have valuationAlgebraMap_5 : ∀ j, ‖v - ξ j‖ < ρ → b j * ‖v - ξ j‖ ^ 2 ≤ detIdentity (v - ξ j) / (1 + detIdentity v) := by
    intro j hj
    have ht1Impl : detIdentity (v - ξ j) ≤ N * ρ ^ 2 :=
      (detIdentityLeCard _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hj.le 2) (Nat.cast_nonneg _))
    have ht2Impl : ‖v - ξ j‖ ^ 2 ≤ detIdentity (v - ξ j) := normLeDetIdentity_2 _
    refine le_trans ?_ (hfac j)
    calc b j * ‖v - ξ j‖ ^ 2 ≤ 1 / (2 * (1 + detIdentity (ξ j)) * (1 + N * ρ ^ 2)) * detIdentity (v - ξ j) :=
          mul_le_mul (min_le_right _ _) ht2Impl (sq_nonneg _) (div_pos one_pos (mul_pos (hK j) hPowIdentity_620)).le
      _ ≤ detIdentity (v - ξ j) / (2 * (1 + detIdentity (ξ j)) * (1 + detIdentity (v - ξ j))) := by
        rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left (hvImpl j).le (mul_pos (hK j) (by linarith [hvImpl j]))
          (mul_le_mul_of_nonneg_left (by linarith) (hK j).le)
  have hq : ∀ j, 0 ≤ detIdentity (v - ξ j) / (1 + detIdentity v) := fun j => div_nonneg (hvImpl j).le (by linarith [detIdentityNonneg v])
  refine ⟨fun hallImpl => Finset.prod_le_prod₀ (fun j _ => (hb j).le) fun j _ => hfarImpl j (hallImpl j), fun i hi hValuationIdentityIdentity_8 => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => detIdentity (v - ξ j) / (1 + detIdentity v)) (Finset.mem_univ i)]
  calc b i * (∏ j ∈ Finset.univ.erase i, b j) * ‖v - ξ i‖ ^ 2
        = (b i * ‖v - ξ i‖ ^ 2) * ∏ j ∈ Finset.univ.erase i, b j := by ring
    _ ≤ detIdentity (v - ξ i) / (1 + detIdentity v) * ∏ j ∈ Finset.univ.erase i, detIdentity (v - ξ j) / (1 + detIdentity v) :=
        mul_le_mul (valuationAlgebraMap_5 i hi)
          (Finset.prod_le_prod₀ (fun j _ => (hb j).le) fun j hj => hfarImpl j (hValuationIdentityIdentity_8 j (Finset.ne_of_mem_erase hj)))
          (Finset.prod_nonneg fun j _ => (hb j).le) (hq i)

private lemma isEvenlyCoveredToIsEvenlyCovered {X : Type} [TopologicalSpace X] {N : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X N) : U.ChartMvPolynomialChartAtSourceData id 1 := by
  refine ⟨fun x _ => IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Unit)
    ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ, (Homeomorph.prodUnique _ Unit).symm,
      fun _ => rfl⟩, fun x _ => ?_⟩
  simp

private lemma cBound_44 (l : ModelCondition) {X : Type} [TopologicalSpace X] {N : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X N) (hU : U.MvPolynomialEvalCondition)
    {φ : X → ℝ} (hφ : U.ContinuousOnClosedBallCondition φ) {ξ : Space N} (hξ : MvPolynomial.eval ξ U.Δ ≠ 0) :
    ∃ c : ℝ, ∀ᶠ ζ in 𝓝 ξ, ∀ x ∈ U.detLogIff ζ, φ x ≤ c := by
  obtain ⟨a, C, hC⟩ := ((l.detIdentityZeroLeOne N X U hU).2.2.2.2.2.2.2.2 φ hφ).2
  set G : Space N → ℝ := fun ζ => a * ((U.Δ.totalDegree + 1) * Real.log (1 + detIdentity ζ) -
    Real.log ‖MvPolynomial.eval ζ U.Δ‖) + C
  have hContDiffEqContDiffId : Continuous fun ζ : Space N => detIdentity ζ := by
    unfold Hyperbolic.detIdentity; fun_prop
  have hpos : (1 : ℝ) + detIdentity ξ ≠ 0 := by
    have : 0 ≤ detIdentity ξ := Finset.sum_nonneg fun _ _ => by positivity
    positivity
  have hG : ContinuousAt G ξ := by
    refine ContinuousAt.add (ContinuousAt.mul continuousAt_const (ContinuousAt.sub ?_ ?_)) continuousAt_const
    · exact continuousAt_const.mul ((continuousAt_const.add hContDiffEqContDiffId.continuousAt).log hpos)
    · exact ((MvPolynomial.continuous_eval U.Δ).continuousAt.norm).log (norm_ne_zero_iff.mpr hξ)
  refine ⟨G ξ + 1, ?_⟩
  filter_upwards [hG.eventually (gt_mem_nhds (lt_add_one (G ξ)))] with ζ hζ x hx
  obtain ⟨icc_27, hxp⟩ := hx
  have hxp : U.p x = ζ := hxp
  have h := hC x icc_27
  simp only [SpaceMvPolynomialIsCoveringMapOnData.α, hxp] at h
  linarith

private lemma pointEqGenus (l : ModelCondition) {X : Type} [TopologicalSpace X] {n r : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1))
    (hU : U.IsConnectedCondition) (ξ : Fin r → Space (n + 1)) :
    ∃ V : SpaceMvPolynomialIsCoveringMapOnData X (n + 1), U.CoeffCondition_4 V 1 ∧ V.p = U.p ∧ ∀ x ∈ V.Ω, ∀ i, 0 < detIdentity (U.p x - ξ i) := by
  classical
  set Q : MvPolynomial (Fin (n + 1)) ℂ := ∏ i, (MvPolynomial.X 0 - MvPolynomial.C (ξ i 0)) with hQ
  have hAevalEqErase : ∀ v : Space (n + 1), MvPolynomial.eval v Q = ∏ i, (v 0 - ξ i 0) := fun v => by
    simp [hQ]
  have hmodImpl : U.MvPolynomialEvalCondition_3 fun x => ∏ i, (U.p x 0 - ξ i 0) := by
    have := (l.detIdentityZeroLeOne (n + 1) X U hU.1).1 Q
    simpa only [hAevalEqErase] using this
  have hAevalGtElim : Q ≠ 0 := by
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (Finset.univ.image fun i => ξ i 0)
    intro h
    have h' := hAevalEqErase (fun _ => c)
    rw [h, map_zero] at h'
    refine (Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr ?_) h'.symm
    rintro rfl
    exact hc (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  obtain ⟨v, hvImpl⟩ : ∃ v, MvPolynomial.eval v (U.Δ * Q) ≠ 0 := by
    by_contra h
    simp only [ne_eq, not_exists, not_not] at h
    exact mul_ne_zero hU.1.1 hAevalGtElim (MvPolynomial.funext fun v => by simpa using h v)
  rw [map_mul] at hvImpl
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  have circleMapInProof_4 := l.fderivIdentity_2 (n + 1) X U hU.1
  have hdegImpl : 0 < U.asIdealEqP := by
    rw [← circleMapInProof_4.2.1 (U.p x₀) (hU.1.2.1 x₀ hx₀)]
    exact (Set.ncard_pos (hU.1.2.2.2 _)).mpr ⟨x₀, hx₀, rfl⟩
  have hNeInProof : (U.detLogIff v).Nonempty := by
    rw [← Set.ncard_pos (hU.1.2.2.2 v), circleMapInProof_4.2.1 v (left_ne_zero_of_mul hvImpl)]
    exact hdegImpl
  obtain ⟨x, icc_27, hxp⟩ := hNeInProof
  have hxp : U.p x = v := hxp
  obtain ⟨V, hUV, hp, hg⟩ := (l.sliceInProof_4 (n + 1) X U _ hU hmodImpl
    ⟨x, icc_27, by rw [hxp, ← hAevalEqErase]; exact right_ne_zero_of_mul hvImpl⟩).1
  refine ⟨V, hUV, hp, fun y hy i => ?_⟩
  have hi : U.p y 0 - ξ i 0 ≠ 0 := Finset.prod_ne_zero_iff.mp (hg y hy) i (Finset.mem_univ i)
  exact Finset.sum_pos' (fun _ _ => by positivity)
    ⟨0, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr (by simpa using hi)) 2⟩

private lemma maxBeta_2 (l : ModelCondition) {X : Type} [TopologicalSpace X] {N r : ℕ} (V : SpaceMvPolynomialIsCoveringMapOnData X N)
    (hV : V.MvPolynomialEvalCondition) (ξ : Fin r → Space N) (hpos : ∀ x ∈ V.Ω, ∀ i, 0 < detIdentity (V.p x - ξ i)) :
    V.IsCoveringMapOnCondition (maxBeta ξ ∘ V.p) := by
  classical
  obtain ⟨aevalEqEvalEval, -, -, -, -, hValuationIdentity_21, hOfRealNorm, hPull_30, -⟩ := l.detIdentityZeroLeOne N X V hV
  have hsum : ∀ (s : Finset (Fin r)) (B : Fin r → X → ℝ), (∀ i, V.LinearIndependentCondition (B i)) → V.LinearIndependentCondition (∑ i ∈ s, B i) := by
    intro s B hB
    induction s using Finset.induction_on with
    | empty => simpa using hValuationIdentity_21
    | insert a s ha ih => rw [Finset.sum_insert ha]; exact hPull_30 _ _ (hB a) ih
  refine ⟨∑ i, fun x => Real.log (detIdentity (V.p x - ξ i)), ∑ _i : Fin r, V.α,
    hsum _ _ fun i => ?_, hsum _ _ fun _ => hOfRealNorm, ?_⟩
  · refine ⟨N, fun j x => V.p x j - ξ i j, fun j => ?_, fun x hx => ⟨hpos x hx i, rfl⟩⟩
    have h := aevalEqEvalEval (MvPolynomial.X j - MvPolynomial.C (ξ i j))
    simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C] at h
    exact h
  · funext x
    simp [maxBeta, SpaceMvPolynomialIsCoveringMapOnData.α, Finset.sum_apply, Finset.sum_sub_distrib]

private lemma algebraMapDistinct (l : ModelCondition) {X : Type} [TopologicalSpace X] {n r : ℕ} (U V : SpaceMvPolynomialIsCoveringMapOnData X (n + 1))
    (hU : U.IsConnectedCondition) (hUV : U.CoeffCondition_4 V 1) (ξ : Fin r → Space (n + 1))
    (hξ : ∀ i, MvPolynomial.eval (ξ i) U.Δ ≠ 0) (hpos : ∀ x ∈ V.Ω, ∀ i, 0 < detIdentity (U.p x - ξ i))
    (Λ : X → ℝ) (μ : ℕ) (hΛ : U.ContinuousOnClosedBallCondition Λ) (f : X → ℂ) (hf : f ∈ V.isBoundedAtImInftyGtModularForm (Λ + (μ : ℝ) • (maxBeta ξ ∘ U.p))) :
    ∃ g ∈ U.isBoundedAtImInftyGtModularForm Λ, EqOn g f V.Ω ∧ ∀ i, U.EvalCondition g (ξ i) μ := by
  obtain ⟨hPull_16, rEqZero, C, hC⟩ := hf
  set c0 : ℝ := ∑ j, Real.log (2 * (1 + detIdentity (ξ j))) with hc0
  obtain ⟨h, hh, hVh, -⟩ := hUV.2.2.1
  have hVU : V.Ω ⊆ U.Ω := fun x hx => by rw [hVh] at hx; exact hx.1
  set C' : ℝ := max C 0 with hC'
  have hMaxEqLeMaxRight_5 : 0 ≤ C' := le_max_right _ _
  have hbound : ∀ x ∈ V.Ω, ‖f x‖ ^ 2 ≤ C' * Real.exp (Λ x + μ * maxBeta ξ (U.p x)) := by
    intro x hx
    have hx' := hC x hx
    simp only [Pi.add_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul] at hx'
    exact hx'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hAevalEqPow : ∀ x ∈ V.Ω, maxBeta ξ (U.p x) ≤ c0 ∧
      ∀ i, maxBeta ξ (U.p x) ≤ Real.log (detIdentity (U.p x - ξ i)) + c0 :=
    fun x hx => maxBetaLeLog ξ (U.p x) (hpos x hx)
  have hfVImpl : f ∈ (V.pull id).isBoundedAtImInftyGtModularForm Λ := by
    refine ⟨hPull_16, rEqZero, C' * Real.exp (μ * c0), fun x hx => (hbound x hx).trans ?_⟩
    rw [mul_assoc, ← Real.exp_add]
    have h1 := mul_le_mul_of_nonneg_left (hAevalEqPow x hx).1 (Nat.cast_nonneg μ : (0 : ℝ) ≤ μ)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hMaxEqLeMaxRight_5
  obtain ⟨-, -, -, hcov⟩ := l.change (n + 1) X U V 1 hU hUV
  obtain ⟨-, -, -, -, hφ⟩ := hcov X id 1 (isEvenlyCoveredToIsEvenlyCovered U)
  have hCardLePow_2 : ContinuousOn Λ U.Ω := ((l.detIdentityZeroLeOne (n + 1) X U hU.1).2.2.2.2.2.2.2.2 Λ hΛ).1
  obtain ⟨-, fIdentity, -, -⟩ := hφ Λ hCardLePow_2
  obtain ⟨g, hg, hgf⟩ := fIdentity f hfVImpl
  have hg' : g ∈ U.isBoundedAtImInftyGtModularForm Λ := hg
  obtain ⟨hpc, -, -, -, -, hcont, hdenseImpl, -⟩ := l.fderivIdentity_2 (n + 1) X U hU.1
  have hgcImpl : ContinuousOn g U.Ω := hcont g hg'.1
  obtain ⟨x₀, hx₀⟩ := hUV.2.1
  rw [hVh] at hx₀
  have hclImpl : U.Ω ⊆ closure V.Ω := by
    rw [hVh]; exact (hdenseImpl hU.2.isPreconnected h hh.1 ⟨x₀, hx₀.1, hx₀.2⟩).1
  refine ⟨g, hg', hgf, fun i => ?_⟩
  obtain ⟨hContinuousAtEqCompContinuousOn, hLatticeIff⟩ := cBound_44 l U hU.1 hΛ (hξ i)
  obtain ⟨s, hs, hSummableIdentity_2⟩ := hLatticeIff.exists_mem
  obtain ⟨t, htsImpl, ht, hMemBallSelfIdentity⟩ := _root_.mem_nhds_iff.1 hs
  set D : ℝ := C' * (Real.exp hContinuousAtEqCompContinuousOn * (Real.exp (μ * c0) * ((n + 1 : ℕ) : ℝ) ^ μ)) with hD
  have hD0 : 0 ≤ D := by positivity
  have hSqrtEqBy_47 : ∀ x ∈ V.Ω, U.p x ∈ t → ‖g x‖ ≤ Real.sqrt D * ‖U.p x - ξ i‖ ^ μ := by
    intro x hx hptImpl
    have hPowEqPowLePowRight_25 : Λ x ≤ hContinuousAtEqCompContinuousOn := hSummableIdentity_2 (U.p x) (htsImpl hptImpl) x ⟨hVU hx, rfl⟩
    have hnpos := hpos x hx i
    have hPull_7 := (hAevalEqPow x hx).2 i
    have hsq : ‖g x‖ ^ 2 ≤ D * (‖U.p x - ξ i‖ ^ μ) ^ 2 := by
      rw [hgf hx]
      refine (hbound x hx).trans ?_
      have h2 := mul_le_mul_of_nonneg_left hPull_7 (Nat.cast_nonneg μ : (0 : ℝ) ≤ μ)
      have e1 : Real.exp (Λ x + μ * maxBeta ξ (U.p x)) ≤
          Real.exp hContinuousAtEqCompContinuousOn * (Real.exp (μ * c0) * detIdentity (U.p x - ξ i) ^ μ) := by
        calc Real.exp (Λ x + μ * maxBeta ξ (U.p x))
            ≤ Real.exp (hContinuousAtEqCompContinuousOn + (μ * c0 + μ * Real.log (detIdentity (U.p x - ξ i)))) :=
              Real.exp_le_exp.2 (by linarith)
          _ = Real.exp hContinuousAtEqCompContinuousOn * (Real.exp (μ * c0) * detIdentity (U.p x - ξ i) ^ μ) := by
              rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hnpos]
      have e2 : detIdentity (U.p x - ξ i) ^ μ ≤ ((n + 1 : ℕ) : ℝ) ^ μ * (‖U.p x - ξ i‖ ^ μ) ^ 2 := by
        calc detIdentity (U.p x - ξ i) ^ μ ≤ (((n + 1 : ℕ) : ℝ) * ‖U.p x - ξ i‖ ^ 2) ^ μ :=
              pow_le_pow_left₀ hnpos.le (detIdentityLeCard _) μ
          _ = ((n + 1 : ℕ) : ℝ) ^ μ * (‖U.p x - ξ i‖ ^ μ) ^ 2 := by ring
      calc C' * Real.exp (Λ x + μ * maxBeta ξ (U.p x))
          ≤ C' * (Real.exp hContinuousAtEqCompContinuousOn * (Real.exp (μ * c0) * detIdentity (U.p x - ξ i) ^ μ)) :=
            mul_le_mul_of_nonneg_left e1 hMaxEqLeMaxRight_5
        _ ≤ C' * (Real.exp hContinuousAtEqCompContinuousOn * (Real.exp (μ * c0) * (((n + 1 : ℕ) : ℝ) ^ μ * (‖U.p x - ξ i‖ ^ μ) ^ 2))) := by
            gcongr
        _ = D * (‖U.p x - ξ i‖ ^ μ) ^ 2 := by rw [hD]; ring
    calc ‖g x‖ = Real.sqrt (‖g x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (D * (‖U.p x - ξ i‖ ^ μ) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt D * ‖U.p x - ξ i‖ ^ μ := by
          rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hSqrtEqBy_48 : ∀ x ∈ U.Ω, U.p x ∈ t → ‖g x‖ ≤ Real.sqrt D * ‖U.p x - ξ i‖ ^ μ := by
    intro x hxU hptImpl
    have hNeInProof : (𝓝[V.Ω] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hclImpl hxU)
    have hle : 𝓝[V.Ω] x ≤ 𝓝[U.Ω] x := nhdsWithin_mono x hVU
    have hgt : Tendsto (fun y => ‖g y‖) (𝓝[V.Ω] x) (𝓝 ‖g x‖) :=
      ((hgcImpl x hxU).norm).tendsto.mono_left hle
    have hpt' : Tendsto (fun y => Real.sqrt D * ‖U.p y - ξ i‖ ^ μ) (𝓝[V.Ω] x)
        (𝓝 (Real.sqrt D * ‖U.p x - ξ i‖ ^ μ)) :=
      ((((hpc x hxU).sub continuousWithinAt_const).norm.pow μ).tendsto.mono_left hle).const_mul _
    have h1 : ∀ᶠ y in 𝓝[U.Ω] x, U.p y ∈ t := (hpc x hxU).eventually (ht.eventually_mem hptImpl)
    have logHeightLeFinrank : ∀ᶠ y in 𝓝[V.Ω] x, ‖g y‖ ≤ Real.sqrt D * ‖U.p y - ξ i‖ ^ μ := by
      filter_upwards [hle h1, self_mem_nhdsWithin] with y hy hyV
      exact hSqrtEqBy_47 y hyV hy
    exact le_of_tendsto_of_tendsto hgt hpt' logHeightLeFinrank
  refine ⟨Real.sqrt D, Filter.mem_of_superset (ht.mem_nhds hMemBallSelfIdentity) fun ζ hζ x hx => ?_⟩
  obtain ⟨hxU, hxp⟩ := hx
  have hPtsEqConnectedComponentInSubset : U.p x = ζ := hxp
  have := hSqrtEqBy_48 x hxU (by rw [hPtsEqConnectedComponentInSubset]; exact hζ)
  rwa [hPtsEqConnectedComponentInSubset] at this

private def restrictScalarsInProof_2 {Y : Type} (s : Set Y) : (Y → ℂ) →ₗ[ℂ] (Y → ℂ) where
  toFun f := s.indicator f
  map_add' f g := by
    ext x
    by_cases hx : x ∈ s <;> simp [hx]
  map_smul' c f := by
    ext x
    by_cases hx : x ∈ s <;> simp [hx]

private lemma metricEventuallyNhdsIffLt {N : ℕ} {ξ : Space N} {P : Space N → Prop} (h : ∀ᶠ ζ in 𝓝 ξ, P ζ) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ ζ, ‖ζ - ξ‖ < ρ → P ζ := by
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [Ioo_mem_nhdsGT hε] with ρ hρ ζ hζ
  exact hP (by rw [dist_eq_norm]; linarith [hρ.2])

private lemma mulLeNorm_3 {N r : ℕ} {ξ : Fin r → Space N} (hξ : Function.Injective ξ) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → 2 * ρ ≤ ‖ξ i - ξ j‖ := by
  refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall fun _ h => absurd hij h
  · have hpos : 0 < ‖ξ i - ξ j‖ / 2 := by
      have := norm_pos_iff.2 (sub_ne_zero.2 (hξ.ne hij))
      linarith
    filter_upwards [Ioo_mem_nhdsGT hpos] with ρ hρ _
    linarith [hρ.2]

private lemma maxBeta_3 (l : ModelCondition) {X : Type} [TopologicalSpace X] {N r : ℕ} (U V : SpaceMvPolynomialIsCoveringMapOnData X N)
    (hU : U.IsConnectedCondition) {J : X → ℂ} (hUV : U.CoeffCondition_4 V J) (ξ : Fin r → Space N)
    (hpos : ∀ x ∈ V.Ω, ∀ i, 0 < detIdentity (U.p x - ξ i)) : V.ContinuousOnClosedBallCondition (maxBeta ξ ∘ U.p) := by
  obtain ⟨aevalEqEvalEval, -, -, -, -, -, hα, -, -⟩ := l.detIdentityZeroLeOne N X U hU.1
  obtain ⟨-, hHVspanSizeDim, -, -⟩ := l.change N X U V J hU hUV
  have hmodImpl : ∀ f, U.MvPolynomialEvalCondition_3 f → V.MvPolynomialEvalCondition_3 f := hUV.2.2.2.1
  have hB : ∀ i, V.LinearIndependentCondition fun x => Real.log (detIdentity (U.p x - ξ i)) := by
    intro i
    refine ⟨N, fun j x => U.p x j - ξ i j, fun j => hmodImpl _ ?_, fun x hx => ⟨hpos x hx i, rfl⟩⟩
    have h := aevalEqEvalEval (MvPolynomial.X j - MvPolynomial.C (ξ i j))
    have heq : (fun x => MvPolynomial.eval (U.p x) (MvPolynomial.X j - MvPolynomial.C (ξ i j))) =
        fun x => U.p x j - ξ i j := by
      funext x
      simp
    rwa [heq] at h
  have hsum : maxBeta ξ ∘ U.p = ∑ i, ((fun x => Real.log (detIdentity (U.p x - ξ i))) - U.α) := by
    funext x
    simp [maxBeta, SpaceMvPolynomialIsCoveringMapOnData.α]
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ => Submodule.sub_mem _ (Submodule.subset_span (hB i))
    (Submodule.subset_span (hHVspanSizeDim _ hα))

private lemma indicatorMemPull (l : ModelCondition) {X : Type} [TopologicalSpace X] {n r : ℕ} (U V : SpaceMvPolynomialIsCoveringMapOnData X (n + 1))
    (hU : U.IsConnectedCondition) (hUV : U.CoeffCondition_4 V 1) (ξ : Fin r → Space (n + 1)) (injectiveInProof_272 : Function.Injective ξ)
    (hξ : ∀ i, MvPolynomial.eval (ξ i) U.Δ ≠ 0) (hpos : ∀ x ∈ V.Ω, ∀ i, 0 < detIdentity (U.p x - ξ i))
    {X' : Type} [TopologicalSpace X'] (π : X' → X) (d μ : ℕ) (L : X → ℝ) (hπ : U.ChartMvPolynomialChartAtSourceData π d)
    (hL : U.ContinuousOnClosedBallCondition L) (f : X' → ℂ) (hf : f ∈ (U.pull π).isBoundedAtImInftyGtModularForm (L ∘ π))
    (hvan : ∀ i, (U.pull π).EvalCondition f (ξ i) μ) :
    (π ⁻¹' V.Ω).indicator f ∈ (V.pull π).isBoundedAtImInftyGtModularForm ((L + (μ : ℝ) • (maxBeta ξ ∘ U.p)) ∘ π) := by
  obtain ⟨-, -, -, hcov⟩ := l.change (n + 1) X U V 1 hU hUV
  obtain ⟨-, reflInProof_11, -⟩ := hcov X' π d hπ
  obtain ⟨hMulEqAdd_5, -, -, -, -, hCover_19, -⟩ := l.cover (n + 1) X X' U π d hU.1 hπ
  have hVU : V.Ω ⊆ U.Ω := by
    obtain ⟨h, -, mvPowerSeriesPderiv, -⟩ := hUV.2.2.1
    rw [mvPowerSeriesPderiv]
    exact fun x hx => hx.1
  refine ⟨?_, ?_, ?_⟩
  · intro O σ hσ
    refine (reflInProof_11 f hf.1 O σ hσ).congr fun ζ hζ => ?_
    exact Set.indicator_of_mem (show σ ζ ∈ π ⁻¹' V.Ω from (hσ.2.2 ζ hζ).1) f
  · intro x hx
    exact Set.indicator_of_notMem hx _
  have hneg : (U.pull π).ContinuousOnClosedBallCondition (-(L ∘ π)) := Submodule.neg_mem _ (hCover_19 L hL)
  obtain ⟨C₁, hC₁⟩ := hf.2.2
  have valuationAlgebraMap_5 : ∀ i, ∃ c C : ℝ, ∀ᶠ ζ in 𝓝 (ξ i), ∀ x ∈ (U.pull π).detLogIff ζ,
      -L (π x) ≤ c ∧ ‖f x‖ ≤ C * ‖ζ - ξ i‖ ^ μ := by
    intro i
    obtain ⟨c, hc⟩ := cBound_44 l (U.pull π) hMulEqAdd_5 hneg (hξ i)
    obtain ⟨C, hC⟩ := hvan i
    exact ⟨c, C, (hc.and hC).mono fun ζ h x hx => ⟨h.1 x hx, h.2 x hx⟩⟩
  choose c C hcCImpl using valuationAlgebraMap_5
  obtain ⟨ρ, ⟨hsep, hball⟩, hρ⟩ := (((mulLeNorm_3 injectiveInProof_272).and
    (Filter.eventually_all.2 fun i => metricEventuallyNhdsIffLt (hcCImpl i))).and self_mem_nhdsWithin).exists
  obtain ⟨padicIntDistinct, algebraMapInProof_149, hW⟩ := normLeExp_39 ξ (show (0 : ℝ) < ρ from hρ)
  have hPowEqPowPos_37 : 0 < padicIntDistinct ^ μ := pow_pos algebraMapInProof_149 μ
  have htermImpl : ∀ i, 0 ≤ C i ^ 2 / padicIntDistinct ^ μ * Real.exp (c i) := fun i => by positivity
  have hA0Impl : 0 ≤ max C₁ 0 / padicIntDistinct ^ μ := by positivity
  refine ⟨max C₁ 0 / padicIntDistinct ^ μ + ∑ i, C i ^ 2 / padicIntDistinct ^ μ * Real.exp (c i), fun x hx => ?_⟩
  have hx' : π x ∈ V.Ω := hx
  rw [Set.indicator_of_mem (show x ∈ π ⁻¹' V.Ω from hx')]
  have hvImpl := hpos (π x) hx'
  have hxU : π x ∈ U.Ω := hVU hx'
  have hexpImpl : Real.exp (((L + (μ : ℝ) • (maxBeta ξ ∘ U.p)) ∘ π) x) =
      Real.exp (L (π x)) * Real.exp (maxBeta ξ (U.p (π x))) ^ μ := by
    simp only [Function.comp, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Real.exp_add, Real.exp_nat_mul]
  rw [hexpImpl]
  have hE : 0 ≤ Real.exp (L (π x)) * Real.exp (maxBeta ξ (U.p (π x))) ^ μ := by positivity
  by_cases hfarImpl : ∀ j, ρ ≤ ‖U.p (π x) - ξ j‖
  · have h1 := (hW (U.p (π x)) hvImpl).1 hfarImpl
    have h2 : padicIntDistinct ^ μ ≤ Real.exp (maxBeta ξ (U.p (π x))) ^ μ := pow_le_pow_left₀ algebraMapInProof_149.le h1 μ
    have h3 : ‖f x‖ ^ 2 ≤ C₁ * Real.exp (L (π x)) := hC₁ x hxU
    calc ‖f x‖ ^ 2 ≤ max C₁ 0 * Real.exp (L (π x)) :=
          h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      _ = max C₁ 0 / padicIntDistinct ^ μ * (padicIntDistinct ^ μ * Real.exp (L (π x))) := by field_simp
      _ ≤ max C₁ 0 / padicIntDistinct ^ μ * (Real.exp (L (π x)) * Real.exp (maxBeta ξ (U.p (π x))) ^ μ) := by
          rw [mul_comm (padicIntDistinct ^ μ)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le) hA0Impl
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => htermImpl i)) hE
  · push Not at hfarImpl
    obtain ⟨i, hi⟩ := hfarImpl
    have hValuationIdentityIdentity_8 : ∀ j, j ≠ i → ρ ≤ ‖U.p (π x) - ξ j‖ := by
      intro j hj
      have hs := hsep i j (Ne.symm hj)
      have htriImpl : ‖ξ i - ξ j‖ ≤ ‖U.p (π x) - ξ j‖ + ‖U.p (π x) - ξ i‖ := by
        calc ‖ξ i - ξ j‖ = ‖(U.p (π x) - ξ j) - (U.p (π x) - ξ i)‖ := by congr 1; abel
          _ ≤ _ := norm_sub_le _ _
      linarith
    have h1 := (hW (U.p (π x)) hvImpl).2 i hi hValuationIdentityIdentity_8
    obtain ⟨isIntegralInProof_182, hfi⟩ := hball i (U.p (π x)) hi x ⟨hxU, rfl⟩
    have ht : (‖U.p (π x) - ξ i‖ ^ 2) ^ μ ≤ Real.exp (maxBeta ξ (U.p (π x))) ^ μ / padicIntDistinct ^ μ := by
      rw [← div_pow]
      refine pow_le_pow_left₀ (sq_nonneg _) ?_ μ
      rw [le_div_iff₀ algebraMapInProof_149, mul_comm]
      exact h1
    have honeImpl : 1 ≤ Real.exp (c i) * Real.exp (L (π x)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    calc ‖f x‖ ^ 2 ≤ (C i * ‖U.p (π x) - ξ i‖ ^ μ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hfi 2
      _ = C i ^ 2 * (‖U.p (π x) - ξ i‖ ^ 2) ^ μ := by ring
      _ ≤ C i ^ 2 * (Real.exp (maxBeta ξ (U.p (π x))) ^ μ / padicIntDistinct ^ μ) := by gcongr
      _ = C i ^ 2 / padicIntDistinct ^ μ * 1 * Real.exp (maxBeta ξ (U.p (π x))) ^ μ := by ring
      _ ≤ C i ^ 2 / padicIntDistinct ^ μ * (Real.exp (c i) * Real.exp (L (π x))) *
          Real.exp (maxBeta ξ (U.p (π x))) ^ μ := by gcongr
      _ = C i ^ 2 / padicIntDistinct ^ μ * Real.exp (c i) *
          (Real.exp (L (π x)) * Real.exp (maxBeta ξ (U.p (π x))) ^ μ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((Finset.single_le_sum (fun j _ => htermImpl j)
          (Finset.mem_univ i)).trans (le_add_of_nonneg_left hA0Impl)) hE

private lemma dimBound_45 (l : ModelCondition) {X : Type} [TopologicalSpace X] {n r : ℕ} (U V : SpaceMvPolynomialIsCoveringMapOnData X (n + 1))
    (hU : U.IsConnectedCondition) (hUV : U.CoeffCondition_4 V 1) (ξ : Fin r → Space (n + 1)) (injectiveInProof_272 : Function.Injective ξ)
    (hξ : ∀ i, MvPolynomial.eval (ξ i) U.Δ ≠ 0) (hpos : ∀ x ∈ V.Ω, ∀ i, 0 < detIdentity (U.p x - ξ i))
    (X' : Type) [TopologicalSpace X'] (π : X' → X) (d μ : ℕ) (L : X → ℝ) (hπ : U.ChartMvPolynomialChartAtSourceData π d)
    (hL : U.ContinuousOnClosedBallCondition L) :
    dim ((U.pull π).isBoundedAtImInftyGtModularForm (L ∘ π)) ≤ dim ((V.pull π).isBoundedAtImInftyGtModularForm ((L + (μ : ℝ) • (maxBeta ξ ∘ U.p)) ∘ π)) +
      r * (d * U.asIdealEqP * (μ + n).choose (n + 1)) := by
  classical
  obtain ⟨hSubtypeMk, -, hSubmoduleIdentity_12, hcov⟩ := l.change (n + 1) X U V 1 hU hUV
  obtain ⟨hLinearMapEqBy, -, -, -, hφ⟩ := hcov X' π d hπ
  obtain ⟨hMulEqAdd_5, hCover_18, -, -, -, hCover_19, -⟩ := l.cover (n + 1) X X' U π d hU.1 hπ
  obtain ⟨hCover_22, -, -, -, -, hCover_21, -⟩ := l.cover (n + 1) X X' V π d hSubtypeMk.1 hLinearMapEqBy
  have hContinuousOnIdentity_3 : ContinuousOn L U.Ω := ((l.detIdentityZeroLeOne (n + 1) X U hU.1).2.2.2.2.2.2.2.2 L hL).1
  have tableInProof_19 : ContinuousOn (L ∘ π) (π ⁻¹' U.Ω) := hContinuousOnIdentity_3.comp hπ.1.continuousOn fun x hx => hx
  obtain ⟨-, fIdentity, -, hdim⟩ := hφ (L ∘ π) tableInProof_19
  let A := Submodule.span ℂ ((U.pull π).isBoundedAtImInftyGtModularForm (L ∘ π))
  have hMvPolynomialIdentity_6 : (A : Set (X' → ℂ)) = (U.pull π).isBoundedAtImInftyGtModularForm (L ∘ π) := (l.mass (n + 1) X' (U.pull π) hMulEqAdd_5).2.2.1 (L ∘ π)
  have : FiniteDimensional ℂ A := ((l.sliceInProof (n + 1) X' (U.pull π) hMulEqAdd_5).2 (L ∘ π) (hCover_19 L hL)).2.1
  have hAevalEqBy : ∀ f, f ∈ A ↔ f ∈ (U.pull π).isBoundedAtImInftyGtModularForm (L ∘ π) := fun f => by rw [← hMvPolynomialIdentity_6]; rfl
  let R : A →ₗ[ℂ] (X' → ℂ) := restrictScalarsInProof_2 (π ⁻¹' V.Ω) ∘ₗ A.subtype
  have hrange : Submodule.span ℂ ((V.pull π).isBoundedAtImInftyGtModularForm (L ∘ π)) ≤ LinearMap.range R := by
    rw [Submodule.span_le]
    intro f' hf'
    obtain ⟨g, hg, hgf⟩ := fIdentity f' hf'
    refine ⟨⟨g, (hAevalEqBy g).2 hg⟩, ?_⟩
    funext x
    show (π ⁻¹' V.Ω).indicator g x = f' x
    by_cases hx : x ∈ π ⁻¹' V.Ω
    · rw [Set.indicator_of_mem hx]
      exact hgf hx
    · rw [Set.indicator_of_notMem hx]
      exact (hf'.2.1 x hx).symm
  have hinj : Function.Injective R := by
    have h1 := LinearMap.finrank_range_add_finrank_ker R
    have h2 := Submodule.finrank_mono hrange
    have hd : Module.finrank ℂ (Submodule.span ℂ ((V.pull π).isBoundedAtImInftyGtModularForm (L ∘ π))) = Module.finrank ℂ A := hdim
    have h3 : Module.finrank ℂ (LinearMap.ker R) = 0 := by omega
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.finrank_eq_zero.1 h3
  have t2SpaceInProof_4 : ∀ f ∈ A, (U.pull π).OpensDifferentiableAtToMulData f := fun f hf => ((hAevalEqBy f).1 hf).1
  have matrixInProof_954 := fun i => l.matrixNeZero (n + 1) μ X' (U.pull π) A (ξ i) hMulEqAdd_5 (hξ i) t2SpaceInProof_4
  choose valuationEqMatrix hlj using matrixInProof_954
  let Φ := LinearMap.pi valuationEqMatrix
  let W := Submodule.span ℂ ((V.pull π).isBoundedAtImInftyGtModularForm ((L + (μ : ℝ) • (maxBeta ξ ∘ U.p)) ∘ π))
  have hχ := maxBeta_3 l U V hU hUV ξ hpos
  have : FiniteDimensional ℂ W := ((l.sliceInProof (n + 1) X' (V.pull π) hCover_22).2 _
    (hCover_21 _ (Submodule.add_mem _ (hSubmoduleIdentity_12 L hL) (Submodule.smul_mem _ _ hχ)))).2.1
  let T := R ∘ₗ (LinearMap.ker Φ).subtype
  have hT : Function.Injective T := hinj.comp Subtype.val_injective
  have hTSubsetIcc : LinearMap.range T ≤ W := by
    rintro _ ⟨k, rfl⟩
    refine Submodule.subset_span (indicatorMemPull l U V hU hUV ξ injectiveInProof_272 hξ hpos π d μ L hπ hL _
      ((hAevalEqBy _).1 k.1.2) fun i => hlj i k.1 ?_)
    have := congrFun (LinearMap.mem_ker.1 k.2) i
    simpa [Φ] using this
  have hK : Module.finrank ℂ (LinearMap.ker Φ) ≤ Module.finrank ℂ W := by
    rw [← LinearMap.finrank_range_of_inj hT]
    exact Submodule.finrank_mono hTSubsetIcc
  have hrk := LinearMap.finrank_range_add_finrank_ker Φ
  have hR : Module.finrank ℂ (LinearMap.range Φ) ≤
      r * ((U.pull π).asIdealEqP * (μ + (n + 1) - 1).choose (n + 1)) := by
    refine (Submodule.finrank_le _).trans ?_
    simp [Module.finrank_pi_fintype, Module.finrank_fintype_fun_eq_card]
  have hN : (U.pull π).asIdealEqP * (μ + (n + 1) - 1).choose (n + 1) = d * U.asIdealEqP * (μ + n).choose (n + 1) := by
    rw [hCover_18, show μ + (n + 1) - 1 = μ + n by omega]
  have hR' : Module.finrank ℂ (LinearMap.range Φ) ≤ r * (d * U.asIdealEqP * (μ + n).choose (n + 1)) :=
    hR.trans_eq (by rw [hN])
  show Module.finrank ℂ A ≤ Module.finrank ℂ W + _
  omega

theorem spaceInProof_4 : ModelConditionCondition_17 := by
  intro l n r X _ U ξ hU injectiveInProof_272 hξ
  obtain ⟨V, hUV, hp, hpos⟩ := pointEqGenus l U hU ξ
  have hV : V.MvPolynomialEvalCondition := hUV.1
  refine ⟨V, maxBeta ξ ∘ U.p, hUV, hp, ?_, ?_, ?_⟩
  · rw [← hp]
    exact maxBeta_2 l V hV ξ (by simpa [hp] using hpos)
  · intro Λ μ hΛ f hf
    exact algebraMapDistinct l U V hU hUV ξ hξ hpos Λ μ hΛ f hf
  · intro X' _ π d μ L hπ hL
    exact dimBound_45 l U V hU hUV ξ injectiveInProof_272 hξ hpos X' π d μ L hπ hL

end Arithmetic.MilnorWood.VolumePositivity
