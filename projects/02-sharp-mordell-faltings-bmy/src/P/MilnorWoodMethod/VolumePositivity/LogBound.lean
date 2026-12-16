import P.MilnorWoodMethod.VolumePositivity.DiamondLowerBound

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.VolumePositivity
open Hyperbolic (Space detIdentity)

private theorem ltOfLeOfLtUnfoldSubset {X : Type} [TopologicalSpace X] {n : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X n) {φ ψ : X → ℝ}
    (h : ∀ x, φ x ≤ ψ x) : U.countableLeIntermediateField φ ⊆ U.countableLeIntermediateField ψ := by
  rintro f ⟨hf, hz, hm⟩
  refine ⟨hf, hz, lt_of_le_of_lt ?_ hm⟩
  unfold SpaceMvPolynomialIsCoveringMapOnData.eNNRealLeMetric
  refine lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => ?_
  dsimp only
  gcongr
  exact h _

private lemma isEvenlyCoveredToIsEvenlyCovered {X : Type} [TopologicalSpace X] {N : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X N) : U.ChartMvPolynomialChartAtSourceData id 1 := by
  refine ⟨fun x _ => IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Unit)
    ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ, (Homeomorph.prodUnique _ Unit).symm,
      fun _ => rfl⟩, fun x _ => ?_⟩
  simp

private lemma detIdentityNonneg_3 {N : ℕ} (v : Space N) : 0 ≤ detIdentity v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma valueNonneg_56 {X : Type} {N : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X N) (x : X) : 0 ≤ U.α x :=
  Real.log_nonneg (le_add_of_nonneg_right (detIdentityNonneg_3 _))

private lemma dimBound_38 (l : ModelCondition) {X : Type} [TopologicalSpace X] {N : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X N) (hU : U.MvPolynomialEvalCondition)
    {φ ψ : X → ℝ} (hψ : U.ContinuousOnClosedBallCondition ψ) (h : ∀ x, φ x ≤ ψ x) : dim (U.countableLeIntermediateField φ) ≤ dim (U.countableLeIntermediateField ψ) := by
  have := ((l.sliceInProof _ X U hU).2 ψ hψ).1
  exact Submodule.finrank_mono (Submodule.span_mono (ltOfLeOfLtUnfoldSubset U h))

private lemma limsupNonneg_2 {u : ℝ → ℝ} (h : ∀ᶠ s in atTop, 0 ≤ u s) : 0 ≤ limsup u atTop := by
  rw [limsup_eq]
  refine Real.sInf_nonneg fun a ha => ?_
  have ha' : ∀ᶠ s in atTop, u s ≤ a := ha
  obtain ⟨s, hs1, hs2Impl⟩ := (h.and ha').exists
  linarith

private lemma atTopLeDim (l : ModelCondition) (diamondInProof_3 : TopologicalSpaceDimCondition_2) {X : Type} [TopologicalSpace X] {N : ℕ}
    (W : SpaceMvPolynomialIsCoveringMapOnData X N) (hW : W.IsConnectedCondition) {ψ P Q : X → ℝ} (hψ : W.ContinuousOnClosedBallCondition ψ) (hP : W.ContinuousOnClosedBallCondition P) (hQ : W.ContinuousOnClosedBallCondition Q)
    (hP0 : ∀ x, 0 ≤ P x) (hAevalGtElim : ∀ x, 0 ≤ Q x) {a b : ℝ} (hb : 0 < b) (ha : 0 ≤ a) {g : X → ℂ}
    (hg : g ∈ W.isBoundedAtImInftyGtModularForm (a • P - b • Q)) (hg0 : g ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > (0 : ℝ), ∀ᶠ s : ℝ in atTop, dim (W.countableLeIntermediateField (s • (ψ + ε • Q))) ≤ dim (W.countableLeIntermediateField (s • (ψ + δ • P))) := by
  set ε := δ * b / (2 * (a + 1)) with univErase_21
  have hε : 0 < ε := by positivity
  refine ⟨ε, hε, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * (a + 1) / δ)] with s hs
  have hsδ : 2 * (a + 1) ≤ s * δ := (div_le_iff₀ hδ).1 hs
  have hs0 : 0 ≤ s := by
    have : 0 ≤ 2 * (a + 1) / δ := by positivity
    linarith
  set m := ⌈s * ε / b⌉₊
  have ht0Impl : 0 ≤ s * ε / b := by positivity
  have hm1 : s * ε / b ≤ m := Nat.le_ceil _
  have hm2Impl : (m : ℝ) < s * ε / b + 1 := Nat.ceil_lt_add_one ht0Impl
  have hmb : s * ε ≤ m * b := by rwa [div_le_iff₀ hb] at hm1
  have ht : s * ε / b * (2 * (a + 1)) = s * δ := by
    rw [univErase_21]
    field_simp
  have charZeroSubEqZero : (m : ℝ) * a ≤ s * δ := by
    nlinarith [mul_le_mul_of_nonneg_right hm2Impl.le ha, mul_nonneg ht0Impl ha]
  have coefficientNormInProof : W.ContinuousOnClosedBallCondition (s • (ψ + ε • Q)) :=
    Submodule.smul_mem _ _ (Submodule.add_mem _ hψ (Submodule.smul_mem _ _ hQ))
  have hPowBound_72 : W.ContinuousOnClosedBallCondition (a • P - b • Q) := Submodule.sub_mem _ (Submodule.smul_mem _ _ hP) (Submodule.smul_mem _ _ hQ)
  have hT2Impl : W.ContinuousOnClosedBallCondition (s • (ψ + δ • P)) :=
    Submodule.smul_mem _ _ (Submodule.add_mem _ hψ (Submodule.smul_mem _ _ hP))
  have hmul := (diamondInProof_3 N X X W id 1 (s • (ψ + ε • Q)) (a • P - b • Q) g m hW (isEvenlyCoveredToIsEvenlyCovered W) coefficientNormInProof hPowBound_72 hg hg0).1
  refine hmul.trans (dimBound_38 l W hW.1 hT2Impl fun x => ?_)
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_right hmb (hAevalGtElim x), mul_le_mul_of_nonneg_right charZeroSubEqZero (hP0 x)]

private lemma integralIdentityBound_6 (l : ModelCondition) {X : Type} [TopologicalSpace X] {n : ℕ} (U V : SpaceMvPolynomialIsCoveringMapOnData X (n + 1))
    (hU : U.MvPolynomialEvalCondition) {φ : X → ℝ} (hφ : U.ContinuousOnClosedBallCondition φ)
    (h : ∀ δ > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ᶠ s : ℝ in atTop,
      dim (V.countableLeIntermediateField (s • (φ + ε • V.α))) ≤ dim (U.countableLeIntermediateField (s • (φ + δ • U.α)))) :
    V.integralIdentity φ ≤ U.integralIdentity φ := by
  have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, Set.mem_Ioi.2 one_pos⟩⟩
  unfold SpaceMvPolynomialIsCoveringMapOnData.integralIdentity
  refine le_ciInf fun δ => ?_
  obtain ⟨ε, hε, logHeightLeFinrank⟩ := h δ δ.2
  have hSubmoduleIdentity_79 : U.ContinuousOnClosedBallCondition U.α := Submodule.subset_span (l.detIdentityZeroLeOne _ X U hU).2.2.2.2.2.2.1
  have primeFactorsInProof_6 : U.ContinuousOnClosedBallCondition (φ + (δ : ℝ) • U.α) := Submodule.add_mem _ hφ (Submodule.smul_mem _ _ hSubmoduleIdentity_79)
  obtain ⟨C, hC⟩ := ((l.sliceInProof _ X U hU).2 _ primeFactorsInProof_6).2.2.2.2
  refine (ciInf_le ⟨0, ?_⟩ ⟨ε, hε⟩).trans ?_
  · rintro _ ⟨e, rfl⟩
    refine limsupNonneg_2 ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    exact div_nonneg (by positivity) (pow_nonneg hs.le _)
  · refine limsup_le_limsup ?_ ?_ ?_
    · filter_upwards [logHeightLeFinrank, eventually_gt_atTop 0] with s hs hs0
      have hd : (dim (V.countableLeIntermediateField (s • (φ + ε • V.α))) : ℝ) ≤ dim (U.countableLeIntermediateField (s • (φ + (δ : ℝ) • U.α))) := by
        exact_mod_cast hs
      gcongr
    · exact isCoboundedUnder_le_of_eventually_le atTop (x := 0)
        (by filter_upwards [eventually_gt_atTop 0] with s hs; exact div_nonneg (by positivity) (pow_nonneg hs.le _))
    · refine isBoundedUnder_of_eventually_le (a := (n + 1).factorial * C) ?_
      filter_upwards [eventually_ge_atTop 1] with s hs
      have hpos : (0 : ℝ) < s ^ (n + 1) := pow_pos (lt_of_lt_of_le one_pos hs) _
      rw [div_le_iff₀ hpos, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hC s hs) (by positivity)

private lemma evalLeMultiset (l : ModelCondition) {X : Type} [TopologicalSpace X] {N : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X N) (hU : U.MvPolynomialEvalCondition) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U.Ω,
      ‖MvPolynomial.eval (U.p x) U.Δ‖ ≤ C * (1 + detIdentity (U.p x)) ^ (U.Δ.totalDegree + 1) := by
  obtain ⟨-, a, C₀, hC₀⟩ := (l.detIdentityZeroLeOne N X U hU).1 U.Δ
  have hcomapImpl : (1 : ℝ) ≤ max 1 C₀ := le_max_left _ _
  refine ⟨max 1 C₀, zero_le_one.trans hcomapImpl, fun x hx => ?_⟩
  have hP : 1 ≤ 1 + detIdentity (U.p x) := le_add_of_nonneg_right (detIdentityNonneg_3 _)
  have hP0 : 0 ≤ 1 + detIdentity (U.p x) := zero_le_one.trans hP
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (zero_le_one.trans hcomapImpl) (pow_nonneg hP0 _))
    (Nat.succ_ne_zero a)).1 ?_
  calc ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (a + 1)
      = ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖MvPolynomial.eval (U.p x) U.Δ‖ := pow_succ _ _
    _ ≤ C₀ * (1 + detIdentity (U.p x)) ^ (a * (U.Δ.totalDegree + 1)) := hC₀ x hx
    _ ≤ max 1 C₀ ^ (a + 1) * (1 + detIdentity (U.p x)) ^ ((a + 1) * (U.Δ.totalDegree + 1)) :=
        mul_le_mul ((le_max_right _ _).trans (le_self_pow₀ hcomapImpl (Nat.succ_ne_zero a)))
          (pow_le_pow_right₀ hP (Nat.mul_le_mul_right _ (Nat.le_succ a))) (pow_nonneg hP0 _)
          (pow_nonneg (zero_le_one.trans hcomapImpl) _)
    _ = (max 1 C₀ * (1 + detIdentity (U.p x)) ^ (U.Δ.totalDegree + 1)) ^ (a + 1) := by
        rw [mul_pow, ← pow_mul, mul_comm (a + 1)]

private lemma mvPolynomialNonneg_4 (l : ModelCondition) {X : Type} [TopologicalSpace X] {N : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X N) (hU : U.MvPolynomialEvalCondition)
    {f : X → ℂ} (hf : U.MvPolynomialEvalCondition_3 f) : ∃ a : ℕ, ∀ A, a ≤ A → ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U.Ω,
      ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖f x‖ ≤ C * (1 + detIdentity (U.p x)) ^ (A * (U.Δ.totalDegree + 1)) := by
  obtain ⟨-, a, C, hC⟩ := hf
  obtain ⟨C₁, hTransLeIdentity, hC₁⟩ := evalLeMultiset l U hU
  refine ⟨a, fun A hA => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hA
  refine ⟨C₁ ^ k * max C 0, by positivity, fun x hx => ?_⟩
  have hP0 : 0 ≤ 1 + detIdentity (U.p x) := add_nonneg zero_le_one (detIdentityNonneg_3 _)
  calc ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (a + k) * ‖f x‖
      = ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ k * (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖f x‖) := by ring
    _ ≤ (C₁ * (1 + detIdentity (U.p x)) ^ (U.Δ.totalDegree + 1)) ^ k *
        (max C 0 * (1 + detIdentity (U.p x)) ^ (a * (U.Δ.totalDegree + 1))) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hC₁ x hx) k)
          ((hC x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hP0 _)))
          (by positivity) (by positivity)
    _ = C₁ ^ k * max C 0 * (1 + detIdentity (U.p x)) ^ ((a + k) * (U.Δ.totalDegree + 1)) := by
        rw [mul_pow, ← pow_mul, show (a + k) * (U.Δ.totalDegree + 1) =
          (U.Δ.totalDegree + 1) * k + a * (U.Δ.totalDegree + 1) by ring, pow_add]
        ring

private lemma subNeZero_16 (l : ModelCondition) {X : Type} [TopologicalSpace X] {n : ℕ} (U V : SpaceMvPolynomialIsCoveringMapOnData X n) (J : X → ℂ)
    (hU : U.MvPolynomialEvalCondition) (hUV : U.CoeffCondition_4 V J) :
    ∃ (N : ℕ) (g : X → ℂ), g ∈ V.isBoundedAtImInftyGtModularForm ((N : ℝ) • U.α - (1 : ℝ) • V.α) ∧ g ≠ 0 := by
  obtain ⟨-, ⟨x₀, hx₀⟩, ⟨h, hh, mvPowerSeriesPderiv, hpf⟩, hDim_23, -⟩ := hUV
  choose f hf hfe using hpf
  obtain ⟨a₀, ha₀⟩ := mvPolynomialNonneg_4 l U hU hh
  choose a ha using fun i => mvPolynomialNonneg_4 l U hU (hf i)
  set A := a₀ + ∑ i, a i
  obtain ⟨C₀, -, hC₀⟩ := ha₀ A (Nat.le_add_right _ _)
  choose C hC0Impl hC using fun i => ha i A
    ((Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)).trans (Nat.le_add_left _ _))
  set d := U.Δ.totalDegree + 1
  have hD : V.OpensDifferentiableAtToMulData fun x => MvPolynomial.eval (U.p x) U.Δ := (hDim_23 _ ((l.detIdentityZeroLeOne n X U hU).1 U.Δ)).1
  have hDistLeMul : V.OpensDifferentiableAtToMulData h := (hDim_23 h hh).1
  have hValueNeZero_42 : x₀ ∈ U.Ω ∧ h x₀ ≠ 0 := by rw [mvPowerSeriesPderiv] at hx₀; exact hx₀
  refine ⟨2 * (A * d), V.Ω.indicator fun x => MvPolynomial.eval (U.p x) U.Δ ^ A * h x, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro O σ hσ
    refine (((hD O σ hσ).pow A).mul (hDistLeMul O σ hσ)).congr fun ξ hξ => ?_
    simp [indicator_of_mem (hσ.2.2 ξ hξ).1]
  · exact fun x hx => indicator_of_notMem hx _
  · refine ⟨C₀ ^ 2 + ∑ i, C i ^ 2, fun x hx => ?_⟩
    have hxU : x ∈ U.Ω ∧ h x ≠ 0 := by rw [mvPowerSeriesPderiv] at hx; exact hx
    rw [indicator_of_mem hx]
    have hP : 0 < 1 + detIdentity (U.p x) := add_pos_of_pos_of_nonneg one_pos (detIdentityNonneg_3 _)
    have hQ : 0 < 1 + detIdentity (V.p x) := add_pos_of_pos_of_nonneg one_pos (detIdentityNonneg_3 _)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, one_mul, SpaceMvPolynomialIsCoveringMapOnData.α]
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log hP, Real.exp_log hQ, ← mul_div_assoc, le_div_iff₀ hQ]
    have e1 : ∀ i, (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖h x‖) ^ 2 * ‖V.p x i‖ ^ 2 =
        (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖f i x‖) ^ 2 := by
      intro i
      rw [← hfe i x hx, norm_mul]
      ring
    have b0Impl : (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖h x‖) ^ 2 ≤ (C₀ * (1 + detIdentity (U.p x)) ^ (A * d)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (hC₀ x hxU.1) 2
    have bi : ∀ i, (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖f i x‖) ^ 2 ≤
        (C i * (1 + detIdentity (U.p x)) ^ (A * d)) ^ 2 := fun i =>
      pow_le_pow_left₀ (by positivity) (hC i x hxU.1) 2
    calc ‖MvPolynomial.eval (U.p x) U.Δ ^ A * h x‖ ^ 2 * (1 + detIdentity (V.p x))
        = (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖h x‖) ^ 2 +
            ∑ i, (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖f i x‖) ^ 2 := by
          rw [mul_add, mul_one, norm_mul, norm_pow]
          unfold Hyperbolic.detIdentity
          rw [Finset.mul_sum]
          simp_rw [e1]
      _ ≤ (C₀ * (1 + detIdentity (U.p x)) ^ (A * d)) ^ 2 + ∑ i, (C i * (1 + detIdentity (U.p x)) ^ (A * d)) ^ 2 :=
          add_le_add b0Impl (Finset.sum_le_sum fun i _ => bi i)
      _ = (C₀ ^ 2 + ∑ i, C i ^ 2) * (1 + detIdentity (U.p x)) ^ (2 * (A * d)) := by
          rw [add_mul (C₀ ^ 2), Finset.sum_mul]
          simp_rw [mul_pow, ← pow_mul, mul_comm (A * d) 2]
  · intro h0
    have := congrFun h0 x₀
    rw [indicator_of_mem hx₀] at this
    exact mul_ne_zero (pow_ne_zero _ (hU.2.1 x₀ hValueNeZero_42.1)) hValueNeZero_42.2 this

theorem logBound_398 : ModelConditionCondition_28 := by
  intro l _ diamondInProof_3 _ diamondInProof n X _ U V J φ hU hUV hφ
  have hUs := hU.1
  have hclImpl := l.change (n + 1) X U V J hU hUV
  have hV : V.IsConnectedCondition := hclImpl.1
  have hSubmoduleIdentity_12 : ∀ ψ, U.ContinuousOnClosedBallCondition ψ → V.ContinuousOnClosedBallCondition ψ := hclImpl.2.2.1
  have hcov := hclImpl.2.2.2 X id 1 (isEvenlyCoveredToIsEvenlyCovered U)
  have logBound_229 := l.detIdentityZeroLeOne (n + 1) X U hUs
  have hAddIdentity_398 := l.detIdentityZeroLeOne (n + 1) X V hV.1
  have hSubmoduleIdentity_79 : U.ContinuousOnClosedBallCondition U.α := Submodule.subset_span logBound_229.2.2.2.2.2.2.1
  have hSubmoduleIdentity_22 : V.ContinuousOnClosedBallCondition V.α := Submodule.subset_span hAddIdentity_398.2.2.2.2.2.2.1
  have hcont : ∀ ψ, U.ContinuousOnClosedBallCondition ψ → ContinuousOn ψ U.Ω := fun ψ hψ => (logBound_229.2.2.2.2.2.2.2.2 ψ hψ).1
  have hdim : ∀ ψ, U.ContinuousOnClosedBallCondition ψ → dim (V.countableLeIntermediateField ψ) = dim (U.countableLeIntermediateField ψ) := fun ψ hψ =>
    (hcov.2.2.2.2 ψ (hcont ψ hψ)).2.2.1
  have hsU : ∀ s δ : ℝ, U.ContinuousOnClosedBallCondition (s • (φ + δ • U.α)) := fun s δ =>
    Submodule.smul_mem _ _ (Submodule.add_mem _ hφ (Submodule.smul_mem _ _ hSubmoduleIdentity_79))
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · obtain ⟨N, g, hg, hg0⟩ := subNeZero_16 l U V J hUs hUV
    refine integralIdentityBound_6 l U V hUs hφ fun δ hδ => ?_
    obtain ⟨ε, hε, logHeightLeFinrank⟩ := atTopLeDim l diamondInProof_3 V hV (hSubmoduleIdentity_12 φ hφ) (hSubmoduleIdentity_12 _ hSubmoduleIdentity_79) hSubmoduleIdentity_22 (valueNonneg_56 U)
      (valueNonneg_56 V) one_pos (Nat.cast_nonneg N) hg hg0 hδ
    exact ⟨ε, hε, logHeightLeFinrank.mono fun s hs => hs.trans (hdim _ (hsU s δ)).le⟩
  · obtain ⟨c, k, hk, g, hg, hg0⟩ := (diamondInProof n X V U.α hV (hSubmoduleIdentity_12 _ hSubmoduleIdentity_79)).2.2.2.2.2.2.2.2
    rw [smul_sub, smul_smul] at hg
    refine integralIdentityBound_6 l V U hV.1 (hSubmoduleIdentity_12 φ hφ) fun δ hδ => ?_
    obtain ⟨ε, hε, logHeightLeFinrank⟩ := atTopLeDim l diamondInProof_3 V hV (hSubmoduleIdentity_12 φ hφ) hSubmoduleIdentity_22 (hSubmoduleIdentity_12 _ hSubmoduleIdentity_79) (valueNonneg_56 V)
      (valueNonneg_56 U) (Nat.cast_pos.2 hk) (by positivity) hg hg0 hδ
    exact ⟨ε, hε, logHeightLeFinrank.mono fun s hs => (hdim _ (hsU s ε)).symm.le.trans hs⟩
  · obtain ⟨h, hh, mvPowerSeriesPderiv, -⟩ := hUV.2.2.1
    constructor
    · rintro ⟨k, hk, f, hf, rEqZero⟩
      have hSubmoduleIdentity_80 : U.ContinuousOnClosedBallCondition ((k : ℝ) • φ) := Submodule.smul_mem _ _ hφ
      obtain ⟨g, hg, hgf⟩ := (hcov.2.2.2.2 _ (hcont _ hSubmoduleIdentity_80)).2.1 f hf
      obtain ⟨x, hx⟩ := Function.ne_iff.1 rEqZero
      have hxV : x ∈ V.Ω := by
        by_contra hxV
        exact hx (hf.2.1 x hxV)
      refine ⟨k, hk, g, hg, fun hg0 => hx ?_⟩
      have := hgf hxV
      rw [hg0] at this
      exact this.symm
    · rintro ⟨k, hk, g, hg, hg0⟩
      have hsub : V.Ω ⊆ U.Ω := fun x hx => by
        rw [mvPowerSeriesPderiv] at hx
        exact hx.1
      have hgV : V.OpensDifferentiableAtToMulData g := hcov.2.1 g hg.1
      refine ⟨k, hk, V.Ω.indicator g, ⟨?_, fun x hx => indicator_of_notMem hx _, ?_⟩, ?_⟩
      · intro O σ hσ
        refine (hgV O σ hσ).congr fun ξ hξ => ?_
        simp [indicator_of_mem (hσ.2.2 ξ hξ).1]
      · obtain ⟨C, hC⟩ := hg.2.2
        exact ⟨C, fun x hx => by rw [indicator_of_mem hx]; exact hC x (hsub hx)⟩
      · obtain ⟨x₁, hx₁⟩ := Function.ne_iff.1 hg0
        have hHxUIdentity : x₁ ∈ U.Ω := by
          by_contra h'
          exact hx₁ (hg.2.1 x₁ h')
        have fderivIdentity_2 := l.fderivIdentity_2 (n + 1) X U hUs
        have hclo := (fderivIdentity_2.2.2.2.2.2.2.1 hU.2.isPreconnected g hg.1 ⟨x₁, hHxUIdentity, hx₁⟩).1
        obtain ⟨x₀, hx₀⟩ := hUV.2.1
        have hContDiffOnIdentity : ContinuousOn h U.Ω := fderivIdentity_2.2.2.2.2.2.1 h hh.1
        obtain ⟨t, ht, hteqImpl⟩ := continuousOn_iff'.1 hContDiffOnIdentity {0}ᶜ isOpen_compl_singleton
        have hValueNeZero_42 : x₀ ∈ U.Ω ∧ h x₀ ≠ 0 := by
          rw [mvPowerSeriesPderiv] at hx₀
          exact hx₀
        have hByIdentity_271 : x₀ ∈ t := by
          have : x₀ ∈ h ⁻¹' {0}ᶜ ∩ U.Ω := ⟨hValueNeZero_42.2, hValueNeZero_42.1⟩
          rw [hteqImpl] at this
          exact this.1
        obtain ⟨y, hytImpl, hyU, hy⟩ := mem_closure_iff.1 (hclo hValueNeZero_42.1) t ht hByIdentity_271
        have hyV : y ∈ V.Ω := by
          have : y ∈ t ∩ U.Ω := ⟨hytImpl, hyU⟩
          rw [← hteqImpl] at this
          rw [mvPowerSeriesPderiv]
          exact ⟨this.2, this.1⟩
        intro h0
        have := congrFun h0 y
        rw [indicator_of_mem hyV] at this
        exact hy this

end Arithmetic.MilnorWood.VolumePositivity
