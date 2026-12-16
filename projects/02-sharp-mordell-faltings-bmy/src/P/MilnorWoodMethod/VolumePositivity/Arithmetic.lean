import P.MilnorWoodMethod.VolumePositivity.DiamondLowerBound

noncomputable section

open Set Filter Topology
open scoped ENNReal

namespace Arithmetic.MilnorWood.VolumePositivity
open Hyperbolic (Space detIdentity)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

omit [TopologicalSpace X] in
private lemma valueNonneg_56 (U : SpaceMvPolynomialIsCoveringMapOnData X n) (x : X) : 0 ≤ U.α x := by
  unfold SpaceMvPolynomialIsCoveringMapOnData.α
  apply Real.log_nonneg
  have : 0 ≤ detIdentity (U.p x) := by simp only [Hyperbolic.detIdentity]; positivity
  linarith

private lemma ltOfLeOfLtUnfoldSubset_2 (U : SpaceMvPolynomialIsCoveringMapOnData X n) {φ ψ : X → ℝ} (h : ∀ x, φ x ≤ ψ x) : U.countableLeIntermediateField φ ⊆ U.countableLeIntermediateField ψ := by
  intro f hf
  obtain ⟨h₁, h₂, h₃⟩ := hf
  refine ⟨h₁, h₂, lt_of_le_of_lt (MeasureTheory.lintegral_mono fun ξ =>
    ENNReal.tsum_le_tsum fun x => ?_) h₃⟩
  simp only
  gcongr
  exact h x

private lemma maxExpSubset (U : SpaceMvPolynomialIsCoveringMapOnData X n) {φ ψ : X → ℝ} (h : ∀ x, φ x ≤ ψ x) : U.isBoundedAtImInftyGtModularForm φ ⊆ U.isBoundedAtImInftyGtModularForm ψ := by
  intro f hf
  obtain ⟨h₁, h₂, C, hC⟩ := hf
  refine ⟨h₁, h₂, max C 0, fun x hx => ?_⟩
  calc ‖f x‖ ^ 2 ≤ C * Real.exp (φ x) := hC x hx
    _ ≤ max C 0 * Real.exp (φ x) := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    _ ≤ max C 0 * Real.exp (ψ x) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (h x)) (le_max_right _ _)

omit [TopologicalSpace X] in
private lemma dimBound_51 {A B : Set (X → ℂ)} (h : A ⊆ B) (hB : Module.Finite ℂ (Submodule.span ℂ B)) :
    dim A ≤ dim B :=
  Submodule.finrank_mono (Submodule.span_mono h)

private lemma dimBound_47 (U : SpaceMvPolynomialIsCoveringMapOnData X n) (hU : U.MvPolynomialEvalCondition) {φ ψ : X → ℝ} (E : ℕ)
    (h : ∀ f ∈ U.countableLeIntermediateField φ, (fun x => MvPolynomial.eval (U.p x) U.Δ ^ E * f x) ∈ U.isBoundedAtImInftyGtModularForm ψ)
    (hfin : Module.Finite ℂ (Submodule.span ℂ (U.isBoundedAtImInftyGtModularForm ψ))) : dim (U.countableLeIntermediateField φ) ≤ dim (U.isBoundedAtImInftyGtModularForm ψ) := by
  set D : X → ℂ := fun x => MvPolynomial.eval (U.p x) U.Δ ^ E
  let M : (X → ℂ) →ₗ[ℂ] (X → ℂ) := LinearMap.mulLeft ℂ D
  have hM : ∀ f, M f = fun x => D x * f x := fun f => rfl
  have hmaps : ∀ f ∈ Submodule.span ℂ (U.countableLeIntermediateField φ), M f ∈ Submodule.span ℂ (U.isBoundedAtImInftyGtModularForm ψ) := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem g hg => exact Submodule.subset_span (by rw [hM]; exact h g hg)
    | zero => simp
    | add g g' _ _ hg hg' => rw [map_add]; exact Submodule.add_mem _ hg hg'
    | smul a g _ hg => rw [map_smul]; exact Submodule.smul_mem _ a hg
  have hzeroImpl : ∀ f ∈ Submodule.span ℂ (U.countableLeIntermediateField φ), ∀ x ∉ U.Ω, f x = 0 := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem g hg => exact hg.2.1
    | zero => simp
    | add g g' _ _ hg hg' => intro x hx; simp [hg x hx, hg' x hx]
    | smul a g _ hg => intro x hx; simp [hg x hx]
  let L : Submodule.span ℂ (U.countableLeIntermediateField φ) →ₗ[ℂ] Submodule.span ℂ (U.isBoundedAtImInftyGtModularForm ψ) :=
    LinearMap.codRestrict _ (M.domRestrict _) fun f => hmaps f.1 f.2
  have hL : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun f hf => ?_
    have hf' : M f.1 = 0 := congrArg Subtype.val hf
    ext x
    by_cases hx : x ∈ U.Ω
    · have hD : D x ≠ 0 := pow_ne_zero E (hU.2.1 x hx)
      have := congrFun hf' x
      rw [hM] at this
      simpa [hD] using this
    · simpa using hzeroImpl f.1 f.2 x hx
  exact LinearMap.finrank_le_finrank_of_injective hL

private lemma addGt_31 {U : SpaceMvPolynomialIsCoveringMapOnData X n} {φ ψ : X → ℝ} (hφ : U.ContinuousOnClosedBallCondition φ) (hψ : U.ContinuousOnClosedBallCondition ψ) :
    U.ContinuousOnClosedBallCondition (φ + ψ) :=
  Submodule.add_mem _ hφ hψ

private lemma submoduleSmulMem_2 {U : SpaceMvPolynomialIsCoveringMapOnData X n} (c : ℝ) {φ : X → ℝ} (hφ : U.ContinuousOnClosedBallCondition φ) : U.ContinuousOnClosedBallCondition (c • φ) :=
  Submodule.smul_mem _ c hφ

private lemma submoduleSubsetSpan_9 (hL : ModelCondition) {U : SpaceMvPolynomialIsCoveringMapOnData X n} (hU : U.MvPolynomialEvalCondition) : U.ContinuousOnClosedBallCondition U.α :=
  Submodule.subset_span (hL.detIdentityZeroLeOne n X U hU).2.2.2.2.2.2.1

private lemma isBoundedUnderLeAtTop (hL : ModelCondition) {U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)} (hU : U.MvPolynomialEvalCondition) {ψ : X → ℝ}
    (hψ : U.ContinuousOnClosedBallCondition ψ) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun s : ℝ => ((n + 1).factorial * dim (U.countableLeIntermediateField (s • ψ)) : ℝ) / s ^ (n + 1)) := by
  obtain ⟨C, hC⟩ := ((hL.sliceInProof (n + 1) X U hU).2 ψ hψ).2.2.2.2
  refine isBoundedUnder_of_eventually_le (a := (n + 1).factorial * C) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
  have hpos : 0 < s ^ (n + 1) := by positivity
  rw [div_le_iff₀ hpos, mul_assoc]
  gcongr
  exact hC s hs

private lemma factorialNonneg_2 {U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)} {ψ : X → ℝ} :
    ∀ᶠ s : ℝ in atTop, 0 ≤ ((n + 1).factorial * dim (U.countableLeIntermediateField (s • ψ)) : ℝ) / s ^ (n + 1) := by
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  positivity

private lemma cLeIntegralIdentity_2 (hL : ModelCondition) (hA : TopologicalSpaceIccCondition) {U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)} (hU : U.MvPolynomialEvalCondition) {φ χ : X → ℝ} {c : ℝ}
    (hφ : U.ContinuousOnClosedBallCondition φ) (hχ : U.ContinuousOnClosedBallCondition χ)
    (h : ∃ᶠ s : ℝ in atTop, c * s ^ (n + 1) ≤ (n + 1).factorial * dim (U.countableLeIntermediateField (s • φ + χ))) : c ≤ U.integralIdentity φ := by
  obtain ⟨c₀, hc₀⟩ := hA (n + 1) X U χ hU hχ
  have hα := submoduleSubsetSpan_9 hL hU
  unfold SpaceMvPolynomialIsCoveringMapOnData.integralIdentity
  refine le_ciInf fun ε => ?_
  have hε : (0 : ℝ) < ε := ε.2
  have hψ : U.ContinuousOnClosedBallCondition (φ + (ε : ℝ) • U.α) := addGt_31 hφ (submoduleSmulMem_2 _ hα)
  refine le_limsup_of_frequently_le ?_ (isBoundedUnderLeAtTop hL hU hψ)
  have logHeightLeFinrank : ∀ᶠ s : ℝ in atTop, 1 ≤ s ∧ (c₀ : ℝ) ≤ s * ε := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop ((c₀ : ℝ) / ε)] with s h₁ h₂
    exact ⟨h₁, (div_le_iff₀ hε).1 h₂⟩
  refine (h.and_eventually logHeightLeFinrank).mono fun s ⟨hs, h₁, h₂⟩ => ?_
  have hpos : 0 < s ^ (n + 1) := by positivity
  rw [le_div_iff₀ hpos]
  have d₁ := (hc₀ (s • φ) (submoduleSmulMem_2 s hφ) 1 ⟨by norm_num, le_rfl⟩).1
  rw [one_smul] at d₁
  have d₂ : dim (U.countableLeIntermediateField (s • φ + (c₀ : ℝ) • U.α)) ≤ dim (U.countableLeIntermediateField (s • (φ + (ε : ℝ) • U.α))) := by
    refine dimBound_51 (ltOfLeOfLtUnfoldSubset_2 U fun x => ?_)
      ((hL.sliceInProof (n + 1) X U hU).2 _ (submoduleSmulMem_2 s hψ)).1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := valueNonneg_56 U x
    nlinarith
  have d : (dim (U.countableLeIntermediateField (s • φ + χ)) : ℝ) ≤ dim (U.countableLeIntermediateField (s • (φ + (ε : ℝ) • U.α))) := by
    exact_mod_cast d₁.trans d₂
  calc c * s ^ (n + 1) ≤ _ := hs
    _ ≤ _ := by gcongr

private lemma powLeFactorial_11 (hL : ModelCondition) (hA : TopologicalSpaceIccCondition) {U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)} (hU : U.MvPolynomialEvalCondition) {φ : X → ℝ}
    {c : ℝ} (hφ : U.ContinuousOnClosedBallCondition φ) (hc : c < U.integralIdentity φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ k : ℕ in atTop, c * k ^ (n + 1) ≤ (n + 1).factorial * dim (U.isBoundedAtImInftyGtModularForm ((k : ℝ) • (φ + ε • U.α))) := by
  by_cases hc0 : c ≤ 0
  · refine Frequently.of_forall fun k => le_trans ?_ (by positivity)
    exact mul_nonpos_of_nonpos_of_nonneg hc0 (by positivity)
  replace hc0 : 0 < c := not_le.1 hc0
  have hα := submoduleSubsetSpan_9 hL hU
  have hψ : U.ContinuousOnClosedBallCondition (φ + (ε / 2) • U.α) := addGt_31 hφ (submoduleSmulMem_2 _ hα)
  have hvol : U.integralIdentity φ ≤ limsup (fun s : ℝ =>
      ((n + 1).factorial * dim (U.countableLeIntermediateField (s • (φ + (ε / 2) • U.α))) : ℝ) / s ^ (n + 1)) atTop := by
    unfold SpaceMvPolynomialIsCoveringMapOnData.integralIdentity
    refine ciInf_le ⟨0, fun y hy => ?_⟩ (⟨ε / 2, half_pos hε⟩ : Ioi (0 : ℝ))
    obtain ⟨δ, rfl⟩ := hy
    exact le_limsup_of_frequently_le factorialNonneg_2.frequently
      (isBoundedUnderLeAtTop hL hU (addGt_31 hφ (submoduleSmulMem_2 _ hα)))
  have hfr := frequently_lt_of_lt_limsup
    (isCoboundedUnder_le_of_eventually_le atTop factorialNonneg_2) (hc.trans_le hvol)
  obtain ⟨E, c₁, hP⟩ := hL.pointwise (n + 1) X U (Fin 2) ![φ, U.α] hU
    (by intro i; fin_cases i <;> simpa)
  obtain ⟨c₀, hc₀⟩ := hA (n + 1) X U φ hU hφ
  have hfin : ∀ w, U.ContinuousOnClosedBallCondition w → Module.Finite ℂ (Submodule.span ℂ (U.isBoundedAtImInftyGtModularForm w)) := fun w hw =>
    ((hL.sliceInProof (n + 1) X U hU).2 w hw).2.1
  rw [frequently_atTop]
  intro a
  obtain ⟨s, hs, hcs⟩ := frequently_atTop.1 hfr (max (a : ℝ) (max 1 (2 * (c₁ + c₀ + ε) / ε)))
  have hs₁ : 1 ≤ s := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hs)
  have hs₂ : 2 * (c₁ + c₀ + ε) / ε ≤ s := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hs)
  have hs₃ : (a : ℝ) ≤ s := le_trans (le_max_left _ _) hs
  have hs0 : 0 ≤ s := by linarith
  set k := ⌊s⌋₊ with hk
  have hk₁ : (k : ℝ) ≤ s := Nat.floor_le hs0
  have hk₂ : s < k + 1 := Nat.lt_floor_add_one s
  refine ⟨k, Nat.le_floor hs₃, ?_⟩
  have hpos : 0 < s ^ (n + 1) := by positivity
  rw [lt_div_iff₀ hpos] at hcs
  have hmem : s • (φ + (ε / 2) • U.α) ∈ Submodule.span ℝ (range ![φ, U.α]) := by
    refine Submodule.smul_mem _ s (Submodule.add_mem _ (Submodule.subset_span ⟨0, by simp⟩)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, by simp⟩)))
  have hψ₁ : U.ContinuousOnClosedBallCondition (s • (φ + (ε / 2) • U.α) + (c₁ : ℝ) • U.α) :=
    addGt_31 (submoduleSmulMem_2 s hψ) (submoduleSmulMem_2 _ hα)
  have d₁ : dim (U.countableLeIntermediateField (s • (φ + (ε / 2) • U.α))) ≤ dim (U.isBoundedAtImInftyGtModularForm (s • (φ + (ε / 2) • U.α) + (c₁ : ℝ) • U.α)) :=
    dimBound_47 U hU E (hP _ hmem) (hfin _ hψ₁)
  set φ'' : X → ℝ := (k : ℝ) • φ + (s * (ε / 2) + c₁) • U.α
  have hAddGtIdentity : U.ContinuousOnClosedBallCondition φ'' := addGt_31 (submoduleSmulMem_2 _ hφ) (submoduleSmulMem_2 _ hα)
  have ht : s - k ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have d₂ := (hc₀ φ'' hAddGtIdentity (s - k) ht).2
  have d₃ : dim (U.isBoundedAtImInftyGtModularForm (s • (φ + (ε / 2) • U.α) + (c₁ : ℝ) • U.α)) ≤ dim (U.isBoundedAtImInftyGtModularForm (φ'' + (s - k) • φ)) := by
    refine dimBound_51 (maxExpSubset U fun x => le_of_eq ?_)
      (hfin _ (addGt_31 hAddGtIdentity (submoduleSmulMem_2 _ hφ)))
    simp only [φ'', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have rationalInProof_4 : dim (U.isBoundedAtImInftyGtModularForm (φ'' + (c₀ : ℝ) • U.α)) ≤ dim (U.isBoundedAtImInftyGtModularForm ((k : ℝ) • (φ + ε • U.α))) := by
    refine dimBound_51 (maxExpSubset U fun x => ?_)
      (hfin _ (submoduleSmulMem_2 _ (addGt_31 hφ (submoduleSmulMem_2 _ hα))))
    simp only [φ'', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h0 := valueNonneg_56 U x
    have h1 : s * (ε / 2) + c₁ + c₀ ≤ k * ε := by
      have : 2 * (c₁ + c₀ + ε) ≤ s * ε := (div_le_iff₀ hε).1 hs₂
      nlinarith
    nlinarith
  have d : (dim (U.countableLeIntermediateField (s • (φ + (ε / 2) • U.α))) : ℝ) ≤ dim (U.isBoundedAtImInftyGtModularForm ((k : ℝ) • (φ + ε • U.α))) := by
    exact_mod_cast d₁.trans (d₃.trans (d₂.trans rationalInProof_4))
  have mulIdentity_8 : c * (k : ℝ) ^ (n + 1) ≤ c * s ^ (n + 1) := by
    gcongr
  calc c * (k : ℝ) ^ (n + 1) ≤ c * s ^ (n + 1) := mulIdentity_8
    _ ≤ _ := hcs.le
    _ ≤ _ := by gcongr

theorem arithmeticInProof_233 : ModelConditionCondition_29 := by
  intro hL hA n X _ U φ c hU hφ
  exact ⟨fun χ hχ h => cLeIntegralIdentity_2 hL hA hU hφ hχ h, fun hc ε hε => powLeFactorial_11 hL hA hU hφ hc hε⟩

end Arithmetic.MilnorWood.VolumePositivity
