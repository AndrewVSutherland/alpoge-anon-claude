import P.MilnorWoodMethod.VolumePositivity.DiamondLowerBound

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.VolumePositivity
open Hyperbolic (Space detIdentity)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private def hkjInProof (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (φ : X → ℝ) (ε : ℝ) : ℝ :=
  limsup (fun s : ℝ => ((n + 1).factorial * dim (U.countableLeIntermediateField (s • (φ + ε • U.α))) : ℝ) / s ^ (n + 1)) atTop

private lemma integralIdentityEqMatrix (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (φ : X → ℝ) : U.integralIdentity φ = ⨅ ε : Ioi (0 : ℝ), hkjInProof U φ ε := rfl

omit [TopologicalSpace X] in
private lemma valueNonneg_56 {m : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X m) (x : X) : 0 ≤ U.α x :=
  Real.log_nonneg (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity))

private lemma ltOfLeOfLtUnfoldSubset {m : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X m) {φ ψ : X → ℝ} (h : ∀ x, φ x ≤ ψ x) : U.countableLeIntermediateField φ ⊆ U.countableLeIntermediateField ψ := by
  rintro f ⟨hf, hz, hm⟩
  refine ⟨hf, hz, lt_of_le_of_lt (lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => ?_) hm⟩
  dsimp only
  gcongr
  exact h _

private lemma submoduleAddMem_2 (l : ModelCondition) {m : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X m) (hU : U.MvPolynomialEvalCondition) {φ : X → ℝ}
    (hφ : U.ContinuousOnClosedBallCondition φ) (c : ℝ) : U.ContinuousOnClosedBallCondition (φ + c • U.α) :=
  Submodule.add_mem _ hφ (Submodule.smul_mem _ _ (Submodule.subset_span (l.detIdentityZeroLeOne m X U hU).2.2.2.2.2.2.1))

private lemma dimBound_35 (l : ModelCondition) {m : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X m) (hU : U.MvPolynomialEvalCondition) {φ ψ : X → ℝ} (hψ : U.ContinuousOnClosedBallCondition ψ)
    (h : ∀ x, φ x ≤ ψ x) : dim (U.countableLeIntermediateField φ) ≤ dim (U.countableLeIntermediateField ψ) := by
  have := ((l.sliceInProof m X U hU).2 ψ hψ).1
  exact Submodule.finrank_mono (Submodule.span_mono (ltOfLeOfLtUnfoldSubset U h))

private lemma valueNonneg_106 (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (φ : X → ℝ) (ε : ℝ) : 0 ≤ hkjInProof U φ ε := by
  by_cases hb : IsBoundedUnder (· ≤ ·) atTop
      (fun s : ℝ => ((n + 1).factorial * dim (U.countableLeIntermediateField (s • (φ + ε • U.α))) : ℝ) / s ^ (n + 1))
  · refine le_limsup_of_frequently_le ?_ hb
    exact ((eventually_gt_atTop 0).mono fun s hs => by positivity).frequently
  · exact (Real.limsup_of_not_isBoundedUnder hb).ge

private lemma limsupLeLimsupFactorialLe (l : ModelCondition) (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (hU : U.MvPolynomialEvalCondition) {φ ψ : X → ℝ} (hψ : U.ContinuousOnClosedBallCondition ψ)
    (ε ε' : ℝ) (h : ∀ᶠ s : ℝ in atTop, dim (U.countableLeIntermediateField (s • (φ + ε • U.α))) ≤ dim (U.countableLeIntermediateField (s • (ψ + ε' • U.α)))) :
    hkjInProof U φ ε ≤ hkjInProof U ψ ε' := by
  obtain ⟨C, hC⟩ := ((l.sliceInProof _ X U hU).2 _ (submoduleAddMem_2 l U hU hψ ε')).2.2.2.2
  refine limsup_le_limsup ?_ ?_ ⟨(n + 1).factorial * C, ?_⟩
  · filter_upwards [h, eventually_gt_atTop 0] with s hs hs0
    gcongr
  · exact isCoboundedUnder_le_of_eventually_le atTop (x := 0)
      ((eventually_gt_atTop 0).mono fun s hs => by positivity)
  · rw [eventually_map]
    filter_upwards [eventually_ge_atTop 1] with s hs
    have hs0 : (0 : ℝ) < s ^ (n + 1) := by positivity
    rw [div_le_iff₀ hs0, mul_assoc]
    gcongr
    exact hC s hs

private lemma bddBelowGt (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (φ : X → ℝ) :
    BddBelow (range fun ε : Ioi (0 : ℝ) => hkjInProof U φ ε) :=
  ⟨0, by rintro _ ⟨ε, rfl⟩; exact valueNonneg_106 U φ ε⟩

private lemma integralIdentityBound_8 (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (φ : X → ℝ) {ε : ℝ} (hε : 0 < ε) : U.integralIdentity φ ≤ hkjInProof U φ ε :=
  ciInf_le (bddBelowGt U φ) ⟨ε, hε⟩

private lemma aLeIntegralIdentity (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (φ : X → ℝ) {a : ℝ} (h : ∀ ε > (0 : ℝ), a ≤ hkjInProof U φ ε) :
    a ≤ U.integralIdentity φ :=
  le_ciInf fun ε => h ε ε.2

private lemma atTopLeFactorial (l : ModelCondition) (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (hU : U.MvPolynomialEvalCondition) {ψ : X → ℝ}
    (hψ : U.ContinuousOnClosedBallCondition ψ) : ∃ B : ℝ, ∀ᶠ s : ℝ in atTop,
      0 ≤ ((n + 1).factorial * dim (U.countableLeIntermediateField (s • ψ)) : ℝ) / s ^ (n + 1) ∧
      ((n + 1).factorial * dim (U.countableLeIntermediateField (s • ψ)) : ℝ) / s ^ (n + 1) ≤ B := by
  obtain ⟨C, hC⟩ := ((l.sliceInProof _ X U hU).2 ψ hψ).2.2.2.2
  refine ⟨(n + 1).factorial * C, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with s hs
  have hs0 : 0 < s ^ (n + 1) := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hs0, mul_assoc]
  gcongr
  exact hC s hs

private lemma powIdentity_813 (l : ModelCondition) (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (hU : U.MvPolynomialEvalCondition) {φ : X → ℝ} (hφ : U.ContinuousOnClosedBallCondition φ) {c : ℝ}
    (hc : 0 < c) (ε : ℝ) : hkjInProof U (c • φ) ε = c ^ (n + 1) * hkjInProof U φ (ε / c) := by
  set f : ℝ → ℝ := fun s => ((n + 1).factorial * dim (U.countableLeIntermediateField (s • (φ + (ε / c) • U.α))) : ℝ) / s ^ (n + 1) with hf
  obtain ⟨B, hB⟩ := atTopLeFactorial l U hU (submoduleAddMem_2 l U hU hφ (ε / c))
  have hB' : ∀ᶠ s : ℝ in atTop, 0 ≤ f (c * s) ∧ f (c * s) ≤ B :=
    (tendsto_id.const_mul_atTop hc).eventually hB
  have cardInProof_126 : (0 : ℝ) < c ^ (n + 1) := by positivity
  have hcomp : hkjInProof U φ (ε / c) = limsup (fun s => f (c * s)) atTop := by
    change limsup f atTop = limsup (f ∘ (OrderIso.mulLeft₀ c hc)) atTop
    rw [Filter.limsup_comp, OrderIso.map_atTop]
  have hg : c ^ (n + 1) * limsup (fun s => f (c * s)) atTop =
      OrderIso.mulLeft₀ (c ^ (n + 1)) cardInProof_126 (limsup (fun s => f (c * s)) atTop) := rfl
  rw [hcomp, hg, OrderIso.limsup_apply _ (isBoundedUnder_of_eventually_le (hB'.mono fun s hs => hs.2))
    (isCoboundedUnder_le_of_eventually_le atTop (hB'.mono fun s hs => hs.1))
    (isBoundedUnder_of_eventually_le (a := c ^ (n + 1) * B) (hB'.mono fun s hs => by
      change c ^ (n + 1) * f (c * s) ≤ _
      exact mul_le_mul_of_nonneg_left hs.2 cardInProof_126.le))
    (isCoboundedUnder_le_of_eventually_le atTop (x := 0) (hB'.mono fun s hs => by
      change 0 ≤ c ^ (n + 1) * f (c * s)
      exact mul_nonneg cardInProof_126.le hs.1))]
  unfold hkjInProof
  refine limsup_congr ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  change _ = c ^ (n + 1) * f (c * s)
  have hfunImpl : s • (c • φ + ε • U.α) = (c * s) • (φ + (ε / c) • U.α) := by
    ext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
  rw [hf, hfunImpl]
  dsimp only
  rw [mul_pow]
  field_simp

private lemma integralIdentityIdentity_3 (l : ModelCondition) (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (hU : U.MvPolynomialEvalCondition) {φ : X → ℝ} (hφ : U.ContinuousOnClosedBallCondition φ) {c : ℝ}
    (hc : 0 < c) : U.integralIdentity (c • φ) = c ^ (n + 1) * U.integralIdentity φ := by
  let e : Ioi (0 : ℝ) ≃ Ioi (0 : ℝ) :=
    { toFun := fun ε => ⟨ε / c, div_pos ε.2 hc⟩
      invFun := fun ε => ⟨ε * c, mul_pos ε.2 hc⟩
      left_inv := fun ε => Subtype.ext (by simp [hc.ne'])
      right_inv := fun ε => Subtype.ext (by simp [hc.ne']) }
  rw [integralIdentityEqMatrix, integralIdentityEqMatrix, Real.mul_iInf_of_nonneg (by positivity),
    ← e.iInf_comp (g := fun ε : Ioi (0 : ℝ) => c ^ (n + 1) * hkjInProof U φ ε)]
  refine iInf_congr fun ε => ?_
  rw [powIdentity_813 l U hU hφ hc ε]
  rfl

private lemma tendstoGtIntegralIdentity_5 (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (φ : X → ℝ) :
    Tendsto (fun ε : ℝ => U.integralIdentity (φ + ε • U.α)) (𝓝[>] 0) (𝓝 (U.integralIdentity φ)) := by
  have hshift : ∀ ε δ : ℝ, hkjInProof U (φ + ε • U.α) δ = hkjInProof U φ (ε + δ) := fun ε δ => by
    simp only [hkjInProof, add_assoc, ← add_smul]
  have hle : ∀ ε > (0 : ℝ), U.integralIdentity φ ≤ U.integralIdentity (φ + ε • U.α) := fun ε hε =>
    aLeIntegralIdentity U _ fun δ hδ => (integralIdentityBound_8 U φ (add_pos hε hδ)).trans_eq (hshift ε δ).symm
  have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, Set.mem_Ioi.2 one_pos⟩⟩
  refine tendsto_order.2 ⟨fun a ha => eventually_nhdsWithin_of_forall fun ε hε => ha.trans_le (hle ε hε),
    fun b hb => ?_⟩
  rw [integralIdentityEqMatrix] at hb
  obtain ⟨⟨η, hη⟩, polynomialCondition_13⟩ := exists_lt_of_ciInf_lt hb
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < η from hη)] with ε hε
  calc U.integralIdentity (φ + ε • U.α) ≤ hkjInProof U (φ + ε • U.α) (η - ε) := integralIdentityBound_8 U _ (sub_pos.2 hε.2)
    _ = hkjInProof U φ η := by rw [hshift, add_sub_cancel]
    _ < b := polynomialCondition_13

private lemma isEvenlyCoveredToIsEvenlyCovered {m : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X m) : U.ChartMvPolynomialChartAtSourceData id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  exact IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Unit) ⟨inferInstance, univ, mem_univ x, isOpen_univ,
    isOpen_univ, (Homeomorph.prodUnique _ Unit).symm, fun _ => rfl⟩

private lemma dimBound_48 (l : ModelCondition) (logBound_15 : TopologicalSpaceIccCondition) (diamondInProof_3 : TopologicalSpaceDimCondition_2) (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1))
    (hU : U.IsConnectedCondition) {φ β : X → ℝ} (hφ : U.ContinuousOnClosedBallCondition φ) (hβ : U.ContinuousOnClosedBallCondition β) (effectiveForm_25 : U.EffectiveFormImpl β) {t : ℝ} (ht : 0 ≤ t)
    {ε ε' : ℝ} (hLtInProof_22 : ε < ε') : ∀ᶠ s : ℝ in atTop,
      dim (U.countableLeIntermediateField (s • (φ + ε • U.α))) ≤ dim (U.countableLeIntermediateField (s • ((φ + t • β) + ε' • U.α))) := by
  obtain ⟨k, hk, h, hh, hNeInProof⟩ := effectiveForm_25
  have hS := hU.1
  have hSubmoduleIdentity_15 : U.ContinuousOnClosedBallCondition ((k : ℝ) • β) := Submodule.smul_mem _ _ hβ
  obtain ⟨c₀, hc₀⟩ := logBound_15 (n + 1) X U ((k : ℝ) • β) hS hSubmoduleIdentity_15
  have hkInProof : (0 : ℝ) < k := by exact_mod_cast hk
  filter_upwards [eventually_ge_atTop (c₀ / (ε' - ε)), eventually_ge_atTop 0] with s hs hs0
  have hPolynomialIdentity_3 : (c₀ : ℝ) ≤ s * (ε' - ε) := (div_le_iff₀ (sub_pos.2 hLtInProof_22)).1 hs
  set ψ : X → ℝ := s • (φ + ε • U.α)
  have hψ : U.ContinuousOnClosedBallCondition ψ := Submodule.smul_mem _ _ (submoduleAddMem_2 l U hS hφ ε)
  set j : ℕ := ⌊s * t / k⌋₊
  have hst : 0 ≤ s * t / k := div_nonneg (mul_nonneg hs0 ht) hkInProof.le
  have hj1 : (j : ℝ) ≤ s * t / k := Nat.floor_le hst
  have hj2 : s * t / k < j + 1 := Nat.lt_floor_add_one _
  have h1 := (diamondInProof_3 (n + 1) X X U id 1 ψ ((k : ℝ) • β) h j hU (isEvenlyCoveredToIsEvenlyCovered U) hψ hSubmoduleIdentity_15 hh hNeInProof).1
  set b : X → ℝ := ψ + (s * t) • β
  have hb : U.ContinuousOnClosedBallCondition b := Submodule.add_mem _ hψ (Submodule.smul_mem _ _ hβ)
  have ht' : (j * k - s * t) / k ∈ Icc (-1 : ℝ) 1 := by
    rw [le_div_iff₀ hkInProof] at hj1
    rw [div_lt_iff₀ hkInProof] at hj2
    constructor
    · rw [le_div_iff₀ hkInProof]; nlinarith
    · rw [div_le_iff₀ hkInProof]; nlinarith
  have h2 := (hc₀ b hb _ ht').1
  have heq : b + ((j * k - s * t) / k) • ((k : ℝ) • β) = ψ + (j : ℝ) • ((k : ℝ) • β) := by
    ext x
    simp only [b, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  rw [heq] at h2
  have primeFactorsInProof_6 : U.ContinuousOnClosedBallCondition (s • ((φ + t • β) + ε' • U.α)) :=
    Submodule.smul_mem _ _ (submoduleAddMem_2 l U hS (Submodule.add_mem _ hφ (Submodule.smul_mem _ _ hβ)) ε')
  refine h1.trans (h2.trans (dimBound_35 l U hS primeFactorsInProof_6 fun x => ?_))
  have hα := valueNonneg_56 U x
  simp only [b, ψ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  nlinarith

private lemma integralIdentityBound_7 (l : ModelCondition) (logBound_15 : TopologicalSpaceIccCondition) (diamondInProof_3 : TopologicalSpaceDimCondition_2) (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1))
    (hU : U.IsConnectedCondition) {φ β : X → ℝ} (hφ : U.ContinuousOnClosedBallCondition φ) (hβ : U.ContinuousOnClosedBallCondition β) (effectiveForm_25 : U.EffectiveFormImpl β) {t : ℝ} (ht : 0 ≤ t) :
    U.integralIdentity φ ≤ U.integralIdentity (φ + t • β) := by
  refine aLeIntegralIdentity U _ fun η hη => (integralIdentityBound_8 U φ (half_pos hη)).trans ?_
  exact limsupLeLimsupFactorialLe l U hU.1 (Submodule.add_mem _ hφ (Submodule.smul_mem _ _ hβ)) _ _
    (dimBound_48 l logBound_15 diamondInProof_3 U hU hφ hβ effectiveForm_25 ht (half_lt_self hη))

private lemma indicatorInProof_10 {m : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X m) {f : X → ℂ} (hf : U.OpensDifferentiableAtToMulData f) : U.OpensDifferentiableAtToMulData (U.Ω.indicator f) := by
  intro O σ hσ
  refine (hf O σ hσ).congr fun ξ hξ => ?_
  simp only [Function.comp_apply, Set.indicator_of_mem (hσ.2.2 ξ hξ).1]

private lemma effectiveForm_21 {m : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X m) (hU : U.IsConnectedCondition) {B : X → ℝ} (hB : U.LinearIndependentCondition B) : U.EffectiveFormImpl B := by
  obtain ⟨r, W, hW, hpos⟩ := hB
  obtain ⟨x, hx⟩ := hU.2.nonempty
  obtain ⟨i, hi⟩ : ∃ i, W i x ≠ 0 := by
    by_contra! h
    have := (hpos x hx).1
    simp [sNeMass, detIdentity, h] at this
  refine ⟨1, one_pos, U.Ω.indicator (W i), ⟨indicatorInProof_10 U (hW i).1, fun y hy => Set.indicator_of_notMem hy _,
    1, fun y hy => ?_⟩, fun h0 => hi ?_⟩
  · rw [Set.indicator_of_mem hy, Nat.cast_one, one_smul, one_mul, (hpos y hy).2, Real.exp_log (hpos y hy).1]
    exact Finset.single_le_sum (f := fun j => ‖W j y‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  · simpa [Set.indicator_of_mem hx] using congrFun h0 x

private lemma effectiveForm_12 {m : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X m) (hU : U.IsConnectedCondition) {φ : X → ℝ} (h : U.Le 0 φ) : U.EffectiveFormImpl φ := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨x, hx⟩ := hU.2.nonempty
  refine ⟨1, one_pos, U.Ω.indicator 1, ⟨indicatorInProof_10 U fun O σ _ => differentiableOn_const 1,
    fun y hy => Set.indicator_of_notMem hy _, Real.exp C, fun y hy => ?_⟩, fun h0 => ?_⟩
  · rw [Set.indicator_of_mem hy, Nat.cast_one, one_smul, Pi.one_apply, norm_one, one_pow, ← Real.exp_add]
    exact Real.one_le_exp (by have := hC y hy; simp only [Pi.zero_apply] at this; linarith)
  · simpa [Set.indicator_of_mem hx] using congrFun h0 x

omit [TopologicalSpace X] in
private lemma fNeZero_8 {A : Set (X → ℂ)} (h : dim A ≠ 0) : ∃ f ∈ A, f ≠ 0 := by
  by_contra! h'
  exact h (by rw [dim, Submodule.span_eq_bot.2 h', finrank_bot])

private lemma effectiveForm_23 (diamondInProof_5 : TopologicalSpaceAtTopCondition) (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (hU : U.MvPolynomialEvalCondition) {φ : X → ℝ}
    (hφ : U.ContinuousOnClosedBallCondition φ) (hvImpl : 0 < U.integralIdentity φ) {ε : ℝ} (hε : 0 < ε) : U.EffectiveFormImpl (φ + ε • U.α) := by
  obtain ⟨k, hk, hk1Impl⟩ := (((diamondInProof_5 n X U φ (U.integralIdentity φ / 2) hU hφ).2 (half_lt_self hvImpl) ε hε).and_eventually
    (eventually_ge_atTop 1)).exists
  obtain ⟨f, hf, rEqZero⟩ := fNeZero_8 fun h0 => by
    rw [h0] at hk
    have : 0 < U.integralIdentity φ / 2 * (k : ℝ) ^ (n + 1) := mul_pos (half_pos hvImpl) (pow_pos (by exact_mod_cast hk1Impl) _)
    simp at hk
    linarith
  exact ⟨k, hk1Impl, f, hf, rEqZero⟩

private lemma effectiveForm_24 (l : ModelCondition) (logBound_15 : TopologicalSpaceIccCondition) {m : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X m) (hU : U.MvPolynomialEvalCondition) {φ : X → ℝ}
    (hφ : U.ContinuousOnClosedBallCondition φ) {c : ℝ} (hc : 0 < c) (he : U.EffectiveFormImpl φ) {ε : ℝ} (hε : 0 < ε) : U.EffectiveFormImpl (c • φ + ε • U.α) := by
  obtain ⟨k, hk, h, ⟨t2SpaceInProof_4, hz, C, hC⟩, h0⟩ := he
  have hα : U.ContinuousOnClosedBallCondition U.α := Submodule.subset_span (l.detIdentityZeroLeOne m X U hU).2.2.2.2.2.2.1
  have hχ : U.ContinuousOnClosedBallCondition ((k : ℝ) • φ) := Submodule.smul_mem _ _ hφ
  obtain ⟨c₀, hc₀⟩ := logBound_15 m X U ((k : ℝ) • φ) hU hχ
  set k' : ℕ := ⌈(c₀ : ℝ) / ε⌉₊ + 1 with hk'
  set j : ℕ := ⌊(k' : ℝ) * c / k⌋₊
  have hValueEqZero_15 : (0 : ℝ) < k := by exact_mod_cast hk
  have hMulEqBy_269 : (c₀ : ℝ) ≤ k' * ε := by
    rw [← div_le_iff₀ hε, hk']
    push_cast
    linarith [Nat.le_ceil ((c₀ : ℝ) / ε)]
  have hj₁ : (j : ℝ) ≤ k' * c / k := Nat.floor_le (by positivity)
  have hj₂ : (k' : ℝ) * c / k < j + 1 := Nat.lt_floor_add_one _
  set t : ℝ := (j + 1) - k' * c / k
  have ht : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  set ψ : X → ℝ := (k' : ℝ) • (c • φ + ε • U.α) - (c₀ : ℝ) • U.α
  have hψ : U.ContinuousOnClosedBallCondition ψ := Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ hφ) (Submodule.smul_mem _ _ hα))) (Submodule.smul_mem _ _ hα)
  have hAddEqSubmodule : U.ContinuousOnClosedBallCondition (ψ + t • (k : ℝ) • φ) := Submodule.add_mem _ hψ (Submodule.smul_mem _ _ hχ)
  have hvalImpl : ∀ y, (ψ + t • (k : ℝ) • φ) y = ((j + 1) * k) * φ y + (k' * ε - c₀) * U.α y := fun y => by
    simp only [ψ, t, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hg : (fun y => h y ^ (j + 1)) ∈ U.isBoundedAtImInftyGtModularForm (ψ + t • (k : ℝ) • φ) := by
    refine ⟨fun O σ hσ => (t2SpaceInProof_4 O σ hσ).pow (j + 1), fun y hy => by simp [hz y hy], max C 0 ^ (j + 1),
      fun y hy => ?_⟩
    have h1 : ‖h y‖ ^ 2 ≤ max C 0 * Real.exp (k * φ y) :=
      (hC y hy).trans (by simp only [Pi.smul_apply, smul_eq_mul]; gcongr; exact le_max_left _ _)
    rw [hvalImpl, norm_pow, ← pow_mul, mul_comm (j + 1) 2, pow_mul]
    calc (‖h y‖ ^ 2) ^ (j + 1) ≤ (max C 0 * Real.exp (k * φ y)) ^ (j + 1) := by gcongr
      _ = max C 0 ^ (j + 1) * Real.exp ((j + 1) * k * φ y) := by
        rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
      _ ≤ _ := by
        gcongr
        have := valueNonneg_56 U y
        nlinarith
  have hfin := ((l.sliceInProof m X U hU).2 _ hAddEqSubmodule).2.1
  have hpos : 0 < dim (U.isBoundedAtImInftyGtModularForm (ψ + t • (k : ℝ) • φ)) := Module.finrank_pos_iff_exists_ne_zero.2
    ⟨⟨_, Submodule.subset_span hg⟩, fun h' => h0 (funext fun y => by
      have := congrFun (congrArg Subtype.val h') y
      simpa using this)⟩
  obtain ⟨f, hf, rEqZero⟩ := fNeZero_8
    (((hc₀ ψ hψ t ht).2.trans_lt' hpos).ne' : dim (U.isBoundedAtImInftyGtModularForm (ψ + (c₀ : ℝ) • U.α)) ≠ 0)
  refine ⟨k', Nat.succ_pos _, f, ?_, rEqZero⟩
  simpa [ψ] using hf

private lemma effectiveForm_13 (l : ModelCondition) {m : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X m) (hU : U.IsConnectedCondition) {φ : X → ℝ} (hφ : U.ContinuousOnClosedBallCondition φ) :
    ∃ c : ℕ, U.EffectiveFormImpl ((c : ℝ) • U.α - φ) := by
  have hmodImpl := l.detIdentityZeroLeOne m X U hU.1
  obtain ⟨a, C, hC⟩ := (hmodImpl.2.2.2.2.2.2.2.2 φ hφ).2
  obtain ⟨x, hx⟩ := hU.2.nonempty
  have hΔ : ∀ y ∈ U.Ω, 0 < ‖MvPolynomial.eval (U.p y) U.Δ‖ := fun y hy => norm_pos_iff.2 (hU.1.2.1 y hy)
  have t2SpaceInProof_4 : U.OpensDifferentiableAtToMulData fun y => MvPolynomial.eval (U.p y) U.Δ ^ a := fun O σ hσ => ((hmodImpl.1 U.Δ).1 O σ hσ).pow a
  refine ⟨a * (U.Δ.totalDegree + 1), 2, two_pos, U.Ω.indicator fun y => MvPolynomial.eval (U.p y) U.Δ ^ a,
    ⟨indicatorInProof_10 U t2SpaceInProof_4, fun y hy => Set.indicator_of_notMem hy _, Real.exp (2 * C), fun y hy => ?_⟩, fun h0 => ?_⟩
  · have hle := hC y hy
    rw [Set.indicator_of_mem hy, norm_pow, ← pow_mul, ← Real.exp_add,
      ← Real.exp_log (pow_pos (hΔ y hy) (a * 2)), Real.log_pow]
    refine Real.exp_le_exp.2 ?_
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hle ⊢
    push_cast at hle ⊢
    nlinarith
  · have := congrFun h0 x
    simp only [Set.indicator_of_mem hx, Pi.zero_apply] at this
    exact hU.1.2.1 x hx (pow_eq_zero_iff'.1 this).1

theorem logBoundValueNonneg : ModelConditionCondition_45 := by
  intro l logBound_15 diamondInProof_3 diamondInProof_5 n X _ U φ hU hφ
  exact ⟨aLeIntegralIdentity U φ fun ε hε => valueNonneg_106 U φ ε, fun c hc => integralIdentityIdentity_3 l U hU.1 hφ hc,
    tendstoGtIntegralIdentity_5 U φ, fun β hβ effectiveForm_25 t ht => integralIdentityBound_7 l logBound_15 diamondInProof_3 U hU hφ hβ effectiveForm_25 ht,
    fun B hB => effectiveForm_21 U hU hB, effectiveForm_12 U hU, fun hvImpl ε hε => effectiveForm_23 diamondInProof_5 U hU.1 hφ hvImpl hε,
    fun c hc he ε hε => effectiveForm_24 l logBound_15 U hU.1 hφ hc he hε, effectiveForm_13 l U hU hφ⟩

end Arithmetic.MilnorWood.VolumePositivity
