import P.MilnorWoodMethod.GoodReductionHeights.Target
import P.MilnorWoodMethod.GoodReductionHeights.SystemValuation

noncomputable section

open Set Metric Filter Topology

namespace Arithmetic.MilnorWood.Cone
open CoversAndRothBounds
open Hyperbolic (Space)

variable {X : Type} {n : ℕ}

private lemma isomorphicGtPow (T : ValuationAlgebraMapNatTraceDualData X n) {φ φ' : X → ℝ} {l l' : Space n → ℂ} (e : ℤ) (h : T.IsomorphicImpl_2 φ l)
    (h' : T.IsomorphicImpl_2 φ' l') : T.IsomorphicImpl_2 (φ + (e : ℝ) • φ') fun ζ => l ζ * l' ζ ^ e := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨C', hC'⟩ := h'
  refine ⟨C + |(e : ℝ)| * C', fun ζ hζ => ?_⟩
  obtain ⟨hl, hb⟩ := hC ζ hζ
  obtain ⟨hl', hb'⟩ := hC' ζ hζ
  refine ⟨mul_ne_zero hl (zpow_ne_zero e hl'), ?_⟩
  have hn : ‖l ζ‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hl)
  have hn' : ‖l' ζ‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hl')
  have hpowImpl : (‖l' ζ‖ ^ e) ^ 2 = (‖l' ζ‖ ^ 2) ^ e := by
    rw [← zpow_natCast, ← zpow_natCast (‖l' ζ‖) 2, ← zpow_mul, ← zpow_mul, mul_comm]
  have differentiableOnEqExp : Real.log (‖l ζ * l' ζ ^ e‖ ^ 2) = Real.log (‖l ζ‖ ^ 2) + e * Real.log (‖l' ζ‖ ^ 2) := by
    rw [norm_mul, norm_zpow, mul_pow, hpowImpl, Real.log_mul hn (zpow_ne_zero e hn'), Real.log_zpow]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, differentiableOnEqExp]
  calc |φ (T.ι ζ) + e * φ' (T.ι ζ) - (Real.log (‖l ζ‖ ^ 2) + e * Real.log (‖l' ζ‖ ^ 2))|
      = |(φ (T.ι ζ) - Real.log (‖l ζ‖ ^ 2)) + e * (φ' (T.ι ζ) - Real.log (‖l' ζ‖ ^ 2))| := by ring_nf
    _ ≤ |φ (T.ι ζ) - Real.log (‖l ζ‖ ^ 2)| + |(e : ℝ)| * |φ' (T.ι ζ) - Real.log (‖l' ζ‖ ^ 2)| := by
      rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ C + |(e : ℝ)| * C' := by gcongr

private lemma differentiableOnConstOneNeZero (T : ValuationAlgebraMapNatTraceDualData X n) : T.CharZeroSchemeCondition 0 :=
  ⟨fun _ => 1, differentiableOn_const 1, 0, fun _ _ => ⟨one_ne_zero, by simp⟩⟩

private lemma hdHl (T : ValuationAlgebraMapNatTraceDualData X n) {φ φ' : X → ℝ} (e : ℤ) (h : T.CharZeroSchemeCondition φ)
    (h' : T.CharZeroSchemeCondition φ') : T.CharZeroSchemeCondition (φ + (e : ℝ) • φ') := by
  obtain ⟨l, hd, hl⟩ := h
  obtain ⟨l', hd', hl'⟩ := h'
  refine ⟨fun ζ => l ζ * l' ζ ^ e, hd.mul (hd'.zpow (Or.inl fun ζ hζ => ?_)), isomorphicGtPow T e hl hl'⟩
  obtain ⟨C, hC⟩ := hl'
  exact (hC ζ hζ).1

private lemma isCoveringMapOnUniv [TopologicalSpace X] (s : Set X) : IsCoveringMapOn (id : X → X) s := fun x _ => by
  have : Unique ((id : X → X) ⁻¹' {x}) := ⟨⟨⟨x, rfl⟩⟩, fun y => Subtype.ext y.2⟩
  exact ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ,
    (Homeomorph.setCongr preimage_univ).trans (Homeomorph.prodUnique _ _).symm, fun _ => rfl⟩

private lemma smulApplySmulEqMul_10 {U : SpaceMvPolynomialIsCoveringMapOnData X n} {φ φ' : X → ℝ} (h : U.Le φ φ') (k : ℕ) :
    U.Le ((k : ℝ) • φ) ((k : ℝ) • φ') := by
  obtain ⟨D, hD⟩ := h
  refine ⟨k * D, fun x hx => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  nlinarith [hD x hx, (k.cast_nonneg : (0 : ℝ) ≤ k)]

variable [TopologicalSpace X]

private lemma expMulNonnegIffOfPosRightSubset {U : SpaceMvPolynomialIsCoveringMapOnData X n} {φ φ' : X → ℝ} (h : U.Le φ φ') : U.isBoundedAtImInftyGtModularForm φ ⊆ U.isBoundedAtImInftyGtModularForm φ' := by
  obtain ⟨D, hD⟩ := h
  rintro f ⟨hf, hz, C, hC⟩
  refine ⟨hf, hz, C * Real.exp D, fun x hx => ?_⟩
  have hC0Impl : 0 ≤ C :=
    (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).1 ((by positivity : (0 : ℝ) ≤ ‖f x‖ ^ 2).trans (hC x hx))
  calc ‖f x‖ ^ 2 ≤ C * Real.exp (φ x) := hC x hx
    _ ≤ C * Real.exp (φ' x + D) := by gcongr; exact hD x hx
    _ = C * Real.exp D * Real.exp (φ' x) := by rw [Real.exp_add]; ring

private lemma effectiveForm_12 {U : SpaceMvPolynomialIsCoveringMapOnData X n} {φ φ' : X → ℝ} (h : U.Le φ φ') (hφ : U.EffectiveFormImpl φ) : U.EffectiveFormImpl φ' := by
  obtain ⟨k, hk, f, hf, rEqZero⟩ := hφ
  exact ⟨k, hk, f, expMulNonnegIffOfPosRightSubset (smulApplySmulEqMul_10 h k) hf, rEqZero⟩

private lemma hDFilterUpwards {U : SpaceMvPolynomialIsCoveringMapOnData X n} {φ φ' : X → ℝ} (h : U.Le φ φ') (h' : U.Le φ' φ) {σ : ℂ → X}
    {a : ℝ} (hσ : U.PowerSeriesCoeffCondition σ) (ho : LogCondition_2 σ φ' a) : LogCondition_2 σ φ a := by
  obtain ⟨D, hD⟩ := h
  obtain ⟨D', hD'⟩ := h'
  obtain ⟨c, hc⟩ := ho
  refine ⟨c + |D| + |D'|, ?_⟩
  filter_upwards [hc, hσ.1] with s hs hs'
  have h1 := hD _ hs'.2
  have h2 := hD' _ hs'.2
  rw [abs_le] at hs ⊢
  obtain ⟨hs1, hs2Impl⟩ := hs
  constructor <;> linarith [le_abs_self D, le_abs_self D', abs_nonneg D, abs_nonneg D']

private lemma arithmeticCone_2 {U : SpaceMvPolynomialIsCoveringMapOnData X n} {φ φ' : X → ℝ} (h : U.Le φ φ') (h' : U.Le φ' φ) {A : TowerConstantsImpl X}
    (hA : A.PlaceIsOfFinOrderCondition U φ) : A.PlaceIsOfFinOrderCondition U φ' :=
  fun σ a hσ ho => hA σ a hσ (hDFilterUpwards h h' hσ ho)

private lemma hlHC (common : TopologicalSpaceCoeffCondition) {U : SpaceMvPolynomialIsCoveringMapOnData X n} {φ φ' : X → ℝ} {N : ℕ} {T : Fin N → ValuationAlgebraMapNatTraceDualData X n}
    (hU : U.IsConnectedCondition) (hT : ElimCondition_2 U T) (hφ : ContinuousOn φ U.Ω) (hφ' : ContinuousOn φ' U.Ω)
    (h : ∀ γ, ∃ l, (T γ).IsomorphicImpl_2 φ l ∧ (T γ).IsomorphicImpl_2 φ' l) : U.Le φ φ' := by
  choose l hl hl' using h
  choose C hC using hl
  choose C' hC' using hl'
  set D := ∑ γ, (|C γ| + |C' γ|) with denInProof_12
  have nonnegativeLeMax : ∀ x ∈ U.Ω, (∀ γ, x ∈ (T γ).V.Ω) → φ x - φ' x ≤ D := by
    intro x hx hxV
    obtain ⟨γ, hball, hι⟩ := hT.2 x hx hxV
    have hdiscInProof_2 := hT.1 γ
    have hdom : (T γ).V.p x ∈ (T γ).mvPolynomialEqAdjoin :=
      ⟨ball_subset_ball (by linarith [hdiscInProof_2.2.1]) hball, hdiscInProof_2.1.1.2.1 x (hxV γ)⟩
    have h1 := (hC γ _ hdom).2
    have h2 := (hC' γ _ hdom).2
    rw [hι] at h1 h2
    have hγ : |C γ| + |C' γ| ≤ D :=
      Finset.single_le_sum (f := fun γ => |C γ| + |C' γ|) (fun _ _ => by positivity) (Finset.mem_univ γ)
    rw [abs_le] at h1 h2
    linarith [le_abs_self (C γ), le_abs_self (C' γ)]
  have hcov : U.ChartMvPolynomialChartAtSourceData (id : X → X) 1 := ⟨isCoveringMapOnUniv _, fun x _ => by simp⟩
  have hclos := (common n N X U (fun γ => (T γ).V) (fun γ => (T γ).J) hU fun γ => (hT.1 γ).1).2.2 X id 1 hcov
  refine ⟨D, fun x hx => ?_⟩
  have hx' : x ∈ closure {y ∈ U.Ω | ∀ γ, y ∈ (T γ).V.Ω} := hclos hx
  have hcont : ContinuousWithinAt (fun y => φ y - φ' y) {y ∈ U.Ω | ∀ γ, y ∈ (T γ).V.Ω} x :=
    ((hφ.sub hφ') x hx).mono fun y hy => hy.1
  have hsub : (fun y => φ y - φ' y) '' {y ∈ U.Ω | ∀ γ, y ∈ (T γ).V.Ω} ⊆ Iic D := by
    rintro _ ⟨y, hy, rfl⟩
    exact nonnegativeLeMax y hy.1 hy.2
  have hle : φ x - φ' x ∈ Iic D := closure_minimal hsub isClosed_Iic (hcont.mem_closure_image hx')
  simp only [mem_Iic] at hle
  linarith

theorem hlCommon : SubalgebraConditionCondition_16 := fun h _ _ _ _ _ _ =>
  ⟨fun T _ _ e hl hl' => isomorphicGtPow T e hl hl',
    fun T e => ⟨differentiableOnConstOneNeZero T, hdHl T e⟩,
    fun _ _ hU hT hφ hφ' hl => hlHC h.common hU hT hφ hφ' hl,
    fun hle => ⟨expMulNonnegIffOfPosRightSubset hle, effectiveForm_12 hle, fun hle' _ hA => arithmeticCone_2 hle hle' hA⟩⟩

end Arithmetic.MilnorWood.Cone
