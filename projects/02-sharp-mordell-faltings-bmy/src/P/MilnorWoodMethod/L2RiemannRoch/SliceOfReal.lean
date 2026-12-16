import P.MilnorWoodMethod.L2RiemannRoch.SaturationPointCount

noncomputable section

namespace Arithmetic.MilnorWood.CountImpl

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic (Space detIdentity)


namespace satDiv

variable {X : Type} {n : ℕ}

theorem detIdentityNonneg {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ detIdentity v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem normLeDetIdentity_14 {ι : Type} [Fintype ι] (v : ι → ℂ) (i : ι) : ‖v i‖ ^ 2 ≤ detIdentity v :=
  Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem arithmeticOrder_3 [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) {f g : X → ℂ}
    (hfg : ∀ x ∈ U.Ω, f x = g x) (hf : U.OpensDifferentiableAtToMulData f) :
    U.OpensDifferentiableAtToMulData g := by
  intro O σ hσ
  refine (hf O σ hσ).congr ?_
  intro ξ hξ
  exact (hfg _ (hσ.2.2 ξ hξ).1).symm

theorem hfMulApply [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) {f g : X → ℂ} (hf : U.OpensDifferentiableAtToMulData f)
    (hg : U.OpensDifferentiableAtToMulData g) : U.OpensDifferentiableAtToMulData (f * g) :=
  fun O σ hσ => (hf O σ hσ).mul (hg O σ hσ)

theorem cGt_3 [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) (c : ℂ) : U.OpensDifferentiableAtToMulData fun _ => c :=
  fun _ _ _ => differentiableOn_const c

def submoduleInProof_517 [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) : Submodule ℂ (X → ℂ) where
  carrier := {f | U.OpensDifferentiableAtToMulData f ∧ ∀ x ∉ U.Ω, f x = 0}
  add_mem' := fun {f g} hf hg =>
    ⟨fun O σ hσ => (hf.1 O σ hσ).add (hg.1 O σ hσ), fun x hx => by
      simp [hf.2 x hx, hg.2 x hx]⟩
  zero_mem' := ⟨fun _ _ _ => differentiableOn_const 0, fun _ _ => rfl⟩
  smul_mem' := fun c {f} hf =>
    ⟨fun O σ hσ => (hf.1 O σ hσ).const_smul c, fun x hx => by simp [hf.2 x hx]⟩

theorem ordIdentity (U : SpaceMvPolynomialIsCoveringMapOnData X n) {g g' : X → ℝ≥0∞} (h : ∀ x ∈ U.Ω, g x = g' x) :
    U.eNNRealLeMetric g = U.eNNRealLeMetric g' := by
  unfold SpaceMvPolynomialIsCoveringMapOnData.eNNRealLeMetric
  congr 1
  funext ξ
  exact tsum_congr fun x => h x x.2.1

theorem sumLeSumOfSubsetOfNonnegLogNonnegLe (U : SpaceMvPolynomialIsCoveringMapOnData X n) {g g' : X → ℝ≥0∞} (h : ∀ x ∈ U.Ω, g x ≤ g' x) :
    U.eNNRealLeMetric g ≤ U.eNNRealLeMetric g' :=
  lintegral_mono fun _ => ENNReal.tsum_le_tsum fun x => h x x.2.1

theorem mulIdentity_92 (U : SpaceMvPolynomialIsCoveringMapOnData X n) (c : ℝ≥0∞) (hc : c ≠ ⊤) (g : X → ℝ≥0∞) :
    U.eNNRealLeMetric (fun x => c * g x) = c * U.eNNRealLeMetric g := by
  unfold SpaceMvPolynomialIsCoveringMapOnData.eNNRealLeMetric
  simp_rw [ENNReal.tsum_mul_left]
  exact lintegral_const_mul' c _ hc

theorem memOfPredEqOrdIdentityEq [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) {w w' : X → ℝ≥0∞}
    (h : ∀ x ∈ U.Ω, w x = w' x) :
    U.specialisesLeLogHeight w = U.specialisesLeLogHeight w' := by
  ext f
  simp only [SpaceMvPolynomialIsCoveringMapOnData.specialisesLeLogHeight, Set.mem_ofPred_eq]
  rw [ordIdentity U (g' := fun x => ‖f x‖ₑ ^ 2 * w' x) (fun x hx => by rw [h x hx])]

theorem eNNRealIdentity_8 (z : ℂ) (t : ℝ) :
    ‖z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp t) = ENNReal.ofReal (‖z‖ ^ 2 * Real.exp t) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem charpolyIdentityEqENNReal {ι : Type} [Fintype ι] (V : SpaceMvPolynomialIsCoveringMapOnData X n) (W : ι → X → ℂ) (B : X → ℝ)
    (k : ℕ) (x : X)    (hpos : 0 < sNeMass W x) (hB : B x = Real.log (sNeMass W x)) :
    V.charpolyIdentity W 1 k x = ENNReal.ofReal (Real.exp (-(B + (k : ℝ) • V.α) x)) := by
  have ht : 0 < 1 + detIdentity (V.p x) := by linarith [detIdentityNonneg (V.p x)]
  simp only [SpaceMvPolynomialIsCoveringMapOnData.charpolyIdentity, Pi.add_apply, Pi.smul_apply, smul_eq_mul, SpaceMvPolynomialIsCoveringMapOnData.α, hB]
  rw [ENNReal.rpow_neg_one, ← ENNReal.ofReal_inv_of_pos hpos, ← Real.log_pow, ← Real.log_mul
    hpos.ne' (pow_pos ht k).ne', Real.exp_neg, Real.exp_log (mul_pos hpos (pow_pos ht k)), mul_inv,
    ENNReal.ofReal_mul (inv_nonneg.2 hpos.le)]

variable [TopologicalSpace X]

theorem mulMemAdd_24 (U : SpaceMvPolynomialIsCoveringMapOnData X n) {h g : X → ℂ} {φ : X → ℝ} (hh : U.OpensDifferentiableAtToMulData h)
    (hle : ∀ x ∈ U.Ω, ‖h x‖ ^ 2 ≤ 1 + detIdentity (U.p x)) (hg : g ∈ U.countableLeIntermediateField φ) :
    h * g ∈ U.countableLeIntermediateField (φ + U.α) := by
  obtain ⟨hgh, hg0, hgm⟩ := hg
  refine ⟨hfMulApply U hh hgh, fun x hx => by simp [hg0 x hx],
    lt_of_le_of_lt (sumLeSumOfSubsetOfNonnegLogNonnegLe U fun x hx => ?_) hgm⟩
  have hpos : 0 < 1 + detIdentity (U.p x) := by linarith [detIdentityNonneg (U.p x)]
  simp only [Pi.mul_apply, Pi.add_apply]
  rw [eNNRealIdentity_8, eNNRealIdentity_8]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : Real.exp (-(φ x + U.α x)) = Real.exp (-φ x) / (1 + detIdentity (U.p x)) := by
    rw [neg_add, Real.exp_add, Real.exp_neg (U.α x), SpaceMvPolynomialIsCoveringMapOnData.α, Real.exp_log hpos]
    ring
  rw [e, norm_mul, mul_pow]
  calc ‖h x‖ ^ 2 * ‖g x‖ ^ 2 * (Real.exp (-φ x) / (1 + detIdentity (U.p x)))
      = (‖h x‖ ^ 2 / (1 + detIdentity (U.p x))) * (‖g x‖ ^ 2 * Real.exp (-φ x)) := by ring
    _ ≤ 1 * (‖g x‖ ^ 2 * Real.exp (-φ x)) :=
        mul_le_mul_of_nonneg_right (div_le_one_of_le₀ (hle x hx) hpos.le) (by positivity)
    _ = ‖g x‖ ^ 2 * Real.exp (-φ x) := one_mul _

theorem mvPolynomialGt_15 (l : ModelCondition) (U : SpaceMvPolynomialIsCoveringMapOnData X n) (hU : U.MvPolynomialEvalCondition) (i : Fin n) :
    U.OpensDifferentiableAtToMulData fun x => U.p x i := by
  have := ((l.detIdentityZeroLeOne n X U hU).1 (MvPolynomial.X i)).1
  simpa using this

theorem submoduleAddMem (l : ModelCondition) (U : SpaceMvPolynomialIsCoveringMapOnData X n) (hU : U.MvPolynomialEvalCondition) {B : X → ℝ} (hB : U.LinearIndependentCondition B)
    (c : ℝ) :
    U.ContinuousOnClosedBallCondition (B + c • U.α) :=
  Submodule.add_mem _ (Submodule.subset_span hB)
    (Submodule.smul_mem _ c (Submodule.subset_span (l.detIdentityZeroLeOne n X U hU).2.2.2.2.2.2.1))

theorem continuousOnInProof_8 (l : ModelCondition) (U : SpaceMvPolynomialIsCoveringMapOnData X n) (hU : U.MvPolynomialEvalCondition) {φ : X → ℝ}
    (hφ : U.ContinuousOnClosedBallCondition φ) :
    ContinuousOn φ U.Ω :=
  ((l.detIdentityZeroLeOne n X U hU).2.2.2.2.2.2.2.2 φ hφ).1

theorem continuousOnGtExp_2 (l : ModelCondition) (U : SpaceMvPolynomialIsCoveringMapOnData X n) (hU : U.MvPolynomialEvalCondition) {f : X → ℂ} (hf : U.OpensDifferentiableAtToMulData f)
    {φ : X → ℝ} (hφ : ContinuousOn φ U.Ω) :
    ContinuousOn (fun x => ‖f x‖ ^ 2 * Real.exp (-φ x)) U.Ω :=
  ((((l.fderivIdentity_2 n X U hU).2.2.2.2.2.1 f hf).norm).pow 2).mul
    (Real.continuous_exp.comp_continuousOn hφ.neg)

theorem submoduleSpanInProof_41 (l : ModelCondition) (U : SpaceMvPolynomialIsCoveringMapOnData X n) (hU : U.MvPolynomialEvalCondition) {φ : X → ℝ}
    (hφ : U.ContinuousOnClosedBallCondition φ) :
    (Submodule.span ℂ (U.countableLeIntermediateField φ) : Set (X → ℂ)) = U.countableLeIntermediateField φ :=
  (l.mass n X U hU).2.1 _ (ENNReal.continuous_ofReal.comp_continuousOn
    (Real.continuous_exp.comp_continuousOn (continuousOnInProof_8 l U hU hφ).neg))

theorem submoduleIff_84 (l : ModelCondition) (U : SpaceMvPolynomialIsCoveringMapOnData X n) (hU : U.MvPolynomialEvalCondition) {φ : X → ℝ}
    (hφ : U.ContinuousOnClosedBallCondition φ) (f : X → ℂ) :
    f ∈ Submodule.span ℂ (U.countableLeIntermediateField φ) ↔ f ∈ U.countableLeIntermediateField φ := by
  rw [← SetLike.mem_coe, submoduleSpanInProof_41 l U hU hφ]

theorem eNNRealIdentity_2 (l : ModelCondition) (U : SpaceMvPolynomialIsCoveringMapOnData X n) (hU : U.MvPolynomialEvalCondition) {ι : Type} (s : Finset ι)
    (F : ι → X → ℝ) (hF : ∀ i, ContinuousOn (F i) U.Ω) :
    U.eNNRealLeMetric (fun x => ∑ i ∈ s, ENNReal.ofReal (F i x)) =
      ∑ i ∈ s, U.eNNRealLeMetric fun x => ENNReal.ofReal (F i x) := by
  let _ : MeasurableSpace U.Ω := borel U.Ω
  have : BorelSpace U.Ω := ⟨rfl⟩
  obtain ⟨μ, -, -, hμ⟩ := (l.mass n X U hU).1.2.2.2
  have hm : ∀ i, Measurable (U.Ω.domRestrict fun x => ENNReal.ofReal (F i x)) := fun i =>
    (continuousOn_iff_continuous_domRestrict.1
      (ENNReal.continuous_ofReal.comp_continuousOn (hF i))).measurable
  have hms : Measurable (U.Ω.domRestrict fun x => ∑ i ∈ s, ENNReal.ofReal (F i x)) := by
    have := Finset.measurable_sum s (fun i _ => hm i)
    convert this using 1
    funext x
    simp [Set.domRestrict_apply]
  rw [(hμ _ hms).2]
  simp only [fun i => (hμ _ (hm i)).2]
  exact lintegral_finsetSum s fun i _ => hm i

theorem gMembership_38 (l : ModelCondition) (U : SpaceMvPolynomialIsCoveringMapOnData X n) (hU : U.MvPolynomialEvalCondition) {φ : X → ℝ} (hφ : U.ContinuousOnClosedBallCondition φ)
    {g : X → ℂ} (hg : U.OpensDifferentiableAtToMulData g) (hg0 : ∀ x ∉ U.Ω, g x = 0) (h1 : g ∈ U.countableLeIntermediateField (φ + U.α))
    (hp : ∀ i, (fun x => U.p x i * g x) ∈ U.countableLeIntermediateField (φ + U.α)) : g ∈ U.countableLeIntermediateField φ := by
  refine ⟨hg, hg0, ?_⟩
  have hα : ContinuousOn (φ + U.α) U.Ω := continuousOnInProof_8 l U hU
    (Submodule.add_mem _ hφ (Submodule.subset_span (l.detIdentityZeroLeOne n X U hU).2.2.2.2.2.2.1))
  let F : Option (Fin n) → X → ℝ := fun i x =>
    ‖Option.elim i (g x) (fun j => U.p x j * g x)‖ ^ 2 * Real.exp (-(φ + U.α) x)
  have hF : ∀ i, ContinuousOn (F i) U.Ω := by
    intro i
    cases i with
    | none => exact continuousOnGtExp_2 l U hU hg hα
    | some j => exact continuousOnGtExp_2 l U hU (hfMulApply U (mvPolynomialGt_15 l U hU j) hg) hα
  have heq : U.eNNRealLeMetric (fun x => ‖g x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) =
      U.eNNRealLeMetric (fun x => ∑ i ∈ Finset.univ, ENNReal.ofReal (F i x)) := by
    congr 1
    funext x
    have hpos : 0 < 1 + detIdentity (U.p x) := by linarith [detIdentityNonneg (U.p x)]
    rw [eNNRealIdentity_8, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
    congr 1
    have e : Real.exp (-(φ x + U.α x)) = Real.exp (-φ x) / (1 + detIdentity (U.p x)) := by
      rw [neg_add, Real.exp_add, Real.exp_neg (U.α x), SpaceMvPolynomialIsCoveringMapOnData.α, Real.exp_log hpos]
      ring
    have hs : ∑ j, ‖U.p x j‖ ^ 2 = detIdentity (U.p x) := rfl
    simp only [F, Fintype.sum_option, Option.elim_none, Option.elim_some, norm_mul, mul_pow,
      Pi.add_apply, e]
    rw [← Finset.sum_mul, ← Finset.sum_mul, hs]
    field_simp
  rw [heq, eNNRealIdentity_2 l U hU _ F hF]
  refine ENNReal.sum_lt_top.2 fun i _ => ?_
  cases i with
  | none => exact lt_of_eq_of_lt (congrArg U.eNNRealLeMetric (funext fun x => (eNNRealIdentity_8 _ _).symm)) h1.2.2
  | some j =>
    exact lt_of_eq_of_lt (congrArg U.eNNRealLeMetric (funext fun x => (eNNRealIdentity_8 _ _).symm)) (hp j).2.2

theorem sliceMembership (l : ModelCondition) (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (hU : U.MvPolynomialEvalCondition) (a : Space (n + 1))
    (ha : (U.slice a).Δ ≠ 0) {B : X → ℝ} (m : ℕ) {F : X → ℂ}
    (hF : F ∈ U.countableLeIntermediateField (B + ((m + 1 : ℕ) : ℝ) • U.α))
    (hENNRealGt : (U.slice a).eNNRealLeMetric (fun x => ‖F x‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-(B + ((m + 1 : ℕ) : ℝ) • U.α) x)) *
        ENNReal.ofReal (1 + detIdentity ((U.slice a).p x))) < ⊤) :
    (U.slice a).Ω.indicator F ∈ (U.slice a).countableLeIntermediateField (B + (m : ℝ) • (U.slice a).α) := by
  have toBlocksInProof_2 := (l.slice n X U hU).2 a ha
  refine ⟨arithmeticOrder_3 _ (fun x hx => (Set.indicator_of_mem hx F).symm) (toBlocksInProof_2.2.2.1 F hF.1),
    fun x hx => Set.indicator_of_notMem hx F, ?_⟩
  obtain ⟨C, hC⟩ := toBlocksInProof_2.2.2.2.2.2.1
  refine lt_of_le_of_lt (sumLeSumOfSubsetOfNonnegLogNonnegLe _ (g' := fun x => ENNReal.ofReal (Real.exp ((m + 1) * C)) *
    (‖F x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(B + ((m + 1 : ℕ) : ℝ) • U.α) x)) *
      ENNReal.ofReal (1 + detIdentity ((U.slice a).p x)))) fun x hx => ?_) ?_
  · rw [Set.indicator_of_mem hx, eNNRealIdentity_8]
    have eRImpl : ENNReal.ofReal (Real.exp ((m + 1) * C) * ((‖F x‖ ^ 2 *
        Real.exp (-(B + ((m + 1 : ℕ) : ℝ) • U.α) x)) * (1 + detIdentity ((U.slice a).p x)))) =
        ENNReal.ofReal (Real.exp ((m + 1) * C)) * (‖F x‖ₑ ^ 2 *
          ENNReal.ofReal (Real.exp (-(B + ((m + 1 : ℕ) : ℝ) • U.α) x)) *
            ENNReal.ofReal (1 + detIdentity ((U.slice a).p x))) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), eNNRealIdentity_8]
    rw [← eRImpl]
    apply ENNReal.ofReal_le_ofReal
    have hValueNonneg_34 := hC x hx
    have ht : 0 < 1 + detIdentity ((U.slice a).p x) := by linarith [detIdentityNonneg ((U.slice a).p x)]
    have eSImpl : 1 + detIdentity ((U.slice a).p x) = Real.exp ((U.slice a).α x) := (Real.exp_log ht).symm
    rw [eSImpl]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    have hexpImpl : Real.exp (-(B x + m * (U.slice a).α x)) ≤ Real.exp (((m : ℝ) + 1) * C +
        (-(B x + ((m : ℝ) + 1) * U.α x) + (U.slice a).α x)) := by
      apply Real.exp_le_exp.2
      nlinarith [mul_le_mul_of_nonneg_left hValueNonneg_34 (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
    rw [Real.exp_add, Real.exp_add] at hexpImpl
    calc _ ≤ ‖F x‖ ^ 2 * (Real.exp (((m : ℝ) + 1) * C) *
          (Real.exp (-(B x + ((m : ℝ) + 1) * U.α x)) * Real.exp ((U.slice a).α x))) :=
        mul_le_mul_of_nonneg_left hexpImpl (by positivity)
      _ = _ := by ring
  · rw [mulIdentity_92 _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hENNRealGt

theorem representationMembership (ext : EtaleCoordinatesCoordConstPrimesData) (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (hU : U.MvPolynomialEvalCondition) (a : Space (n + 1))
    (ha : (U.slice a).Δ ≠ 0) {r : ℕ} (W : Fin r → X → ℂ) (maximalIdealValuation_2 : ∀ i, U.MvPolynomialEvalCondition_3 (W i))
    {B : X → ℝ} (hW : ∀ x ∈ U.Ω, 0 < sNeMass W x ∧ B x = Real.log (sNeMass W x)) (m : ℕ)
    (hm : 1 ≤ m)
    {f : X → ℂ} (hf : f ∈ (U.slice a).countableLeIntermediateField (B + (m : ℝ) • (U.slice a).α)) :
    ∃ F ∈ U.countableLeIntermediateField (B + ((m + 1 : ℕ) : ℝ) • U.α), (U.slice a).Ω.indicator F = f := by
  obtain ⟨C, hC⟩ := ext n
  have hf' : f ∈ (U.slice a).specialisesLeLogHeight ((U.slice a).charpolyIdentity W 1 m) := by
    rw [memOfPredEqOrdIdentityEq (U.slice a)
      (w' := fun x => ENNReal.ofReal (Real.exp (-(B + (m : ℝ) • (U.slice a).α) x)))
      (fun x hx => charpolyIdentityEqENNReal _ W B m x (hW x hx.1).1 (hW x hx.1).2)]
    exact hf
  obtain ⟨F, hF, hEqImpl, -⟩ := hC X U a (Fin r) W 1 m hU ha (fun i => (maximalIdealValuation_2 i).1)
    zero_le_one hm f hf'
  refine ⟨F, ?_, ?_⟩
  · rw [memOfPredEqOrdIdentityEq U
      (w' := fun x => ENNReal.ofReal (Real.exp (-(B + ((m + 1 : ℕ) : ℝ) • U.α) x)))
      (fun x hx => charpolyIdentityEqENNReal _ W B (m + 1) x (hW x hx).1 (hW x hx).2)] at hF
    exact hF
  · funext x
    by_cases hx : x ∈ (U.slice a).Ω
    · rw [Set.indicator_of_mem hx, hEqImpl hx]
    · rw [Set.indicator_of_notMem hx, hf.2.1 x hx]

theorem mvPolynomialIdentity_407 {σ : Type} {P : MvPolynomial σ ℂ} {e : ℕ} (hP : P.IsHomogeneous e)
    (t : ℂ) (u : σ → ℂ) : MvPolynomial.eval (t • u) P = t ^ e * MvPolynomial.eval u P := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [hP.degree_eq_sum_deg_support hd]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring

theorem mvPolynomialNeZero_69 (l : ModelCondition) (k : ℕ) (Q : MvPolynomial (Fin k) ℂ) (hQ : Q ≠ 0) :
    ∀ᵐ a : Space k, MvPolynomial.eval a Q ≠ 0 := by
  let T : SpaceMvPolynomialIsCoveringMapOnData (Space k) k := ⟨Set.univ, id, 1⟩
  have hcov : IsCoveringMapOn (T.Ω.domRestrict T.p) {ξ | MvPolynomial.eval ξ T.Δ ≠ 0} := by
    have h : T.Ω.domRestrict T.p = Homeomorph.Set.univ (Space k) := by
      funext x
      rfl
    rw [h]
    exact (Homeomorph.Set.univ (Space k)).isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
      (fun x _ => (Set.finite_singleton x).preimage (Homeomorph.injective _).injOn)
      (Homeomorph.isLocalHomeomorph _).isLocalHomeomorphOn
  have hT : T.MvPolynomialEvalCondition := ⟨one_ne_zero, fun x _ => by simp [T], hcov,
    fun ξ => (Set.finite_singleton ξ).subset fun x hx => hx.2⟩
  have t2SpaceInProof_4 : T.OpensDifferentiableAtToMulData fun a => MvPolynomial.eval a Q := ((l.detIdentityZeroLeOne k _ T hT).1 Q).1
  have hNeInProof : ∃ x ∈ T.Ω, MvPolynomial.eval x Q ≠ 0 := by
    by_contra h
    simp only [not_exists, not_and, not_not] at h
    exact hQ (MvPolynomial.funext fun x => by simpa using h x trivial)
  have := ((l.fderivIdentity_2 k _ T hT).2.2.2.2.2.2.1 isPreconnected_univ _ t2SpaceInProof_4 hNeInProof).2
  rw [MeasureTheory.ae_iff]
  convert this using 2
  ext a
  simp [T]

def wt {k : ℕ} (a : Space (k + 1)) : Option (Fin (k + 1)) → ℂ :=
  fun v => Option.elim v (-a 0) fun j => if j = 0 then 1 else -a j

def mvPolynomialInProof_773 {k : ℕ} : Option (Fin (k + 1)) → MvPolynomial (Fin (k + 1)) ℂ :=
  fun v => Option.elim v (-MvPolynomial.X 0) fun j => if j = 0 then 1 else -MvPolynomial.X j

theorem mvPolynomialIdentity_494 {k : ℕ} (a : Space (k + 1)) (v : Option (Fin (k + 1))) :
    MvPolynomial.eval a (mvPolynomialInProof_773 v) = wt a v := by
  cases v with
  | none => simp [mvPolynomialInProof_773, wt]
  | some j => by_cases hj : j = 0 <;> simp [mvPolynomialInProof_773, wt, hj]

theorem mvPolynomialIdentity_561 {k : ℕ} (P : MvPolynomial (Option (Fin (k + 1))) ℂ) (a : Space (k + 1)) :
    MvPolynomial.eval a (MvPolynomial.aeval mvPolynomialInProof_773 P) = MvPolynomial.eval (wt a) P := by
  induction P using MvPolynomial.induction_on <;> simp_all [mvPolynomialIdentity_494]

theorem mvPolynomialNeZero_75 {k : ℕ} {P : MvPolynomial (Option (Fin (k + 1))) ℂ} {e : ℕ}
    (hP : P.IsHomogeneous e) (hP0 : P ≠ 0) : MvPolynomial.aeval mvPolynomialInProof_773 P ≠ 0 := by
  intro hQ
  have hz : ∀ a, MvPolynomial.eval (wt a) P = 0 := fun a => by
    rw [← mvPolynomialIdentity_561, hQ, map_zero]
  apply hP0
  have h2 : MvPolynomial.X (some 0) * P = 0 := MvPolynomial.funext fun v => by
    simp only [map_mul, MvPolynomial.eval_X, map_zero]
    by_cases ht : v (some 0) = 0
    · simp [ht]
    · let a : Space (k + 1) := fun j =>
        if j = 0 then -(v none) / v (some 0) else -(v (some j)) / v (some 0)
      have hvImpl : v = v (some 0) • wt a := by
        funext w
        cases w with
        | none =>
          simp only [wt, a, Option.elim_none, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
          field_simp
        | some j =>
          by_cases hj : j = 0
          · subst hj
            simp [wt]
          · simp only [wt, a, Option.elim_some, hj, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
            field_simp
      have : MvPolynomial.eval v P = 0 := by
        rw [hvImpl, mvPolynomialIdentity_407 hP, hz, mul_zero]
      rw [this, mul_zero]
  exact (mul_eq_zero.1 h2).resolve_left (MvPolynomial.X_ne_zero _)

def TwoNegCondition (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) : Option (Fin (n + 1)) → X → ℂ :=
  fun v => Option.elim v 1 fun j x => U.p x j

theorem cGt_7 (l : ModelCondition) (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (hU : U.MvPolynomialEvalCondition) (i : Option (Fin (n + 1))) :
    U.OpensDifferentiableAtToMulData (TwoNegCondition U i) := by
  cases i with
  | none => exact cGt_3 U 1
  | some j => exact mvPolynomialGt_15 l U hU j

omit [TopologicalSpace X] in
theorem normLeDetIdentity_10 (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (i : Option (Fin (n + 1))) (x : X) :
    ‖TwoNegCondition U i x‖ ^ 2 ≤ 1 + detIdentity (U.p x) := by
  cases i with
  | none => simp [TwoNegCondition, detIdentityNonneg (U.p x)]
  | some j => simp only [TwoNegCondition, Option.elim_some]; linarith [normLeDetIdentity_14 (U.p x) j]

omit [TopologicalSpace X] in
theorem matrixEqRange_3 (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (a : Space (n + 1)) :
    (∑ i, wt a i • TwoNegCondition U i) = U.natDegreeIdentity a := by
  funext x
  simp [Finset.sum_apply, Fintype.sum_option, Fin.sum_univ_succ, TwoNegCondition, wt, SpaceMvPolynomialIsCoveringMapOnData.natDegreeIdentity,
    Fin.succ_ne_zero]
  ring

omit [TopologicalSpace X] in
theorem fEqZero_6 (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (a : Space (n + 1)) {x : X} (hx : x ∈ (U.slice a).Ω) :
    U.natDegreeIdentity a x = 0 :=
  sub_eq_zero.2 hx.2

end satDiv

theorem satDiv : ModelConditionCondition_62 := by
  intro l ext sat div smImpl isHomogeneousEqEval n X _ U B m hU hB hm
  have hBf : U.LinearIndependentCondition B := hB
  obtain ⟨r, W, maximalIdealValuation_2, hW⟩ := hB
  have t1 := satDiv.submoduleAddMem l U hU hBf ((m + 1 : ℕ) : ℝ)
  have t0 := satDiv.submoduleAddMem l U hU hBf (m : ℝ)
  have hcomapEq := (l.sliceInProof (n + 1) X U hU).2
  have : FiniteDimensional ℂ (Submodule.span ℂ (U.countableLeIntermediateField (B + ((m + 1 : ℕ) : ℝ) • U.α))) :=
    (hcomapEq _ t1).1
  have : FiniteDimensional ℂ (Submodule.span ℂ (U.countableLeIntermediateField (B + (m : ℝ) • U.α))) := (hcomapEq _ t0).1
  obtain ⟨χ, hχ, hQuotOfSizeGtAlgebraMap⟩ := isHomogeneousEqEval n X U (B + ((m + 1 : ℕ) : ℝ) • U.α) hU t1
  have hstepImpl : ∀ k : ℕ,
      B + ((m + (k + 1) : ℕ) : ℝ) • U.α = (B + ((m + k : ℕ) : ℝ) • U.α) + U.α := by
    intro k
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  have idealInProof_2 : ∀ k : ℕ, U.ContinuousOnClosedBallCondition (B + ((m + k : ℕ) : ℝ) • U.α) := fun k =>
    satDiv.submoduleAddMem l U hU hBf _
  obtain ⟨P, e, hP0, houseInProof_7, hMvPolynomialEqZero_2⟩ := sat (X → ℂ) (Option (Fin (n + 1))) (satDiv.TwoNegCondition U)
    (satDiv.submoduleInProof_517 U) (Submodule.span ℂ (U.isBoundedAtImInftyGtModularForm χ))
    (fun k => Submodule.span ℂ (U.countableLeIntermediateField (B + ((m + k : ℕ) : ℝ) • U.α)))
    (fun i g hg => ⟨satDiv.hfMulApply U (satDiv.cGt_7 l U hU i) hg.1,
      fun x hx => by simp [hg.2 x hx]⟩)
    (fun k i g hg => by
      have hg' := (satDiv.submoduleIff_84 l U hU (idealInProof_2 k) g).1 hg
      refine (satDiv.submoduleIff_84 l U hU (idealInProof_2 (k + 1)) _).2 ?_
      rw [hstepImpl k]
      exact satDiv.mulMemAdd_24 U (satDiv.cGt_7 l U hU i)
        (fun x _ => satDiv.normLeDetIdentity_10 U i x) hg')
    (fun k g hg hi => by
      refine (satDiv.submoduleIff_84 l U hU (idealInProof_2 k) g).2 ?_
      have hi' : ∀ i,
          satDiv.TwoNegCondition U i * g ∈ U.countableLeIntermediateField ((B + ((m + k : ℕ) : ℝ) • U.α) + U.α) :=
        fun i => by
          rw [← hstepImpl k]
          exact (satDiv.submoduleIff_84 l U hU (idealInProof_2 (k + 1)) _).1 (hi i)
      have h1 := hi' none
      simp only [satDiv.TwoNegCondition, Option.elim_none, one_mul] at h1
      exact satDiv.gMembership_38 l U hU (idealInProof_2 k) hg.1 hg.2 h1 (fun j => hi' (some j)))
    (Submodule.span_le.2 fun f hf => ⟨hf.1, hf.2.1⟩)
    (Module.Finite.iff_fg.1 (hcomapEq χ hχ).2.1)
  let b := Module.finBasis ℂ (Submodule.span ℂ (U.countableLeIntermediateField (B + ((m + 1 : ℕ) : ℝ) • U.α)))
  have hResidueIdentity : ∀ j, (b j : X → ℂ) ∈ U.countableLeIntermediateField (B + ((m + 1 : ℕ) : ℝ) • U.α) := fun j =>
    (satDiv.submoduleIff_84 l U hU t1 _).1 (b j).2
  have hSpaceInProof_3 : ∀ᵐ a : Space (n + 1), ∀ j,
      (U.slice a).eNNRealLeMetric (fun x => ‖(b j : X → ℂ) x‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-(B + ((m + 1 : ℕ) : ℝ) • U.α) x)) *
        ENNReal.ofReal (1 + detIdentity ((U.slice a).p x))) < ⊤ := by
    refine ae_all_iff.2 fun j => smImpl n X U _ hU ?_ (hResidueIdentity j).2.2
    exact (ENNReal.continuous_ofReal.comp_continuousOn (satDiv.continuousOnGtExp_2 l U hU
      (hResidueIdentity j).1 (satDiv.continuousOnInProof_8 l U hU t1))).congr
      fun x _ => satDiv.eNNRealIdentity_8 _ _
  have hMvPolynomialDistinct_24 : ∀ᵐ a : Space (n + 1), MvPolynomial.eval (satDiv.wt a) P ≠ 0 := by
    filter_upwards [satDiv.mvPolynomialNeZero_69 l (n + 1) _ (satDiv.mvPolynomialNeZero_75 houseInProof_7 hP0)]
      with a ha
    rwa [satDiv.mvPolynomialIdentity_561] at ha
  filter_upwards [(l.slice n X U hU).1, hSpaceInProof_3, hMvPolynomialDistinct_24] with a ha hENNRealGt hPa
  have toBlocksInProof_2 := (l.slice n X U hU).2 a ha
  have mvPowerSeries_4 := satDiv.submoduleAddMem l (U.slice a) toBlocksInProof_2.1 (toBlocksInProof_2.2.2.2.2.1 B hBf) (m : ℝ)
  let r₀ : (X → ℂ) →ₗ[ℂ] (X → ℂ) :=
    { toFun := fun f => (U.slice a).Ω.indicator f
      map_add' := fun f g => by
        funext x
        by_cases hx : x ∈ (U.slice a).Ω <;> simp [hx]
      map_smul' := fun c f => by
        funext x
        by_cases hx : x ∈ (U.slice a).Ω <;> simp [hx] }
  let r' := r₀.comp (Submodule.span ℂ (U.countableLeIntermediateField (B + ((m + 1 : ℕ) : ℝ) • U.α))).subtype
  have hrange : LinearMap.range r' =
      Submodule.span ℂ ((U.slice a).countableLeIntermediateField (B + (m : ℝ) • (U.slice a).α)) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      show r₀ (v : X → ℂ) ∈ _
      rw [← b.sum_repr v, Submodule.coe_sum, map_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [Submodule.coe_smul, map_smul]
      refine Submodule.smul_mem _ _ ((satDiv.submoduleIff_84 l _ toBlocksInProof_2.1 mvPowerSeries_4 _).2 ?_)
      exact satDiv.sliceMembership l U hU a ha m (hResidueIdentity j) (hENNRealGt j)
    · intro f hf
      obtain ⟨F, hF, hFf⟩ := satDiv.representationMembership ext U hU a ha W maximalIdealValuation_2 hW m hm
        ((satDiv.submoduleIff_84 l _ toBlocksInProof_2.1 mvPowerSeries_4 f).1 hf)
      exact ⟨⟨F, (satDiv.submoduleIff_84 l U hU t1 F).2 hF⟩, hFf⟩
  have h01Impl : B + ((m + 1 : ℕ) : ℝ) • U.α = (B + (m : ℝ) • U.α) + U.α := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  let μ₀ := LinearMap.mulLeft ℂ (U.natDegreeIdentity a)
  have hSubmoduleSpan : ∀ g : Submodule.span ℂ (U.countableLeIntermediateField (B + (m : ℝ) • U.α)),
      (μ₀.comp (Submodule.span ℂ (U.countableLeIntermediateField (B + (m : ℝ) • U.α))).subtype) g ∈
        Submodule.span ℂ (U.countableLeIntermediateField (B + ((m + 1 : ℕ) : ℝ) • U.α)) := by
    intro g
    have hg := (satDiv.submoduleIff_84 l U hU t0 g).1 g.2
    show U.natDegreeIdentity a * (g : X → ℂ) ∈ _
    rw [← satDiv.matrixEqRange_3 U a, Finset.sum_mul]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [smul_mul_assoc]
    refine Submodule.smul_mem _ _ ((satDiv.submoduleIff_84 l U hU t1 _).2 ?_)
    rw [h01Impl]
    exact satDiv.mulMemAdd_24 U (satDiv.cGt_7 l U hU i)
      (fun x _ => satDiv.normLeDetIdentity_10 U i x) hg
  let μ := (μ₀.comp (Submodule.span ℂ (U.countableLeIntermediateField (B + (m : ℝ) • U.α))).subtype).codRestrict
    (Submodule.span ℂ (U.countableLeIntermediateField (B + ((m + 1 : ℕ) : ℝ) • U.α))) hSubmoduleSpan
  have hinj : Function.Injective μ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    have hg' : U.natDegreeIdentity a * (g : X → ℂ) = 0 := congrArg Subtype.val hg
    have hgm := (satDiv.submoduleIff_84 l U hU t0 g).1 g.2
    have h0 := (div n X U a g hU hgm.1).1 (fun x _ => by simpa using congrFun hg' x)
    apply Subtype.ext
    funext x
    show (g : X → ℂ) x = 0
    by_cases hx : x ∈ U.Ω
    · exact h0 x hx
    · exact hgm.2.1 x hx
  have hkerImpl : LinearMap.range μ = LinearMap.ker r' := by
    apply le_antisymm
    · rintro _ ⟨g, rfl⟩
      rw [LinearMap.mem_ker]
      show (U.slice a).Ω.indicator (U.natDegreeIdentity a * (g : X → ℂ)) = 0
      funext x
      by_cases hx : x ∈ (U.slice a).Ω
      · rw [Set.indicator_of_mem hx, Pi.mul_apply, satDiv.fEqZero_6 U a hx, zero_mul]
        rfl
      · rw [Set.indicator_of_notMem hx]
        rfl
    · intro F hF
      rw [LinearMap.mem_ker] at hF
      have monicInProof_34 := (satDiv.submoduleIff_84 l U hU t1 F).1 F.2
      have hF0 : ∀ x ∈ (U.slice a).Ω, (F : X → ℂ) x = 0 := fun x hx => by
        have := congrFun hF x
        rwa [show r' F = (U.slice a).Ω.indicator (F : X → ℂ) from rfl,
          Set.indicator_of_mem hx] at this
      obtain ⟨g, hg, constantHImpl⟩ := (div n X U a F hU monicInProof_34.1).2.1 hF0
      have hg' : U.OpensDifferentiableAtToMulData (U.Ω.indicator g) :=
        satDiv.arithmeticOrder_3 U (fun x hx => (Set.indicator_of_mem hx g).symm) hg
      have hFeqImpl : U.natDegreeIdentity a * U.Ω.indicator g = (F : X → ℂ) := by
        funext x
        by_cases hx : x ∈ U.Ω
        · rw [Pi.mul_apply, Set.indicator_of_mem hx]
          exact (constantHImpl x hx).symm
        · rw [Pi.mul_apply, Set.indicator_of_notMem hx, mul_zero]
          exact (monicInProof_34.2.1 x hx).symm
      have hIndicatorIdentity : U.Ω.indicator g ∈ U.isBoundedAtImInftyGtModularForm χ :=
        hQuotOfSizeGtAlgebraMap a _ hg' (fun x hx => Set.indicator_of_notMem hx g) (by rw [hFeqImpl]; exact monicInProof_34)
      have hg0 := hMvPolynomialEqZero_2 (satDiv.wt a) hPa _ (Submodule.subset_span hIndicatorIdentity)
        (by rw [satDiv.matrixEqRange_3, hFeqImpl]; exact F.2)
      refine ⟨⟨U.Ω.indicator g, hg0⟩, ?_⟩
      apply Subtype.ext
      exact hFeqImpl
  have hrn := LinearMap.finrank_range_add_finrank_ker r'
  rw [hrange, ← hkerImpl, LinearMap.finrank_range_of_inj hinj] at hrn
  simp only [dim]
  omega


end Arithmetic.MilnorWood.CountImpl
