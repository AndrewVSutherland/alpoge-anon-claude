import P.MilnorWoodMethod.HolomorphicFormNorms.MapMulAlgEquivEq
import P.MilnorWoodMethod.HolomorphicFormNorms.Forms

noncomputable section

namespace Arithmetic.MilnorWood.FormsL2Norm

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open GenusImpl PointedCurveAlgebra
open Hyperbolic (Space detIdentity)
open GenusImpl PointedCurveAlgebra
open Hyperbolic (Space detIdentity)

namespace sliceInProof_9

def aevalEqPolynomial_2 {m : ℕ} (d : Fin m → ℝ) (ξ : Space m) : Space m := fun i => (d i : ℂ) * ξ i

lemma sliceEq {m : ℕ} {d : Fin m → ℝ} (hd : ∀ i, d i ≠ 0) (ξ : Space m) :
    aevalEqPolynomial_2 d⁻¹ (aevalEqPolynomial_2 d ξ) = ξ := by
  funext i; simp [aevalEqPolynomial_2, hd i]

lemma sliceEq_2 {m : ℕ} {d : Fin m → ℝ} (hd : ∀ i, d i ≠ 0) (ξ : Space m) :
    aevalEqPolynomial_2 d (aevalEqPolynomial_2 d⁻¹ ξ) = ξ := by
  funext i; simp [aevalEqPolynomial_2, hd i]

lemma differentiableInProof_14 {m : ℕ} (d : Fin m → ℝ) : Differentiable ℂ (aevalEqPolynomial_2 d) :=
  differentiable_pi.2 fun i => (differentiable_const _).mul (differentiable_apply i)

def spaceInProof_19 {m : ℕ} (d : Fin m → ℝ) : Space m →ₗ[ℝ] Space m :=
  LinearMap.pi fun i => (d i • LinearMap.id).comp (LinearMap.proj i)

lemma spaceIdentity_18 {m : ℕ} (d : Fin m → ℝ) (ξ : Space m) : spaceInProof_19 d ξ = aevalEqPolynomial_2 d ξ := by
  funext i; simp [spaceInProof_19, aevalEqPolynomial_2, Complex.real_smul]

def mvPolynomialSupport_2 {m : ℕ} (d : Fin m → ℝ) (hd : ∀ i, d i ≠ 0) : Space m ≃ₜ Space m where
  toFun := aevalEqPolynomial_2 d
  invFun := aevalEqPolynomial_2 d⁻¹
  left_inv := sliceEq hd
  right_inv := sliceEq_2 hd
  continuous_toFun := (differentiableInProof_14 d).continuous
  continuous_invFun := (differentiableInProof_14 d⁻¹).continuous

def idealMemAdjoin {X : Type} {m : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X m) (d : Fin m → ℝ) : SpaceMvPolynomialIsCoveringMapOnData X m :=
  ⟨U.Ω, fun x => aevalEqPolynomial_2 d (U.p x),
    MvPolynomial.aeval (fun i => MvPolynomial.C ((d i)⁻¹ : ℂ) * MvPolynomial.X i) U.Δ⟩

def ddImpl (n : ℕ) (δ : ℝ) : Fin (n + 1) → ℝ := Fin.cons 1 fun _ => δ

lemma valueNeZero_558 {n : ℕ} {δ : ℝ} (hδ : δ ≠ 0) (i : Fin (n + 1)) : ddImpl n δ i ≠ 0 := by
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [ddImpl, hδ]

lemma mvPolynomialIdentity_658 {k m : ℕ} (g : Fin k → MvPolynomial (Fin m) ℂ) (P : MvPolynomial (Fin k) ℂ)
    (ξ : Space m) : MvPolynomial.eval ξ (MvPolynomial.aeval g P) =
      MvPolynomial.eval (fun j => MvPolynomial.eval ξ (g j)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, hp, MvPolynomial.eval_X]

lemma mvPolynomialIdentity_687 {X : Type} {m : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X m) (d : Fin m → ℝ) (ξ : Space m) :
    MvPolynomial.eval ξ (idealMemAdjoin U d).Δ = MvPolynomial.eval (aevalEqPolynomial_2 d⁻¹ ξ) U.Δ := by
  rw [idealMemAdjoin, mvPolynomialIdentity_658]
  refine congrArg (fun v => MvPolynomial.eval v U.Δ) ?_
  funext i
  simp [aevalEqPolynomial_2]

lemma memInterIffMemPreimageEq {X : Type} {m : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X m) {d : Fin m → ℝ}
    (hd : ∀ i, d i ≠ 0) (ξ : Space m) : (idealMemAdjoin U d).detLogIff ξ = U.detLogIff (aevalEqPolynomial_2 d⁻¹ ξ) := by
  ext x
  simp only [SpaceMvPolynomialIsCoveringMapOnData.detLogIff, idealMemAdjoin, mem_inter_iff, mem_preimage, mem_singleton_iff]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    rw [← h, sliceEq hd]
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    rw [h, sliceEq_2 hd]

lemma mvPolynomialEval_38 {X : Type} [TopologicalSpace X] {m : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X m) {d : Fin m → ℝ}
    (hd : ∀ i, d i ≠ 0) (hU : U.MvPolynomialEvalCondition) : (idealMemAdjoin U d).MvPolynomialEvalCondition := by
  obtain ⟨h0, h1, h2, h3⟩ := hU
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    apply h0
    apply MvPolynomial.funext
    intro η
    have := congrArg (MvPolynomial.eval (aevalEqPolynomial_2 d η)) h
    rw [mvPolynomialIdentity_687, sliceEq hd] at this
    simpa using this
  · intro x hx
    show MvPolynomial.eval (aevalEqPolynomial_2 d (U.p x)) (idealMemAdjoin U d).Δ ≠ 0
    rw [mvPolynomialIdentity_687, sliceEq hd]
    exact h1 x hx
  · have := h2.homeomorph_comp (mvPolynomialSupport_2 d hd)
    have hs : {ξ | MvPolynomial.eval ξ (idealMemAdjoin U d).Δ ≠ 0} =
        (mvPolynomialSupport_2 d hd).symm ⁻¹' {ξ | MvPolynomial.eval ξ U.Δ ≠ 0} := by
      ext ξ
      simp only [Set.mem_ofPred_eq, mem_preimage, mvPolynomialIdentity_687]
      rfl
    rw [hs]
    exact this
  · intro ξ
    rw [memInterIffMemPreimageEq U hd]
    exact h3 _

lemma sliceIdentity_17 {X : Type} {n : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (t : ℂ) (δ : ℝ) :
    ((idealMemAdjoin U (ddImpl n δ)).slice (Pi.single 0 t)).Ω = (U.slice (Pi.single 0 t)).Ω := by
  ext x
  simp [SpaceMvPolynomialIsCoveringMapOnData.slice, idealMemAdjoin, aevalEqPolynomial_2, ddImpl, Fin.succ_ne_zero]

lemma sliceIdentity_7 {X : Type} {n : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (t : ℂ) (δ : ℝ) (x : X) :
    ((idealMemAdjoin U (ddImpl n δ)).slice (Pi.single 0 t)).p x =
      aevalEqPolynomial_2 (fun _ => δ) ((U.slice (Pi.single 0 t)).p x) := by
  funext i
  simp [SpaceMvPolynomialIsCoveringMapOnData.slice, idealMemAdjoin, aevalEqPolynomial_2, ddImpl, Fin.tail]

lemma mvPolynomialIdentity_606 {X : Type} {n : ℕ} (V : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (a : Space (n + 1)) (η : Space n) :
    MvPolynomial.eval η (V.slice a).Δ =
      MvPolynomial.eval (Fin.cons (a 0 + ∑ i : Fin n, a i.succ * η i) η) V.Δ := by
  simp only [SpaceMvPolynomialIsCoveringMapOnData.slice]
  rw [mvPolynomialIdentity_658]
  refine congrArg (fun v => MvPolynomial.eval v V.Δ) ?_
  funext j
  refine Fin.cases ?_ (fun i => ?_) j <;> simp

lemma sliceNeZero_2 {X : Type} {n : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (t : ℂ) {δ : ℝ} (hδ : δ ≠ 0)
    (h : (U.slice (Pi.single 0 t)).Δ ≠ 0) : ((idealMemAdjoin U (ddImpl n δ)).slice (Pi.single 0 t)).Δ ≠ 0 := by
  intro h0
  apply h
  apply MvPolynomial.funext
  intro η
  have := congrArg (MvPolynomial.eval (aevalEqPolynomial_2 (fun _ => δ) η)) h0
  rw [mvPolynomialIdentity_606, mvPolynomialIdentity_687] at this
  rw [mvPolynomialIdentity_606]
  simp only [map_zero] at this ⊢
  convert this using 3
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [aevalEqPolynomial_2, ddImpl, Fin.succ_ne_zero]
  · simp [aevalEqPolynomial_2, ddImpl, hδ]

lemma linearMapEqProd {m : ℕ} (d : Fin m → ℝ) : LinearMap.det (spaceInProof_19 d) = ∏ i, d i ^ 2 := by
  unfold spaceInProof_19
  rw [LinearMap.det_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [LinearMap.det_smul, LinearMap.det_id, Complex.finrank_real_complex, mul_one]

lemma preimageDifferentiable {X : Type} [TopologicalSpace X] {m : ℕ} (V W : SpaceMvPolynomialIsCoveringMapOnData X m) {d : Fin m → ℝ}
    (hd : ∀ i, d i ≠ 0) (mvPowerSeriesPderiv : W.Ω = V.Ω) (hp : ∀ x, W.p x = aevalEqPolynomial_2 d (V.p x)) {f : X → ℂ}
    (hf : V.OpensDifferentiableAtToMulData f) : W.OpensDifferentiableAtToMulData f := by
  intro O σ ⟨hO, cardInProof_127, hσ⟩
  have hS : V.IsOpenDifferentiableOnCondition (aevalEqPolynomial_2 d ⁻¹' O) (σ ∘ aevalEqPolynomial_2 d) := by
    refine ⟨hO.preimage (differentiableInProof_14 d).continuous,
      cardInProof_127.comp (differentiableInProof_14 d).continuous.continuousOn (fun η hη => hη), fun η hη => ?_⟩
    obtain ⟨h1, h2⟩ := hσ _ hη
    refine ⟨mvPowerSeriesPderiv ▸ h1, ?_⟩
    rw [hp] at h2
    have h3 := congrArg (aevalEqPolynomial_2 d⁻¹) h2
    simpa [Function.comp, sliceEq hd] using h3
  have h := (hf _ _ hS).comp (differentiableInProof_14 d⁻¹).differentiableOn
    (fun ξ hξ => by simpa [Set.mem_preimage, sliceEq_2 hd] using hξ)
  refine h.congr fun ξ _ => ?_
  simp [Function.comp, sliceEq_2 hd]

lemma eNNRealIdentity_28 {X : Type} {m : ℕ} (V W : SpaceMvPolynomialIsCoveringMapOnData X m) {d : Fin m → ℝ}
    (hd : ∀ i, d i ≠ 0) (mvPowerSeriesPderiv : W.Ω = V.Ω) (hp : ∀ x, W.p x = aevalEqPolynomial_2 d (V.p x)) (g : X → ℝ≥0∞) :
    W.eNNRealLeMetric g = ENNReal.ofReal |(LinearMap.det (spaceInProof_19 d⁻¹))⁻¹| * V.eNNRealLeMetric g := by
  have hSLeUniv : ∀ ξ, W.detLogIff ξ = V.detLogIff (aevalEqPolynomial_2 d⁻¹ ξ) := by
    intro ξ; ext x
    simp only [SpaceMvPolynomialIsCoveringMapOnData.detLogIff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, mvPowerSeriesPderiv, hp]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← h2, sliceEq hd]⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2, sliceEq_2 hd]⟩
  have hd' : ∀ i, (d⁻¹) i ≠ 0 := fun i => by simp [hd i]
  have hdetImpl : LinearMap.det (spaceInProof_19 d⁻¹) ≠ 0 := by
    rw [linearMapEqProd]
    exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hd' i)
  set Φ : Space m → ℝ≥0∞ := fun η => ∑' x : V.detLogIff η, g x with hΦ
  have h1 : W.eNNRealLeMetric g = ∫⁻ ξ, Φ (aevalEqPolynomial_2 d⁻¹ ξ) := by
    unfold SpaceMvPolynomialIsCoveringMapOnData.eNNRealLeMetric; congr 1; funext ξ; rw [hSLeUniv ξ]
  have h2 : ∫⁻ ξ, Φ (aevalEqPolynomial_2 d⁻¹ ξ) =
      ∫⁻ η, Φ η ∂(Measure.map (mvPolynomialSupport_2 d⁻¹ hd').toMeasurableEquiv volume) :=
    (lintegral_map_equiv Φ (mvPolynomialSupport_2 d⁻¹ hd').toMeasurableEquiv).symm
  have h3 : Measure.map (mvPolynomialSupport_2 d⁻¹ hd').toMeasurableEquiv (volume : Measure (Space m)) =
      Measure.map (spaceInProof_19 d⁻¹) volume := by
    congr 1
  rw [h1, h2, h3, Measure.map_linearMap_addHaar_eq_smul_addHaar _ hdetImpl, lintegral_smul_measure,
    smul_eq_mul]
  rfl

lemma linearMapIdentity_60 (n : ℕ) (δ : ℝ) :
    LinearMap.det (spaceInProof_19 (ddImpl n δ)⁻¹) = LinearMap.det (spaceInProof_19 (fun _ : Fin n => δ)⁻¹) := by
  rw [linearMapEqProd, linearMapEqProd, Fin.prod_univ_succ]
  simp [ddImpl]

variable {X : Type} [TopologicalSpace X] {m : ℕ}

lemma liminfBound_2 (l : ModelCondition) {U : SpaceMvPolynomialIsCoveringMapOnData X m} (hU : U.MvPolynomialEvalCondition) (h : ℕ → X → ℝ≥0∞)
    (hc : ∀ j, ContinuousOn (h j) U.Ω) (H : X → ℝ≥0∞)
    (hH : ∀ x ∈ U.Ω, Tendsto (fun j => h j x) atTop (𝓝 (H x))) :
    U.eNNRealLeMetric H ≤ liminf (fun j => U.eNNRealLeMetric (h j)) atTop := by
  let _ : MeasurableSpace U.Ω := borel U.Ω
  have _ : BorelSpace U.Ω := ⟨rfl⟩
  obtain ⟨-, -, -, hμ⟩ := (l.mass m X U hU).1
  obtain ⟨μ, -, -, hENNRealGt⟩ := hμ
  have hmeas : ∀ j, Measurable (U.Ω.domRestrict (h j)) := fun j => (hc j).domRestrict.measurable
  have hHeq : U.Ω.domRestrict H = fun x => liminf (fun j => h j x.1) atTop := by
    funext x; exact ((hH x.1 x.2).liminf_eq).symm
  have hCoeffEqZero : Measurable (U.Ω.domRestrict H) := by
    rw [hHeq]; exact Measurable.liminf hmeas
  rw [(hENNRealGt H hCoeffEqZero).2]
  have hj : ∀ j, U.eNNRealLeMetric (h j) = ∫⁻ x, h j x.1 ∂μ := fun j => (hENNRealGt _ (hmeas j)).2
  simp_rw [hj]
  have hfunImpl : (fun x : U.Ω => H x.1) = fun x => liminf (fun j => h j x.1) atTop := hHeq
  rw [hfunImpl]
  exact lintegral_liminf_le' fun j => (hmeas j).aemeasurable

lemma valueEqZero_987 (l : ModelCondition) {U : SpaceMvPolynomialIsCoveringMapOnData X m} (hU : U.MvPolynomialEvalCondition) (G : X → ℂ) (w : X → ℝ)
    (hG : ContinuousOn G U.Ω) (hw : ContinuousOn w U.Ω) (hw0 : ∀ x ∈ U.Ω, 0 < w x)
    (h : U.eNNRealLeMetric (fun x => ENNReal.ofReal (‖G x‖ ^ 2 * w x)) = 0) : ∀ x ∈ U.Ω, G x = 0 := by
  intro x hx
  let _ : MeasurableSpace U.Ω := borel U.Ω
  have _ : BorelSpace U.Ω := ⟨rfl⟩
  obtain ⟨-, -, -, hμ⟩ := (l.mass m X U hU).1
  obtain ⟨μ, -, hpos, hENNRealGt⟩ := hμ
  have hgcImpl : ContinuousOn (fun x => ENNReal.ofReal (‖G x‖ ^ 2 * w x)) U.Ω :=
    ENNReal.continuous_ofReal.comp_continuousOn ((hG.norm.pow 2).mul hw)
  have hcont := hgcImpl.domRestrict
  rw [(hENNRealGt _ hcont.measurable).2] at h
  have h0 := (lintegral_eq_zero_iff hcont.measurable).1 h
  have h1 := (Continuous.ae_eq_iff_eq μ hcont continuous_const).1 h0
  have hx0 : ENNReal.ofReal (‖G x‖ ^ 2 * w x) = 0 := congrFun h1 ⟨x, hx⟩
  rw [ENNReal.ofReal_eq_zero] at hx0
  have hw1 := hw0 x hx
  have : ‖G x‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖G x‖]
  have : ‖G x‖ = 0 := by nlinarith [norm_nonneg (G x)]
  exact norm_eq_zero.1 this

lemma sumLeSumOfSubsetOfNonnegLogNonnegLe {Y : Type} {k : ℕ} (V : SpaceMvPolynomialIsCoveringMapOnData Y k) {g g' : Y → ℝ≥0∞} (h : ∀ x ∈ V.Ω, g x ≤ g' x) :
    V.eNNRealLeMetric g ≤ V.eNNRealLeMetric g' :=
  lintegral_mono fun _ => ENNReal.tsum_le_tsum fun x => h x.1 x.2.1

lemma mulIdentity_92 {Y : Type} {k : ℕ} (V : SpaceMvPolynomialIsCoveringMapOnData Y k) (a : ℝ≥0∞) (ha : a ≠ ⊤) (g : Y → ℝ≥0∞) :
    V.eNNRealLeMetric (fun x => a * g x) = a * V.eNNRealLeMetric g := by
  unfold SpaceMvPolynomialIsCoveringMapOnData.eNNRealLeMetric
  simp_rw [ENNReal.tsum_mul_left]
  exact lintegral_const_mul' a _ ha

end sliceInProof_9

namespace sliceInProof_9

variable {X : Type} [TopologicalSpace X]

lemma matrixNeZero_3 {m : ℕ} {d : Fin m → ℝ} (hd : ∀ i, d i ≠ 0) : LinearMap.det (spaceInProof_19 d) ≠ 0 := by
  have h : spaceInProof_19 d ∘ₗ spaceInProof_19 d⁻¹ = LinearMap.id :=
    LinearMap.ext fun ξ => by simp [spaceIdentity_18, sliceEq_2 hd]
  intro h0
  have := congrArg LinearMap.det h
  rw [LinearMap.det_comp, h0, zero_mul, LinearMap.det_id] at this
  exact zero_ne_one this

lemma valueNonneg_9 {k : ℕ} (v : Space k) : 0 ≤ detIdentity v := Finset.sum_nonneg fun _ _ => by positivity

lemma consMvPolynomial_4 (l : ModelCondition) {k : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X k} (hU : U.MvPolynomialEvalCondition) : U.LinearIndependentCondition U.α := by
  refine ⟨k + 1, (Fin.cons (fun _ : X => (1 : ℂ)) (fun (i : Fin k) (x : X) => U.p x i) :
    Fin (k + 1) → X → ℂ), ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using (l.detIdentityZeroLeOne k X U hU).1 (MvPolynomial.C 1)
    · simpa using (l.detIdentityZeroLeOne k X U hU).1 (MvPolynomial.X j)
  · intro x _
    have h : Arithmetic.MilnorWood.sNeMass (Fin.cons (fun _ : X => (1 : ℂ))
        (fun (i : Fin k) (x : X) => U.p x i) : Fin (k + 1) → X → ℂ) x = 1 + detIdentity (U.p x) := by
      simp [Arithmetic.MilnorWood.sNeMass, detIdentity, Fin.sum_univ_succ]
    refine ⟨by rw [h]; linarith [valueNonneg_9 (U.p x)], by rw [h]; rfl⟩

def derivMemW {n : ℕ} (δ : ℝ) (ξ : Space (n + 1)) : ℝ := ((1 + detIdentity (aevalEqPolynomial_2 (ddImpl n δ) ξ)) ^ 2)⁻¹

lemma continuousGt_32 (n : ℕ) (i : Fin (n + 1)) : Continuous fun δ : ℝ => ddImpl n δ i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [ddImpl] using continuous_const
  · simpa [ddImpl] using continuous_id'

lemma continuousGt_34 (n : ℕ) : Continuous fun q : ℝ × Space (n + 1) => derivMemW q.1 q.2 := by
  unfold derivMemW detIdentity aevalEqPolynomial_2
  refine Continuous.inv₀ ?_ (fun q => ?_)
  · refine (continuous_const.add (continuous_finsetSum _ fun i _ => ?_)).pow 2
    exact ((Complex.continuous_ofReal.comp ((continuousGt_32 n i).comp continuous_fst)).mul
      ((continuous_apply i).comp continuous_snd)).norm.pow 2
  · positivity

lemma ofFnZeroEq {n : ℕ} (ξ : Space (n + 1)) : derivMemW 0 ξ = ((1 + ‖ξ 0‖ ^ 2) ^ 2)⁻¹ := by
  unfold derivMemW detIdentity aevalEqPolynomial_2
  simp [Fin.sum_univ_succ, ddImpl]

lemma succIdentity_2 {n : ℕ} (ξ : Space (n + 1)) : derivMemW 1 ξ = ((1 + detIdentity ξ) ^ 2)⁻¹ := by
  have : aevalEqPolynomial_2 (ddImpl n 1) ξ = ξ := by
    funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [aevalEqPolynomial_2, ddImpl]
  rw [derivMemW, this]

lemma succIdentityUnfoldLe {n : ℕ} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (ξ : Space (n + 1)) : derivMemW 1 ξ ≤ derivMemW δ ξ := by
  rw [succIdentity_2]; unfold derivMemW
  have hle : detIdentity (aevalEqPolynomial_2 (ddImpl n δ) ξ) ≤ detIdentity ξ := by
    unfold detIdentity aevalEqPolynomial_2
    refine Finset.sum_le_sum fun i _ => ?_
    have hdi : |ddImpl n δ i| ≤ 1 := by
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [ddImpl]
      · simp [ddImpl, abs_of_nonneg h0, h1]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    have := sq_nonneg ‖ξ i‖
    have h2 : |ddImpl n δ i| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (ddImpl n δ i)]
    nlinarith
  have := valueNonneg_9 (aevalEqPolynomial_2 (ddImpl n δ) ξ)
  apply inv_anti₀ (by positivity)
  exact pow_le_pow_left₀ (by positivity) (by linarith) 2

lemma valuePos_10 {n : ℕ} (δ : ℝ) (ξ : Space (n + 1)) : 0 < derivMemW δ ξ := by
  unfold derivMemW; have := valueNonneg_9 (aevalEqPolynomial_2 (ddImpl n δ) ξ)
  positivity

lemma charpolyIdentityEqENNReal {Y : Type} {k : ℕ} (V : SpaceMvPolynomialIsCoveringMapOnData Y k) {ι : Type} [Fintype ι] (g : ι → Y → ℂ) (m : ℕ)
    (x : Y) : V.charpolyIdentity g 0 m x = ENNReal.ofReal (((1 + detIdentity (V.p x)) ^ m)⁻¹) := by
  unfold SpaceMvPolynomialIsCoveringMapOnData.charpolyIdentity
  have := valueNonneg_9 (V.p x)
  rw [neg_zero, ENNReal.rpow_zero, one_mul, ENNReal.ofReal_inv_of_pos (by positivity)]

lemma charpolyIdentityLeOne {Y : Type} {k : ℕ} (V : SpaceMvPolynomialIsCoveringMapOnData Y k) {ι : Type} [Fintype ι] (g : ι → Y → ℂ)
    (m : ℕ) (x : Y) : V.charpolyIdentity g 0 m x ≤ 1 := by
  rw [charpolyIdentityEqENNReal]
  have := valueNonneg_9 (V.p x)
  exact ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)))

lemma eNNRealIdentity_8 (z : ℂ) (w : ℝ) :
    ‖z‖ₑ ^ 2 * ENNReal.ofReal w = ENNReal.ofReal (‖z‖ ^ 2 * w) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

lemma expEqPow_16 {a : ℝ} (ha : 0 < a) : Real.exp (-(2 * Real.log a)) = (a ^ 2)⁻¹ := by
  rw [Real.exp_neg, show 2 * Real.log a = Real.log (a ^ 2) by rw [Real.log_pow]; norm_num,
    Real.exp_log (by positivity)]

lemma polynomialIdentity_2 (x : EtaleCoordinatesCoordConstPrimesData) {n : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)} (t : ℂ) (hU : U.MvPolynomialEvalCondition)
    (hΔ : (U.slice (Pi.single 0 t)).Δ ≠ 0) (f : X → ℂ) (hf : f ∈ (U.slice (Pi.single 0 t)).countableLeIntermediateField 0) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ F, U.OpensDifferentiableAtToMulData F ∧ (∀ x ∉ U.Ω, F x = 0) ∧
      EqOn F f (U.slice (Pi.single 0 t)).Ω ∧
      U.eNNRealLeMetric (fun x => ENNReal.ofReal (‖F x‖ ^ 2 * derivMemW δ (U.p x))) ≤ K := by
  obtain ⟨C, hC⟩ := x n
  obtain ⟨hfh, rEqZero, hfm⟩ := hf
  have hSliceEqBy : (U.slice (Pi.single 0 t)).eNNRealLeMetric (fun x => ‖f x‖ₑ ^ 2) < ⊤ := by
    simpa using hfm
  refine ⟨C * ENNReal.ofReal (1 + detIdentity (Pi.single 0 t : Space (n + 1))) *
    (U.slice (Pi.single 0 t)).eNNRealLeMetric (fun x => ‖f x‖ₑ ^ 2), ?_, ?_⟩
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) hSliceEqBy.ne
  intro δ hδ hδ1
  have hd : ∀ i, ddImpl n δ i ≠ 0 := valueNeZero_558 hδ.ne'
  have hd' : ∀ _ : Fin n, δ ≠ 0 := fun _ => hδ.ne'
  have hVs : (idealMemAdjoin U (ddImpl n δ)).MvPolynomialEvalCondition := mvPolynomialEval_38 U hd hU
  have hSliceNeNe : ((idealMemAdjoin U (ddImpl n δ)).slice (Pi.single 0 t)).Δ ≠ 0 := sliceNeZero_2 U t hδ.ne' hΔ
  have hmem : f ∈ ((idealMemAdjoin U (ddImpl n δ)).slice (Pi.single 0 t)).specialisesLeLogHeight
      (((idealMemAdjoin U (ddImpl n δ)).slice (Pi.single 0 t)).charpolyIdentity (fun i : Empty => i.elim) 0 1) := by
    refine ⟨preimageDifferentiable _ _ hd' (sliceIdentity_17 U t δ) (sliceIdentity_7 U t δ) hfh, ?_, ?_⟩
    · intro x hx; exact rEqZero x (by rwa [sliceIdentity_17] at hx)
    · rw [eNNRealIdentity_28 (U.slice (Pi.single 0 t)) _ hd' (sliceIdentity_17 U t δ) (sliceIdentity_7 U t δ)]
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lt_of_le_of_lt (sumLeSumOfSubsetOfNonnegLogNonnegLe _ fun x _ => ?_) hSliceEqBy)
      calc ‖f x‖ₑ ^ 2 *
            ((idealMemAdjoin U (ddImpl n δ)).slice (Pi.single 0 t)).charpolyIdentity (fun i : Empty => i.elim) 0 1 x
          ≤ ‖f x‖ₑ ^ 2 * 1 := by gcongr; exact charpolyIdentityLeOne _ _ _ _
        _ = ‖f x‖ₑ ^ 2 := mul_one _
  obtain ⟨F, hF, hFeqImpl, modelInProof_49⟩ := hC X (idealMemAdjoin U (ddImpl n δ)) (Pi.single 0 t) Empty (fun i => i.elim) 0 1
    hVs hSliceNeNe (fun i => i.elim) le_rfl le_rfl f hmem
  refine ⟨F, ?_, hF.2.1, ?_, ?_⟩
  · exact preimageDifferentiable (idealMemAdjoin U (ddImpl n δ)) U (d := (ddImpl n δ)⁻¹) (fun i => inv_ne_zero (hd i)) rfl
      (fun x => (sliceEq hd _).symm) hF.1
  · intro x hx; exact hFeqImpl (by rwa [sliceIdentity_17])
  · rw [eNNRealIdentity_28 U (idealMemAdjoin U (ddImpl n δ)) hd rfl (fun x => rfl),
      eNNRealIdentity_28 (U.slice (Pi.single 0 t)) _ hd' (sliceIdentity_17 U t δ) (sliceIdentity_7 U t δ), linearMapIdentity_60] at modelInProof_49
    have hValueNonneg_22 : ENNReal.ofReal |(LinearMap.det (spaceInProof_19 (fun _ : Fin n => δ)⁻¹))⁻¹| ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact abs_pos.2 (inv_ne_zero (matrixNeZero_3 fun i => inv_ne_zero (hd' i)))
    have hint : U.eNNRealLeMetric (fun x => ENNReal.ofReal (‖F x‖ ^ 2 * derivMemW δ (U.p x))) =
        U.eNNRealLeMetric (fun x => ‖F x‖ₑ ^ 2 *
          (idealMemAdjoin U (ddImpl n δ)).charpolyIdentity (fun i : Empty => i.elim) 0 (1 + 1) x) := by
      congr 1; funext x; rw [charpolyIdentityEqENNReal, eNNRealIdentity_8]; rfl
    rw [hint]
    refine (ENNReal.mul_le_mul_iff_right hValueNonneg_22 ENNReal.ofReal_ne_top).1 (modelInProof_49.trans ?_)
    rw [mul_left_comm]
    gcongr
    refine sumLeSumOfSubsetOfNonnegLogNonnegLe _ fun x _ => ?_
    calc ‖f x‖ₑ ^ 2 * ((idealMemAdjoin U (ddImpl n δ)).slice (Pi.single 0 t)).charpolyIdentity (fun i : Empty => i.elim) 0 1 x
        ≤ ‖f x‖ₑ ^ 2 * 1 := by gcongr; exact charpolyIdentityLeOne _ _ _ _
      _ = ‖f x‖ₑ ^ 2 := mul_one _


lemma rangeEqIdeal : ModelConditionCondition_39 := by
  intro l x n X _ U t hU hΔ f hf
  obtain ⟨K, hK, hstepImpl⟩ := polynomialIdentity_2 x t hU hΔ f hf
  have hδ : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 1) ∧ 1 / ((k : ℝ) + 1) ≤ 1 := fun k =>
    ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]⟩
  choose AlgebraicIndependentCardCondition isHomogeneousInProof_97 hF0 hFeqImpl monicInProof_34 using fun k : ℕ => hstepImpl _ (hδ k).1 (hδ k).2
  have hContinuousOnEqFderivIdentity : ContinuousOn U.p U.Ω := (l.fderivIdentity_2 _ X U hU).1
  have hContinuousOnIdentity_15 : ∀ δ, ContinuousOn (fun x => derivMemW δ (U.p x)) U.Ω := fun δ =>
    ((continuousGt_34 n).comp (continuous_const.prodMk continuous_id)).comp_continuousOn hContinuousOnEqFderivIdentity
  let φ : X → ℝ := (2 : ℝ) • U.α
  have primeFactorsInProof_6 : U.ContinuousOnClosedBallCondition φ := Submodule.smul_mem _ _ (Submodule.subset_span (consMvPolynomial_4 l hU))
  obtain ⟨hfin, -⟩ := (l.sliceInProof _ X U hU).2 φ primeFactorsInProof_6
  have hexpImpl : ∀ x, Real.exp (-φ x) = derivMemW 1 (U.p x) := fun x => by
    have := valueNonneg_9 (U.p x)
    rw [succIdentity_2]
    exact expEqPow_16 (by positivity)
  have hContinuousOnEqBy_8 : ContinuousOn (fun x => ENNReal.ofReal (Real.exp (-φ x))) U.Ω := by
    simp_rw [hexpImpl]; exact ENNReal.continuous_ofReal.comp_continuousOn (hContinuousOnIdentity_15 1)
  have hByIdentity_467 : ∀ v ∈ Submodule.span ℂ (U.countableLeIntermediateField φ), v ∈ U.countableLeIntermediateField φ := by
    intro v hvImpl
    have h1 := (l.mass _ X U hU).2.1 _ hContinuousOnEqBy_8
    have h2 : v ∈ (Submodule.span ℂ (U.specialisesLeLogHeight fun x => ENNReal.ofReal (Real.exp (-φ x))) :
      Set (X → ℂ)) := hvImpl
    rw [h1] at h2; exact h2
  have hENNRealIdentity_14 : ∀ F : X → ℂ, U.eNNRealLeMetric (fun x => ‖F x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) =
      U.eNNRealLeMetric (fun x => ENNReal.ofReal (‖F x‖ ^ 2 * derivMemW 1 (U.p x))) := fun F => by
    congr 1; funext x; rw [hexpImpl, eNNRealIdentity_8]
  have hle1 : ∀ (k : ℕ) (F : X → ℂ), U.eNNRealLeMetric (fun x => ENNReal.ofReal (‖F x‖ ^ 2 * derivMemW 1 (U.p x))) ≤
      U.eNNRealLeMetric (fun x => ENNReal.ofReal (‖F x‖ ^ 2 * derivMemW (1 / ((k : ℝ) + 1)) (U.p x))) := fun k F =>
    sumLeSumOfSubsetOfNonnegLogNonnegLe _ fun x _ => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (succIdentityUnfoldLe (hδ k).1.le (hδ k).2 _) (sq_nonneg _))
  have hFW : ∀ k, AlgebraicIndependentCardCondition k ∈ Submodule.span ℂ (U.countableLeIntermediateField φ) := fun k =>
    Submodule.subset_span ⟨isHomogeneousInProof_97 k, hF0 k, by
      rw [hENNRealIdentity_14]; exact lt_of_le_of_lt ((hle1 k _).trans (monicInProof_34 k)) hK.lt_top⟩
  let B := Module.finBasis ℂ (Submodule.span ℂ (U.countableLeIntermediateField φ))
  let G : (Fin (Module.finrank ℂ (Submodule.span ℂ (U.countableLeIntermediateField φ))) → ℂ) → X → ℂ :=
    fun c x => ∑ i, c i * (B i : X → ℂ) x
  have branchInProof_26 : ∀ c, G c = ((B.equivFun.symm c : Submodule.span ℂ (U.countableLeIntermediateField φ)) : X → ℂ) := by
    intro c; funext x; simp [G, Module.Basis.equivFun_symm_apply, Finset.sum_apply]
  have hEquivFunIdentity : ∀ c, G c ∈ U.countableLeIntermediateField φ := fun c => branchInProof_26 c ▸ hByIdentity_467 _ (B.equivFun.symm c).2
  have hContinuousOnEqBy_2 : ∀ c, ContinuousOn (G c) U.Ω := fun c =>
    (l.fderivIdentity_2 _ X U hU).2.2.2.2.2.1 _ (hEquivFunIdentity c).1
  have hEvalNeZero : ∀ x, Continuous fun c => G c x := fun x =>
    continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
  have hContinuousOnIdentity_12 : ∀ c δ, ContinuousOn (fun x => ENNReal.ofReal (‖G c x‖ ^ 2 * derivMemW δ (U.p x))) U.Ω :=
    fun c δ => ENNReal.continuous_ofReal.comp_continuousOn (((hContinuousOnEqBy_2 c).norm.pow 2).mul (hContinuousOnIdentity_15 δ))
  let cF : ℕ → Fin (Module.finrank ℂ (Submodule.span ℂ (U.countableLeIntermediateField φ))) → ℂ :=
    fun k => B.equivFun ⟨AlgebraicIndependentCardCondition k, hFW k⟩
  have errInProof_15 : ∀ k, G (cF k) = AlgebraicIndependentCardCondition k := by intro k; rw [branchInProof_26]; simp [cF]
  let maxInProof_2 : (Fin (Module.finrank ℂ (Submodule.span ℂ (U.countableLeIntermediateField φ))) → ℂ) → ℝ≥0∞ :=
    fun c => U.eNNRealLeMetric fun x => ENNReal.ofReal (‖G c x‖ ^ 2 * derivMemW 1 (U.p x))
  have hMaxIdentity_48 : ∀ k, maxInProof_2 (cF k) ≤ K := fun k => by
    simp only [maxInProof_2]; rw [errInProof_15]; exact (hle1 k _).trans (monicInProof_34 k)
  have hMaxEqENNReal : ∀ (r : ℝ) c, maxInProof_2 ((r : ℂ) • c) = ENNReal.ofReal (r ^ 2) * maxInProof_2 c := by
    intro r c
    simp only [maxInProof_2]
    rw [← mulIdentity_92 _ _ ENNReal.ofReal_ne_top]
    congr 1; funext x
    rw [← ENNReal.ofReal_mul (sq_nonneg r)]
    congr 1
    have : G ((r : ℂ) • c) x = r * G c x := by
      simp only [G, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_assoc]
  have hGinj : ∀ c, (∀ x ∈ U.Ω, G c x = 0) → c = 0 := by
    intro c hc
    have h0 : G c = 0 := funext fun x => by
      by_cases hx : x ∈ U.Ω
      · exact hc x hx
      · exact (hEquivFunIdentity c).2.1 x hx
    rw [branchInProof_26] at h0
    have : B.equivFun.symm c = 0 := Subtype.ext h0
    have h3 := congrArg B.equivFun this
    rwa [LinearEquiv.apply_symm_apply, map_zero] at h3
  have hlowImpl : ∃ lam > (0 : ℝ), ∀ u ∈ sphere (0 : Fin (Module.finrank ℂ
      (Submodule.span ℂ (U.countableLeIntermediateField φ))) → ℂ) 1, ENNReal.ofReal lam ≤ maxInProof_2 u := by
    by_contra hcon
    push Not at hcon
    choose u hu hlt using fun j : ℕ => hcon (1 / ((j : ℝ) + 1)) (by positivity)
    obtain ⟨u0, hu0, ψ, hψ, hlim⟩ := (isCompact_sphere _ 1).tendsto_subseq hu
    have hENNRealEqBy := liminfBound_2 l hU (fun j x => ENNReal.ofReal (‖G (u (ψ j)) x‖ ^ 2 * derivMemW 1 (U.p x)))
      (fun j => hContinuousOnIdentity_12 _ 1) (fun x => ENNReal.ofReal (‖G u0 x‖ ^ 2 * derivMemW 1 (U.p x)))
      (fun x _ => ENNReal.tendsto_ofReal
        (((((hEvalNeZero x).tendsto u0).comp hlim).norm.pow 2).mul_const _))
    have hz : maxInProof_2 u0 = 0 := by
      refine le_antisymm ?_ bot_le
      refine ge_of_tendsto' (f := fun J : ℕ => ENNReal.ofReal (1 / ((J : ℝ) + 1)))
        (by simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat) fun J => ?_
      refine hENNRealEqBy.trans (Filter.liminf_le_of_frequently_le' (Filter.Eventually.frequently ?_))
      filter_upwards [Filter.eventually_ge_atTop J] with j hj
      refine (hlt (ψ j)).le.trans (ENNReal.ofReal_le_ofReal ?_)
      have : (J : ℝ) ≤ ψ j := by exact_mod_cast hj.trans (hψ.id_le j)
      gcongr
    have h0 := hGinj u0 (valueEqZero_987 l hU (G u0) (fun x => derivMemW 1 (U.p x)) (hContinuousOnEqBy_2 u0) (hContinuousOnIdentity_15 1)
      (fun x _ => valuePos_10 _ _) hz)
    rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hu0
    exact zero_ne_one hu0
  obtain ⟨lam, hlam, hZModIdentity_17⟩ := hlowImpl
  have hbdImpl : ∀ k, cF k ∈ closedBall (0 : Fin (Module.finrank ℂ
      (Submodule.span ℂ (U.countableLeIntermediateField φ))) → ℂ) (Real.sqrt (K.toReal / lam)) := by
    intro k
    rw [mem_closedBall_zero_iff]
    by_cases h0 : cF k = 0
    · rw [h0, norm_zero]; exact Real.sqrt_nonneg _
    have hn : 0 < ‖cF k‖ := norm_pos_iff.2 h0
    have hu : ((‖cF k‖⁻¹ : ℝ) : ℂ) • cF k ∈ sphere (0 : Fin (Module.finrank ℂ
        (Submodule.span ℂ (U.countableLeIntermediateField φ))) → ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
        abs_norm, inv_mul_cancel₀ hn.ne']
    have h1 := (hZModIdentity_17 _ hu).trans_eq (hMaxEqENNReal _ _)
    have h2 : ENNReal.ofReal lam ≤ ENNReal.ofReal (‖cF k‖⁻¹ ^ 2 * K.toReal) := by
      refine h1.trans ?_
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hK]
      gcongr
      exact hMaxIdentity_48 k
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    rw [Real.le_sqrt' hn, le_div_iff₀ hlam]
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖cF k‖)
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hn.ne', one_pow, one_mul] at h3
    linarith
  obtain ⟨c0, -, ψ, hψ, hlim⟩ := tendsto_subseq_of_bounded isBounded_closedBall hbdImpl
  refine ⟨G c0, ⟨(hEquivFunIdentity c0).1, (hEquivFunIdentity c0).2.1, ?_⟩, ?_⟩
  · have hTendstoGtAtTop_3 : ∀ ξ : Space (n + 1), Tendsto (fun j => derivMemW (1 / ((ψ j : ℝ) + 1)) ξ) atTop
        (𝓝 (derivMemW 0 ξ)) := fun ξ =>
      (((continuousGt_34 n).comp (continuous_id.prodMk continuous_const)).tendsto 0).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop)
    have hENNRealEqBy := liminfBound_2 l hU
      (fun j x => ENNReal.ofReal (‖G (cF (ψ j)) x‖ ^ 2 * derivMemW (1 / ((ψ j : ℝ) + 1)) (U.p x)))
      (fun j => hContinuousOnIdentity_12 _ _) (fun x => ENNReal.ofReal (‖G c0 x‖ ^ 2 * derivMemW 0 (U.p x)))
      (fun x _ => ENNReal.tendsto_ofReal
        (((((hEvalNeZero x).tendsto c0).comp hlim).norm.pow 2).mul (hTendstoGtAtTop_3 (U.p x))))
    have hle : U.eNNRealLeMetric (fun x => ENNReal.ofReal (‖G c0 x‖ ^ 2 * derivMemW 0 (U.p x))) ≤ K :=
      hENNRealEqBy.trans (Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun j => by
        simp only [errInProof_15]; exact monicInProof_34 (ψ j)))
    refine lt_of_eq_of_lt ?_ (hle.trans_lt hK.lt_top)
    congr 1; funext x
    dsimp only
    rw [ofFnZeroEq, ← eNNRealIdentity_8, expEqPow_16 (by positivity)]
  · intro x hx
    have h1 : Tendsto (fun j => G (cF (ψ j)) x) atTop (𝓝 (G c0 x)) :=
      ((hEvalNeZero x).tendsto c0).comp hlim
    have h2 : (fun j => G (cF (ψ j)) x) = fun _ => f x := funext fun j => by
      rw [errInProof_15]; exact hFeqImpl _ hx
    rw [h2] at h1
    exact (tendsto_nhds_unique tendsto_const_nhds h1).symm

end sliceInProof_9

theorem sliceInProof_9 : ModelConditionCondition_39 := by
  open sliceInProof_9 in exact rangeEqIdeal

end Arithmetic.MilnorWood.FormsL2Norm
