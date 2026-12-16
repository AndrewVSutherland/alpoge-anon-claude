module

public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.MatrixIdentity

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework

section Chain
variable {α : Type*} [PartialOrder α] {s : ℝ → α} (anti : Antitone s) (fin : (range s).Finite)
include anti fin

theorem measurableGt_15 {β : Type*} [MeasurableSpace β] (χ : α → β) :
    Measurable fun a => χ (s a) := by
  intro t _
  have e : (fun a => χ (s a)) ⁻¹' t = ⋃ v ∈ range s ∩ χ ⁻¹' t, s ⁻¹' {v} := by ext a; simp
  rw [e]
  exact (fin.subset inter_subset_left).measurableSet_biUnion fun v _ =>
    (ordConnected_preimage (⟨OrderDual.toDual ∘ s, anti⟩ : ℝ →o αᵒᵈ)
      (s := {OrderDual.toDual v})).measurableSet

theorem integrableGtSub {T B : α} {lo hi : ℝ} (low : ∀ a ≤ lo, s a = T)
    (high : ∀ a ≥ hi, s a = B)
    (χ : α → ℝ) (h₀ : χ B = 0) : Integrable fun a => χ (s a) - if a ≤ 0 then χ T else 0 := by
  obtain ⟨C, hC⟩ := (fin.image fun v => ‖χ v‖).bddAbove
  refine (Measure.integrableOn_of_bounded (M := C + ‖χ T‖) measure_Icc_lt_top.ne
    ((measurableGt_15 anti fin χ).sub (Measurable.ite measurableSet_Iic measurable_const
      measurable_const)).aestronglyMeasurable (ae_of_all _ fun a => (norm_sub_le _ _).trans
      (add_le_add (hC (mem_image_of_mem _ (mem_range_self a)))
        (by dsimp only; split_ifs <;> simp))))
    |>.integrable_of_forall_notMem_eq_zero (s := Icc (min lo 0) (max hi 0)) fun a ha => ?_
  have := low a
  have := high a
  grind [Pi.sub_apply]
end Chain

namespace L2Filtration
open RadialMetricAction RealValuedLattice
variable {L : Type*} [CompleteRankLattice L]

theorem degIdentity_2 {deg : L → ℝ} {x : L2Filtration L}
    (int : Integrable fun a => deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) :
    integratedDegree deg x = ∫ a, (deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) := by
  rw [integratedDegree, ← integral_add_compl measurableSet_Iic int, compl_Iic, add_comm]
  congr 1 <;> exact setIntegral_congr_fun (by simp) fun a ha => by grind

theorem LowStepFtopData.tailLeENNReal {x : L2Filtration L} {R : ℝ} (hR : LowStepFtopData x R) (hRNonneg : 0 ≤ R)
    (hx : (range x.step).Finite)
    (χ : L → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) {c : ℝ} (h : ∀ a, χ (x.step a) ≤ c) :
    ∫ a, χ (x.step a) ≤ 2 * R * c := by
  have hb a : χ (x.step a) ≤ (Ioc (-R) R).indicator (fun _ => c) a := by
    have := hR.low a
    have := hR.high a
    grind [indicator_apply]
  refine (integral_mono (integrableGtStep_3 hx χ h₀ h₁)
    ((integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc)
    hb).trans_eq ?_
  simp [integral_indicator_const _ measurableSet_Ioc, hRNonneg, two_mul, add_mul]

private theorem tendstoGtStep_17 {ι : Type*} {l : Filter ι} {x : L2Filtration L}
    (hx : (range x.step).Finite) (χ : ι → L → ℝ) (h₀ : ∀ i, χ i ⊥ = 0)
    (lim : ∀ S, Tendsto (χ · S) l (𝓝 0)) :
    Tendsto (fun i => ∫ a, (χ i (x.step a) - if a ≤ 0 then χ i ⊤ else 0)) l (𝓝 0) := by
  obtain ⟨R, hR⟩ := existsHxStep hx
  refine squeeze_zero_norm
    (a := fun i => volume.real (Icc (-R : ℝ) R) • (2 * ∑ S ∈ hx.toFinset, ‖χ i S‖))
    (fun i => (norm_integral_le_of_norm_le ((integrableOn_const measure_Icc_lt_top.ne)
      |>.integrable_indicator measurableSet_Icc) (ae_of_all _ fun a => ?_)).trans_eq
      (integral_indicator_const _ measurableSet_Icc))
    (by simpa using ((tendsto_finsetSum hx.toFinset fun S _ => (lim S).norm).const_mul 2)
          |>.const_smul (volume.real (Icc (-R : ℝ) R)))
  have hS {S} (h : S ∈ range x.step) : ‖χ i S‖ ≤ ∑ S ∈ hx.toFinset, ‖χ i S‖ :=
    Finset.single_le_sum (fun _ _ => norm_nonneg _) (hx.mem_toFinset.2 h)
  have := hS (mem_range_self a)
  have := hS ⟨-R - 1, hR.low _ (by linarith [R.coe_nonneg])⟩
  have := hR.low a
  have := hR.high a
  have := norm_sub_le (χ i (x.step a)) (χ i ⊤)
  grind [indicator_apply, R.coe_nonneg, norm_nonneg, sub_zero, sub_self, norm_zero]

theorem tendstoGtLam_8 {ι : Type*} {l : Filter ι} {x : L2Filtration L} (hx : (range x.step).Finite)
    (χ : ι → L → ℝ)
    (h₀ : ∀ i, χ i ⊥ = 0) (h₁ : ∀ i, χ i ⊤ = 0) (lim : ∀ S, Tendsto (χ · S) l (𝓝 0)) :
    Tendsto (fun i => ∫ a, χ i (x.step a)) l (𝓝 0) := by
  simpa [h₁] using tendstoGtStep_17 hx χ h₀ lim

private theorem tendstoGtDist_15 {L' : Type*} [CompleteRankLattice L'] {ι : Type*} {l : Filter ι}
    {F : ι → L2Filtration L → L2Filtration L'} (hF : ∀ i z w, dist (F i z) (F i w) ≤ dist z w)
    (fin : ∀ z w : L2Filtration L, (range z.step).Finite → (range w.step).Finite →
      Tendsto (fun i => dist (F i z) (F i w)) l (𝓝 (dist z w))) (x y : L2Filtration L) :
    Tendsto (fun i => dist (F i x) (F i y)) l (𝓝 (dist x y)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have e : 0 < ε / 5 := by positivity
  obtain ⟨x', -, hx', -, hxx⟩ := rangeStrictBound x e
  obtain ⟨y', -, hy', -, hyyImpl⟩ := rangeStrictBound y e
  filter_upwards [Metric.tendsto_nhds.1 (fin x' y' hx' hy') _ e] with i hi
  linarith [(dist_dist_dist_le (F i x) (F i y) (F i x') (F i y')).trans
    (add_le_add (hF i x x') (hF i y y')), dist_dist_dist_le x y x' y',
    dist_comm (dist x y) (dist x' y'),
    dist_triangle4 (dist (F i x) (F i y)) (dist (F i x') (F i y')) (dist x' y') (dist x y)]

section shiftInProof_8
variable {L' : Type*} [CompleteRankLattice L'] {ι : Type*} {l : Filter ι} (f : ι → L →o L')
  (hvImpl : ∀ i a, val (f i a) = val a)
  (ht : ∀ i, f i ⊤ = ⊤) (lim : ∀ S T, Tendsto (fun i => val (f i S ⊓ f i T)) l (𝓝 (val (S ⊓ T))))
include lim

private theorem tendstoGtMatrix_24 (S : L) {y : L2Filtration L} (hy : (range y.step).Finite) :
    Tendsto (fun i => conePairing (ofLatticeElement (f i S)) (mapRankPreserving (f i) (hvImpl i) (ht i) y) - conePairing (ofLatticeElement S) y) l (𝓝 0) := by
  refine (tendstoGtLam_8 hy (fun i T => val (f i S ⊓ f i T) - val (S ⊓ T))
    (fun i => by simp [botIdentity_2 (f i) (hvImpl i), CompleteRankLattice.val_bot]) (fun i => by simp [ht i, hvImpl i])
    (fun T => by simpa using (lim S T).sub_const (val (S ⊓ T)))).congr fun i => ?_
  rw [stepIdentity_3, stepIdentity_3,
    ← integral_sub (integrableGtStep _ _) (integrableGtStep _ _)]
  congr 1; ext a; simp only [stepIdentity_2, hvImpl i S]; ring

private theorem tendstoGtMatrix_26 {x y : L2Filtration L} (hx : (range x.step).Finite)
    (hy : (range y.step).Finite) :
    Tendsto (fun i => conePairing (mapRankPreserving (f i) (hvImpl i) (ht i) x) (mapRankPreserving (f i) (hvImpl i) (ht i) y) - conePairing x y) l
      (𝓝 0) := by
  refine (tendstoGtStep_17 hx
    (fun i S => conePairing (ofLatticeElement (f i S)) (mapRankPreserving (f i) (hvImpl i) (ht i) y) - conePairing (ofLatticeElement S) y)
    (fun i => by simp [botIdentity_2 (f i) (hvImpl i), stepIdentity_3, CompleteRankLattice.val_bot])
    (fun S => tendstoGtMatrix_24 f hvImpl ht lim S hy)).congr fun i => ?_
  rw [integrableEqStep (mapRankPreserving _ _ _ x), integrableEqStep x y,
    ← integral_sub (integrableGtStep_2 _ _) (integrableGtStep_2 _ _)]
  congr 1; ext a; simp only [stepIdentity_2, ht i, topIdentity_3]; split_ifs <;> ring

theorem tendstoGtMatrix_8 (x y : L2Filtration L) :
    Tendsto (fun i => conePairing (mapRankPreserving (f i) (hvImpl i) (ht i) x) (mapRankPreserving (f i) (hvImpl i) (ht i) y)) l
      (𝓝 (conePairing x y)) := by
  have hn i z : radius (mapRankPreserving (f i) (hvImpl i) (ht i) z) = radius z :=
    (matrixIdentity_18 (f i) (hvImpl i) (ht i) z z).2
  have hd := tendstoGtDist_15 (F := fun i => mapRankPreserving (f i) (hvImpl i) (ht i))
    (fun i z w => by simpa using (lipschitzWithInProof (f i) (hvImpl i) (ht i)).dist_le_mul z w)
    (fun z w hz hw => by
      have h := (((tendstoGtMatrix_26 f hvImpl ht lim hz hw).const_mul 2).const_sub
        (dist z w ^ 2)).congr fun i => show _ = dist (mapRankPreserving (f i) (hvImpl i) (ht i) z)
          (mapRankPreserving (f i) (hvImpl i) (ht i) w) ^ 2 by simp only [RadialMetricAction.conePairing, hn]; ring
      simpa [Real.sqrt_sq dist_nonneg] using h.sqrt) x y
  exact (((hd.pow 2).const_sub (radius x ^ 2 + radius y ^ 2)).div_const 2).congr fun i => by
    simp only [RadialMetricAction.conePairing, hn]
end shiftInProof_8

end L2Filtration
end ArithmeticProofFramework
