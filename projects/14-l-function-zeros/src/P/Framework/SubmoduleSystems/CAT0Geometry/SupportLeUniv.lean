module

public import P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace ValBotLintegralLiminfLeTheory
open RadialMetricAction L2Filtration RealValuedLattice
variable {L : Type*} [CompleteRankLattice L]

structure BotTopRankBoundLiminfData (ε : L → ℝ≥0∞) : Prop where
  bot : ε ⊥ = 0
  top : ε ⊤ = 0
  rankBound_2 : @LowerSemicontinuous L _ (RealValuedLattice.metricSpaceInProof (L := L)).toUniformSpace.toTopologicalSpace _ ε

def supportLeUniv (ε : L → ℝ≥0∞) (x : L2Filtration L) : ℝ≥0∞ := ∫⁻ a, ε (x.step a)

variable {ε : L → ℝ≥0∞}

private theorem integralEqIoc_2 {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ a, f a = ∑' k : ℤ, ∫⁻ a in Ioc (θ + k • δ) (θ + (k + 1) • δ), f a := by
  rw [← lintegral_iUnion (fun _ => measurableSet_Ioc) (pairwise_disjoint_Ioc_add_zsmul θ δ),
    iUnion_Ioc_add_zsmul hδ θ, Measure.restrict_univ]

private theorem integralEqENNReal_5 (F : ℝ → ℝ≥0∞) {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) :
    ∫⁻ a, F (θ + δ * ⌈(a - θ) / δ⌉) = ∑' k : ℤ, ENNReal.ofReal δ * F (θ + (δ + k • δ)) := by
  rw [integralEqIoc_2 hδ θ]
  congr 1
  ext k
  rw [setLIntegral_congr_fun measurableSet_Ioc (g := fun _ => F (θ + (δ + k • δ))),
    setLIntegral_const, Real.volume_Ioc,
    show θ + (k + 1) • δ - (θ + k • δ) = δ by simp; ring, mul_comm]
  intro a ha
  have hc : ⌈(a - θ) / δ⌉ = k + 1 := by
    rw [Int.ceil_eq_iff, lt_div_iff₀ hδ, div_le_iff₀ hδ]
    push_cast [zsmul_eq_mul] at ha ⊢
    constructor <;> linarith [ha.1, ha.2]
  simp [hc, zsmul_eq_mul]
  ring_nf

theorem integralBound_11 {F : ℝ → ℝ≥0∞} (hF : Measurable F) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ, ∫⁻ a, F (θ + δ * ⌈(a - θ) / δ⌉) ≤ ∫⁻ a, F a := by
  by_cases hI : ∫⁻ a, F a = ∞
  · exact ⟨0, hI ▸ le_top⟩
  by_contra! hallImpl
  set g : ℝ → ℝ≥0∞ := fun θ => ∑' k : ℤ, ENNReal.ofReal δ * F (θ + (δ + k • δ))
  have hg : Measurable g :=
    Measurable.tsum fun k => measurable_const.mul (hF.comp (measurable_add_const _))
  have spanUniv_33 : ∫⁻ θ in Ioc 0 δ, g θ = ENNReal.ofReal δ * ∫⁻ a, F a := by
    simp only [g, ENNReal.tsum_mul_left]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_tsum (f := fun (k : ℤ) θ => F (θ + (δ + k • δ))) fun k =>
        (hF.comp (measurable_add_const _)).aemeasurable, integralEqIoc_2 hδ δ]
    congr 2
    ext k
    rw [show δ + (k + 1) • δ = δ + k • δ + δ by simp; ring]
    simpa [preimage_add_const_Ioc] using (measurePreserving_add_right volume (δ + k • δ))
      |>.setLIntegral_comp_preimage_emb (measurableEmbedding_addRight _) F
        (Ioc (δ + k • δ) (δ + k • δ + δ))
  have hμ : volume.restrict (Ioc 0 δ) ≠ 0 := by simp [hδ]
  have := lintegral_strict_mono hμ hg.aemeasurable (by simp [ENNReal.mul_eq_top, hI])
    (ae_of_all _ fun θ => (hallImpl θ).trans_eq (integralEqENNReal_5 F hδ θ))
  simp [spanUniv_33, mul_comm] at this

namespace BotTopRankBoundLiminfData
variable (h : BotTopRankBoundLiminfData ε)
include h

theorem liminfBound {ι : Type*} {l : Filter ι} {S : ι → L} {T : L}
    (lim : Tendsto (fun i => RealValuedLattice.rankDistance (S i) T) l (𝓝 0)) : ε T ≤ liminf (fun i => ε (S i)) l := by
  let _ := RealValuedLattice.metricSpaceInProof (L := L)
  exact (h.rankBound_2.le_liminf T).trans (tendsto_iff_dist_tendsto_zero.2 lim).liminf_le_liminf_comp

theorem measurableGtStep_3 (x : L2Filtration L) : Measurable fun a => ε (x.step a) := by
  let _ := RealValuedLattice.metricSpaceInProof (L := L)
  refine measurable_of_Ioi fun c => ?_
  set S := (fun a => ε (x.step a)) ⁻¹' Ioi c
  set D := {a | ¬ContinuousAt (fun a => val (x.step a)) a}
  have hD : D.Countable :=
    Antitone.countable_not_continuousAt fun _ _ hab => RealValuedLattice.strictMonotoneLe (x.anti hab)
  have key : S ⊆ interior S ∪ (S ∩ D) := by
    intro a ha
    by_cases hc : a ∈ D
    · exact Or.inr ⟨ha, hc⟩
    left
    obtain ⟨r, hr, hT⟩ := Metric.eventually_nhds_iff.1 (h.rankBound_2 (x.step a) c ha)
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [Metric.tendsto_nhds.1 (not_not.1 hc) r hr] with b hb
    apply hT
    show rankDistance _ _ < r
    rw [Real.dist_eq, abs_lt] at hb
    rcases le_total a b with hab | hab
    · rw [subIdentity_3 (x.anti hab)]; linarith [hb.1]
    · rw [supCommInfCommEq, subIdentity_3 (x.anti hab)]; linarith [hb.2]
  rw [key.antisymm (union_subset interior_subset inter_subset_left)]
  exact isOpen_interior.measurableSet.union (hD.mono inter_subset_right).measurableSet

theorem lowerSemicontinuousInProof_2 : LowerSemicontinuous (supportLeUniv ε : L2Filtration L → ℝ≥0∞) := by
  intro x c hc
  by_contra! hNeInProof
  obtain ⟨y, hy, hyc⟩ := Filter.exists_seq_forall_of_frequently hNeInProof
  obtain ⟨k, -, hk⟩ := L2Filtration.strictMonoGtStep hy
  exact not_le.2 hc ((lintegral_mono_ae (hk.mono fun _ ha => h.liminfBound ha)).trans
    ((lintegral_liminf_le fun n => h.measurableGtStep_3 (y (k n))).trans
      (liminf_le_of_frequently_le' (.of_forall fun n => hyc (k n)))))

theorem lintegralMonoStepIdentityLe (A : ℝ≥0) (x : L2Filtration L) : supportLeUniv ε (truncate A x) ≤ supportLeUniv ε x := by
  refine lintegral_mono fun a => ?_
  rw [stepIdentity]
  split_ifs <;> simp [h.top, h.bot]

theorem existsIsAlgebraicEval (x : L2Filtration L) {η : ℝ} (hη : 0 < η) :
    ∃ y : L2Filtration L, (range y.step).Finite ∧
      (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧
      dist x y < η ∧ supportLeUniv ε y ≤ supportLeUniv ε x := by
  obtain ⟨n, hn⟩ := ((tendstoGtDist_2 x).eventually (gt_mem_nhds (half_pos hη))).exists
  set s := √(totalRank L)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  set δ := η / (2 * (s + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨θ, hθ⟩ := integralBound_11 (h.measurableGtStep_3 x) hδ
  refine ⟨(x.discretize δ θ hδ).truncate n, rangeInlBound x θ hδ n, fun a => ?_, ?_, ?_⟩
  · rw [stepIdentity]
    split_ifs <;> simp [inlBoundEqStep]
  · have hlip : dist (x.truncate n) ((x.discretize δ θ hδ).truncate n) ≤ dist x (x.discretize δ θ hδ) := by
      simpa using (lipschitzWithGtLam (L := L) n).dist_le_mul x (x.discretize δ θ hδ)
    have : δ * (s + 1) = η / 2 := by simp only [δ]; field_simp
    linarith [dist_triangle x (x.truncate n) ((x.discretize δ θ hδ).truncate n), distLeMul (θ := θ) hδ x]
  · exact (h.lintegralMonoStepIdentityLe _ _).trans (by simpa only [supportLeUniv, inlBoundEqStep] using hθ)

end BotTopRankBoundLiminfData
end ValBotLintegralLiminfLeTheory
end ArithmeticProofFramework
