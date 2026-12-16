module

public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.LeCoeToNNRealMeasurableFst
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.IioIdentity

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.AemeasurableMeasurableFstTheory
universe u
open RadialMetricAction L2Filtration

section One
variable {L : Type*} [CompleteRankLattice L]

theorem normLeCard_4 (p : ℝ × ℝ) : ‖p‖ ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases max_choice |p.1| |p.2| with h | h <;> rw [h, sq_abs] <;>
    nlinarith [sq_nonneg p.1, sq_nonneg p.2]

theorem powLeNorm (p : ℝ × ℝ) : p.1 ^ 2 + p.2 ^ 2 ≤ 2 * ‖p‖ ^ 2 := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le p) 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le p) 2
  rw [Real.norm_eq_abs, sq_abs] at h1 h2
  linarith

theorem integrableGtNorm_4 (x y : L2Filtration L) :
    Integrable (fun p : ℝ × ℝ => ‖p‖ ^ 2) (jointRankMeasure x y) := by
  exact ((memLpGtMeasure x y).integrable_sq.add (memLpGtMeasure_2 x y).integrable_sq).mono'
    (continuous_norm.pow 2).aestronglyMeasurable
    (ae_of_all _ fun p => by simpa using normLeCard_4 p)

theorem integralLeDist (x y : L2Filtration L) (A : ℝ≥0) :
    ∫ p, evalInProof_2 A p ∂jointRankMeasure x y ≤ dist x (x.truncate A) ^ 2 + dist y (y.truncate A) ^ 2 := by
  have key (p : ℝ × ℝ) : evalInProof_2 (A : ℝ) p ≤ evalInProof_2 (A : ℝ) p.1 + evalInProof_2 (A : ℝ) p.2 := by
    rcases max_choice ‖p.1‖ ‖p.2‖ with h | h <;>
      simp only [evalInProof_2, Prod.norm_def, h, le_add_iff_nonneg_right, le_add_iff_nonneg_left] <;>
      positivity
  have m1 : Integrable (fun p : ℝ × ℝ => evalInProof_2 (A : ℝ) p.1) (jointRankMeasure x y) :=
    ((map_fst_jointRankMeasure x y).symm ▸ integrableEval (integrableGtNorm_2 x) (A : ℝ) :
      Integrable _ _).comp_measurable measurable_fst
  have prodEqMul : Integrable (fun p : ℝ × ℝ => evalInProof_2 (A : ℝ) p.2) (jointRankMeasure x y) :=
    ((map_snd_jointRankMeasure x y).symm ▸ integrableEval (integrableGtNorm_2 y) (A : ℝ) :
      Integrable _ _).comp_measurable measurable_snd
  rw [distEqEval, distEqEval, ← map_fst_jointRankMeasure x y, ← map_snd_jointRankMeasure x y,
    integral_map measurable_fst.aemeasurable (continuousEval _).aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable (continuousEval _).aestronglyMeasurable,
    ← integral_add m1 prodEqMul]
  exact integral_mono (integrableEval (integrableGtNorm_4 x y) _) (m1.add prodEqMul) key
end One

variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CompleteRankLattice (L i)] {N : Type u} [CompleteRankLattice N]
  (U : CompleteRankLattice.UltrafilterSubmoduleSystemProduct 𝒰 L N) {x y : ∀ i, L2Filtration (L i)}

theorem FilterDistCondition.filterBound_7 (hx : FilterDistCondition 𝒰 x) (hy : FilterDistCondition 𝒰 y) (ε : ℝ) (hε : 0 < ε) :
    ∃ A, ∀ᶠ i in (𝒰 : Filter I), ∫ p, evalInProof_2 A p ∂jointRankMeasure (x i) (y i) ≤ ε := by
  obtain ⟨A, hA⟩ := hx.evalEqZero hy (Real.sqrt_pos.2 (half_pos hε))
  refine ⟨A, hA.mono fun i ⟨h1, h2⟩ => (integralLeDist _ _ A).trans ?_⟩
  calc _ ≤ √(ε / 2) ^ 2 + √(ε / 2) ^ 2 := by gcongr
    _ = ε := by rw [Real.sq_sqrt (by positivity)]; ring

def clsStep (x : ∀ i, L2Filtration (L i)) (a : ℝ) : N := U.cls fun i => (x i).step a

def iioClsStep (x : ∀ i, L2Filtration (L i)) (a : ℝ) : N := ⨅ b ∈ Iio a, clsStep U x b

theorem antitoneClsStep (x : ∀ i, L2Filtration (L i)) : Antitone (clsStep U x) := fun _ _ h =>
  OrderHomClass.mono U.cls fun i => (x i).anti h

theorem antitoneInProof_20 (x : ∀ i, L2Filtration (L i)) : Antitone (iioClsStep U x) := fun _ _ h =>
  biInf_mono fun _ hb => lt_of_lt_of_le hb h

theorem clsStepBound (x : ∀ i, L2Filtration (L i)) {a b : ℝ} (h : b < a) :
    iioClsStep U x a ≤ clsStep U x b :=
  biInf_le _ h

theorem tendstoGtReal_6 (x y : ∀ i, L2Filtration (L i)) (a b : ℝ) :
    Tendsto (fun i => (jointRankMeasure (x i) (y i)).real (Ici a ×ˢ Ici b)) 𝒰
      (𝓝 (val (clsStep U x a ⊓ clsStep U y b))) := by
  have e : U.cls (fun i => (x i).step a ⊓ (y i).step b) = clsStep U x a ⊓ clsStep U y b :=
    map_inf U.cls (fun i => (x i).step a) fun i => (y i).step b
  simpa only [jointRankMeasure_Ici_prod_Ici, e] using U.tendstoGtAtTop_8 fun i => (x i).step a ⊓ (y i).step b

omit [∀ i, CompleteRankLattice (L i)] in
private theorem iciIdentity_11 (a b : ℝ) :
    ⋂ n : ℕ, Ici (a - 1 / ((n : ℝ) + 1)) ×ˢ Ici (b - 1 / ((n : ℝ) + 1)) = Ici a ×ˢ Ici b := by
  ext p
  simp only [mem_iInter, mem_prod, mem_Ici]
  refine ⟨fun h => ⟨?_, ?_⟩, fun h n => ?_⟩
  iterate 2
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    linarith [(h n).1, (h n).2]
  · have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat.le
    constructor <;> linarith [h.1, h.2]

theorem realIdentity_11 {γ : Measure (ℝ × ℝ)} [IsFiniteMeasure γ]
    (h : ContinuousTendstoCondition (fun i => jointRankMeasure (x i) (y i)) 𝒰 γ)
    (a b : ℝ) : γ.real (Ici a ×ˢ Ici b) = val (iioClsStep U x a ⊓ iioClsStep U y b) := by
  have closed : ∀ c d : ℝ, IsClosed (Ici c ×ˢ Ici d) := fun c d => isClosed_Ici.prod isClosed_Ici
  have hIsOpenEqIsOpenIoi : ∀ c d : ℝ, IsOpen (Ioi c ×ˢ Ioi d) := fun c d => isOpen_Ioi.prod isOpen_Ioi
  have sub : ∀ {c d c' d' : ℝ}, c < c' → d < d' → Ici c' ×ˢ Ici d' ⊆ Ioi c ×ˢ Ioi d :=
    fun hc hd => prod_mono (Ici_subset_Ioi.2 hc) (Ici_subset_Ioi.2 hd)
  have sub' : ∀ c d : ℝ, Ioi c ×ˢ Ioi d ⊆ Ici c ×ˢ Ici d :=
    fun _ _ => prod_mono Ioi_subset_Ici_self Ioi_subset_Ici_self
  have up : ∀ c d, c < a → d < b →
      γ.real (Ici a ×ˢ Ici b) ≤ val (clsStep U x c ⊓ clsStep U y d) :=
    fun c d hc hd => (h.realLeV (closed a b) (hIsOpenEqIsOpenIoi c d) (sub hc hd)).2 _ _
      (tendstoGtReal_6 U x y c d) fun _ => measureReal_mono (sub' c d)
  have lo : ∀ c d, c < a → d < b →
      val (iioClsStep U x a ⊓ iioClsStep U y b) ≤ γ.real (Ici c ×ˢ Ici d) := fun c d hc hd => by
    obtain ⟨⟨c', h1, h2⟩, ⟨d', h3, h4⟩⟩ := And.intro (exists_between hc) (exists_between hd)
    exact (strictMonotoneLe (inf_le_inf (clsStepBound U x h2) (clsStepBound U y h4))).trans
      (((h.realLeV (closed _ _) (hIsOpenEqIsOpenIoi c d) (sub h1 h3)).1 _
        (tendstoGtReal_6 U x y _ _)).trans (measureReal_mono (sub' c d)))
  have anti : Antitone fun n : ℕ =>
      clsStep U x (a - 1 / ((n : ℝ) + 1)) ⊓ clsStep U y (b - 1 / ((n : ℝ) + 1)) := fun m n hmn =>
    inf_le_inf (antitoneClsStep U x (by gcongr)) (antitoneClsStep U y (by gcongr))
  have e : (⨅ n : ℕ, clsStep U x (a - 1 / ((n : ℝ) + 1)) ⊓ clsStep U y (b - 1 / ((n : ℝ) + 1))) =
      iioClsStep U x a ⊓ iioClsStep U y b := by
    simp only [iioClsStep, iioEqAdd (antitoneClsStep U _), iInf_inf_eq]
  refine le_antisymm ?_ ?_
  · exact ge_of_tendsto' (e ▸ CompleteRankLattice.tendstoGtAtTop_6 anti) fun n =>
      up _ _ (sub_lt_self _ Nat.one_div_pos_of_nat) (sub_lt_self _ Nat.one_div_pos_of_nat)
  · have hm : Antitone fun n : ℕ => Ici (a - 1 / ((n : ℝ) + 1)) ×ˢ Ici (b - 1 / ((n : ℝ) + 1)) :=
      fun m n hmn => by dsimp only; gcongr
    have t := tendsto_measure_iInter_atTop (μ := γ)
      (fun n => ((closed _ _).measurableSet).nullMeasurableSet) hm ⟨0, measure_ne_top _ _⟩
    exact ge_of_tendsto'
      ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (iciIdentity_11 a b ▸ t))
      fun n => lo _ _ (sub_lt_self _ Nat.one_div_pos_of_nat) (sub_lt_self _ Nat.one_div_pos_of_nat)

include U in
theorem isFiniteMeasureGtIntegrable (hx : FilterDistCondition 𝒰 x) (hy : FilterDistCondition 𝒰 y) : ∃ γ : Measure (ℝ × ℝ), ∃ _ : IsFiniteMeasure γ,
    ContinuousTendstoCondition (fun i => jointRankMeasure (x i) (y i)) 𝒰 γ ∧ Integrable (fun p => ‖p‖ ^ 2) γ := by
  obtain ⟨C, hC⟩ := U.bdd
  obtain ⟨A, hA⟩ := FilterDistCondition.filterBound_7 hx hy 1 one_pos
  have hM : ∀ᶠ i in (𝒰 : Filter I), ∫ p, ‖p‖ ^ 2 ∂jointRankMeasure (x i) (y i) ≤ 2 * A ^ 2 * C + 2 * 1 := by
    filter_upwards [hC, hA] with i indepInProof_40 coeffInProof_62
    refine (integralLeReal_2 (integrableGtNorm_4 _ _) A).trans ?_
    rw [measureIdentity_5]
    gcongr
  obtain ⟨γ, hγ, hw⟩ := existsMeasureIsFiniteMeasure 𝒰 (fun i => jointRankMeasure (x i) (y i))
    (fun i => integrableGtNorm_4 _ _) (hC.mono fun i h => (measureIdentity_5 _ _).trans_le h) hM
  exact ⟨γ, hγ, hw, (hw.tailLeENNReal (continuous_norm.pow 2) (fun _ => sq_nonneg _)
    (fun i => integrableGtNorm_4 _ _) hM).1⟩

theorem intMeasurable (hx : FilterDistCondition 𝒰 x) : IsL2Filtration (iioClsStep U x) := by
  obtain ⟨γ, hγ, hw, hint⟩ := isFiniteMeasureGtIntegrable U hx hx
  have hENNRealGt : γ.real univ = totalRank N := by
    have h1 := hw (fun _ => 1) continuous_const 1 fun _ => by simp
    simp only [integral_const, smul_eq_mul, mul_one] at h1
    exact tendsto_nhds_unique h1 (U.tendstoGtLam_4.congr fun _ => (measureIdentity_5 _ _).symm)
  have hm := (continuous_fst.min continuous_snd).measurable (α := ℝ × ℝ)
  refine antitoneAnti (μ := γ.map fun p => min p.1 p.2) (antitoneInProof_20 U x)
    (fun a => iioIdentity_3 (clsStep U x) a) (fun a => ?_) ?_ ?_
  · rw [map_measureReal_apply hm measurableSet_Ici, ← inf_idem (iioClsStep U x a),
      ← realIdentity_11 U hw]
    congr 1
    ext p
    simp [Prod.le_def]
  · rw [map_measureReal_apply hm MeasurableSet.univ, preimage_univ, hENNRealGt]
  · refine (integrable_map_measure (continuous_pow 2).aestronglyMeasurable hm.aemeasurable).2
      (hint.mono' ((continuous_fst.min continuous_snd).pow 2).aestronglyMeasurable
      (ae_of_all _ fun p => ?_))
    simpa [Real.norm_eq_abs, Prod.norm_def] using
      pow_le_pow_left₀ (abs_nonneg _) (abs_min_le_max_abs_abs (a := p.1) (b := p.2)) 2

structure StepIciData (x : ∀ i, L2Filtration (L i)) (z : L2Filtration N) : Prop where
  lamGt : FilterDistCondition 𝒰 x
  step : ∀ a, z.step a = iioClsStep U x a

theorem existsIntMeasurable (hx : FilterDistCondition 𝒰 x) : ∃ z, StepIciData U x z :=
  ⟨L2Filtration.ofIsL2Filtration (iioClsStep U x) (intMeasurable U hx), hx, fun _ => rfl⟩

variable {U} {z w : L2Filtration N}

theorem StepIciData.isomorphicImpl (h : StepIciData U x z) (h' : StepIciData U x w) : z = w :=
  L2Filtration.ext (funext fun a => (h.step a).trans (h'.step a).symm)

theorem StepIciData.tendstoGtIntegral (hx : StepIciData U x z) (hy : StepIciData U y w) {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    {C : ℝ}
    (hC : ∀ p, |f p| ≤ C * (1 + p.1 ^ 2 + p.2 ^ 2)) :
    Tendsto (fun i => ∫ p, f p ∂jointRankMeasure (x i) (y i)) 𝒰 (𝓝 (∫ p, f p ∂jointRankMeasure z w)) := by
  obtain ⟨γ, hγ, hw, hint⟩ := isFiniteMeasureGtIntegrable U hx.lamGt hy.lamGt
  have e : jointRankMeasure z w = γ := measureIdentity z w fun a b => by
    rw [realIdentity_11 U hw, hx.step, hy.step]
  have hC0Impl : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0)
  have hK : ∀ p, |f p| ≤ 2 * C * (1 + ‖p‖ ^ 2) := fun p => by
    nlinarith [hC p, mul_le_mul_of_nonneg_left (powLeNorm p) hC0Impl]
  rw [e]
  exact hw.tendstoGtIntegral_2 (fun _ => integrableGtNorm_4 _ _) hint
    (fun ε hε => FilterDistCondition.filterBound_7 hx.lamGt hy.lamGt ε hε) hf hK

end ArithmeticProofFramework.AemeasurableMeasurableFstTheory
