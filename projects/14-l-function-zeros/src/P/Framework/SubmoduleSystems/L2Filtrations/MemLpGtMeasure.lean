module

public import P.Framework.SubmoduleSystems.L2Filtrations.JointRankMeasure

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace L2Filtration
variable {L : Type*} [CompleteRankLattice L]

theorem strictMonotoneLe {a b : L} (h : a ≤ b) : val a ≤ val b := RealValuedLattice.strictMonotoneLe h
theorem padicValRatNonneg (a : L) : 0 ≤ val a := CompleteRankLattice.padicValRatNonneg a
theorem leTopOrdNonnegLe (a : L) : val a ≤ totalRank L := CompleteRankLattice.leTopOrdNonnegLe a

instance (x y : L2Filtration L) : IsFiniteMeasure (jointRankMeasure x y) := (exists_jointRankMeasure x y).choose_spec.1
instance (x : L2Filtration L) : IsFiniteMeasure x.rankMeasure := by unfold rankMeasure; infer_instance

theorem jointRankMeasure_Ici_prod_Ici (x y : L2Filtration L) (a b : ℝ) :
    (jointRankMeasure x y).real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b) :=
  (exists_jointRankMeasure x y).choose_spec.2 a b

private theorem iciEqUniv : ⋃ n : ℕ, Ici (-n : ℝ) = univ :=
  iUnion_eq_univ_iff.2 fun a => (exists_nat_ge (-a)).imp fun _ _ => by simp; linarith

private theorem monotoneGtIci : Monotone fun n : ℕ => Ici (-n : ℝ) := fun _ _ h =>
  Ici_subset_Ici.2 (neg_le_neg (Nat.cast_le.2 h))

theorem tendstoGtStep_4 (y : L2Filtration L) :
    Tendsto (fun n : ℕ => val (y.step (-n))) atTop (𝓝 (totalRank L)) := by
  have hm : Monotone fun n : ℕ => y.step (-n) := fun _ _ h =>
    y.anti (neg_le_neg (Nat.cast_le.2 h))
  have hs : ⨆ n : ℕ, y.step (-n) = ⊤ := top_unique <| y.top ▸ iSup_le fun a =>
    (exists_nat_ge (-a)).elim fun n hn => le_iSup_of_le n (y.anti (by linarith))
  have h := hs ▸ CompleteRankLattice.isLUBGt hm.directed_le
  exact tendsto_atTop_isLUB (fun _ _ k => strictMonotoneLe (hm k)) h

theorem tendstoGtStep_11 (S : L) (y : L2Filtration L) :
    Tendsto (fun n : ℕ => val (S ⊓ y.step (-n))) atTop (𝓝 (val S)) := by
  have h := tendstoGtStep_4 y
  have hsup : Tendsto (fun n : ℕ => val (S ⊔ y.step (-n))) atTop (𝓝 (totalRank L)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
      (fun _ => strictMonotoneLe le_sup_right) (fun _ => leTopOrdNonnegLe _)
  have hl := ((tendsto_const_nhds (x := val S)).add h).sub hsup
  rw [add_sub_cancel_right] at hl
  exact hl.congr fun n => by linarith [RealValuedLattice.val_sup_add_val_inf S (y.step (-n))]

theorem genMeasurableSpaceEq {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a b, μ.real (Ici a ×ˢ Ici b) = ν.real (Ici a ×ˢ Ici b)) : μ = ν := by
  have hspanImpl : IsCountablySpanning (range (Ici : ℝ → Set ℝ)) :=
    ⟨fun n => Ici (-n : ℝ), fun _ => ⟨_, rfl⟩, iciEqUniv⟩
  refine Measure.ext_of_generateFrom_of_iUnion _ (fun n : ℕ => Ici (-n : ℝ) ×ˢ Ici (-n : ℝ)) ?_
    (isPiSystem_Ici.prod isPiSystem_Ici) ?_ (fun _ => ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩)
    (fun _ => measure_ne_top _ _) ?_
  · rw [← generateFrom_prod_eq hspanImpl hspanImpl, ← borel_eq_generateFrom_Ici]
  · rw [iUnion_prod_of_monotone monotoneGtIci monotoneGtIci, iciEqUniv, univ_prod_univ]
  · rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    rw [← ofReal_measureReal, ← ofReal_measureReal, h]

theorem measureIdentity (x y : L2Filtration L) {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (h : ∀ a b, μ.real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b)) : jointRankMeasure x y = μ :=
  genMeasurableSpaceEq fun a b => (jointRankMeasure_Ici_prod_Ici x y a b).trans (h a b).symm

theorem measureIdentity_8 (x y : L2Filtration L) : jointRankMeasure y x = (jointRankMeasure x y).map Prod.swap :=
  measureIdentity y x fun a b => by
    rw [map_measureReal_apply measurable_swap (measurableSet_Ici.prod measurableSet_Ici),
      preimage_swap_prod, jointRankMeasure_Ici_prod_Ici, inf_comm]

private theorem tendstoGtReal_7 {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {s : ℕ → Set α} (hs : Monotone s) :
    Tendsto (fun n => μ.real (s n)) atTop (𝓝 (μ.real (⋃ n, s n))) :=
  (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop hs)

theorem measureEqStep_2 (x y : L2Filtration L) (a : ℝ) :
    (jointRankMeasure x y).real (Ici a ×ˢ univ) = val (x.step a) := by
  have h := tendstoGtReal_7 (jointRankMeasure x y) (s := fun n : ℕ => Ici a ×ˢ Ici (-n : ℝ))
    fun _ _ k => prod_mono le_rfl (monotoneGtIci k)
  rw [← prod_iUnion, iciEqUniv] at h
  exact tendsto_nhds_unique h
    ((tendstoGtStep_11 (x.step a) y).congr fun _ => (jointRankMeasure_Ici_prod_Ici x y a _).symm)

theorem measureEqStep_3 (x y : L2Filtration L) (b : ℝ) :
    (jointRankMeasure x y).real (univ ×ˢ Ici b) = val (y.step b) := by
  rw [measureIdentity_8 y x, map_measureReal_apply measurable_swap (MeasurableSet.univ.prod
    measurableSet_Ici), preimage_swap_prod, measureEqStep_2]

private theorem measureEqStep_4 (x y : L2Filtration L) (a : ℝ) :
    ((jointRankMeasure x y).map Prod.fst).real (Ici a) = val (x.step a) := by
  rw [map_measureReal_apply measurable_fst measurableSet_Ici, ← prod_univ, measureEqStep_2]

private theorem measureEqStep_6 (x y : L2Filtration L) (b : ℝ) :
    ((jointRankMeasure x y).map Prod.snd).real (Ici b) = val (y.step b) := by
  rw [map_measureReal_apply measurable_snd measurableSet_Ici, ← univ_prod, measureEqStep_3]

theorem rankMeasure_Ici_eq_val_step (x : L2Filtration L) (a : ℝ) : x.rankMeasure.real (Ici a) = val (x.step a) := measureEqStep_4 x x a

theorem rankMeasure_univ (x : L2Filtration L) : x.rankMeasure.real univ = totalRank L := by
  have h := tendstoGtReal_7 x.rankMeasure monotoneGtIci
  rw [iciEqUniv] at h
  exact tendsto_nhds_unique h ((tendstoGtStep_4 x).congr fun _ => (rankMeasure_Ici_eq_val_step x _).symm)

theorem measureExtOfIciEq (x : L2Filtration L) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h : ∀ a, μ.real (Ici a) = val (x.step a)) : x.rankMeasure = μ :=
  Measure.ext_of_Ici _ _ fun a => by rw [← ofReal_measureReal, ← ofReal_measureReal, rankMeasure_Ici_eq_val_step, h]

theorem map_fst_jointRankMeasure (x y : L2Filtration L) : (jointRankMeasure x y).map Prod.fst = x.rankMeasure :=
  (measureExtOfIciEq x (measureEqStep_4 x y)).symm

theorem map_snd_jointRankMeasure (x y : L2Filtration L) : (jointRankMeasure x y).map Prod.snd = y.rankMeasure :=
  (measureExtOfIciEq y (measureEqStep_6 x y)).symm

theorem measureIdentity_5 (x y : L2Filtration L) : (jointRankMeasure x y).real univ = totalRank L := by
  rw [← rankMeasure_univ x, ← map_fst_jointRankMeasure x y, map_measureReal_apply measurable_fst MeasurableSet.univ,
    preimage_univ]

theorem realEqStep_2 (x : L2Filtration L) (a : ℝ) : x.rankMeasure.real (Iio a) = totalRank L - val (x.step a) := by
  rw [← compl_Ici, measureReal_compl measurableSet_Ici, rankMeasure_univ, rankMeasure_Ici_eq_val_step]

private theorem ioiStrictBound {μ : Measure ℝ} [IsFiniteMeasure μ] {s : ℝ → Set ℝ} {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioi 0)) (h : ∀ t > 0, g t = t * μ.real (s t)) :
    ∫⁻ t in Ioi 0, μ (s t) * ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) < ∞ := by
  refine lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_)
    hg.lintegral_lt_top
  rw [h t ht, ENNReal.ofReal_mul (le_of_lt ht), ofReal_measureReal, mul_comm]
  norm_num

private theorem memLpInProof_7 {μ : Measure ℝ} {f : ℝ → ℝ} (hf : Measurable f)
    (h : ∫⁻ a, ENNReal.ofReal (f a ^ (2 : ℝ)) ∂μ < ∞) : MemLp f 2 μ := by
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  refine ⟨(hf.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun a => sq_nonneg (f a))]
  simpa only [Real.rpow_two] using h

theorem memLpInProof (x : L2Filtration L) : MemLp (fun a : ℝ => a) 2 x.rankMeasure := by
  have hp : MemLp (fun a : ℝ => max a 0) 2 x.rankMeasure := by
    have hm : Measurable fun a : ℝ => max a 0 := by fun_prop
    refine memLpInProof_7 hm ?_
    rw [lintegral_rpow_eq_lintegral_meas_le_mul _ (ae_of_all _ fun a => le_max_right a 0)
      hm.aemeasurable two_pos]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ioiStrictBound x.integrableOn_Ioi_mul_val fun t ht => ?_)
    have e : {a : ℝ | t ≤ max a 0} = Ici t := by
      ext a; simp [le_max_iff, not_le.2 ht]
    rw [e, rankMeasure_Ici_eq_val_step]
  have hn : MemLp (fun a : ℝ => max (-a) 0) 2 x.rankMeasure := by
    have hm : Measurable fun a : ℝ => max (-a) 0 := by fun_prop
    refine memLpInProof_7 hm ?_
    rw [lintegral_rpow_eq_lintegral_meas_lt_mul _ (ae_of_all _ fun a => le_max_right (-a) 0)
      hm.aemeasurable two_pos]
    have hg : IntegrableOn (fun t : ℝ => -t * (totalRank L - val (x.step (-t)))) (Ioi 0) := by
      simpa [Function.comp_def] using
        ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
          (Homeomorph.neg ℝ).measurableEmbedding).2 x.integrableOn_Iio_mul_sub_val
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ioiStrictBound hg.neg fun t ht => ?_)
    have e : {a : ℝ | t < max (-a) 0} = Iio (-t) := by
      ext a; simp [lt_max_iff, not_lt.2 ht.le, lt_neg]
    rw [e, realEqStep_2]; simp
  simpa only [Pi.sub_def, max_zero_sub_max_neg_zero_eq_self] using hp.sub hn

theorem memLpGtMeasure (x y : L2Filtration L) : MemLp (fun p : ℝ × ℝ => p.1) 2 (jointRankMeasure x y) :=
  (map_fst_jointRankMeasure x y ▸ memLpInProof x).comp_of_map measurable_fst.aemeasurable

theorem memLpGtMeasure_2 (x y : L2Filtration L) : MemLp (fun p : ℝ × ℝ => p.2) 2 (jointRankMeasure x y) :=
  (map_snd_jointRankMeasure x y ▸ memLpInProof y).comp_of_map measurable_snd.aemeasurable

end L2Filtration

end ArithmeticProofFramework
