module

public import P.Framework.SubmoduleSystems.L2Filtrations.MemLpGtMeasure

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.IntegrableSqMeasureTheory
open RealValuedLattice L2Filtration
variable {L : Type*} [CompleteRankLattice L]

theorem measureEqENNReal (x y : L2Filtration L) (a b : ℝ) :
    jointRankMeasure x y (Ici a ×ˢ Iio b) = ENNReal.ofReal (rel (x.step a) (y.step b)) := by
  have hs : Ici a ×ˢ Iio b = (Ici a ×ˢ univ) \ (Ici a ×ˢ Ici b) := by
    ext; simp +contextual [Prod.le_def]
  rw [← ofReal_measureReal, hs, measureReal_sdiff (prod_mono le_rfl (subset_univ _))
    (measurableSet_Ici.prod measurableSet_Ici), measureEqStep_2, jointRankMeasure_Ici_prod_Ici, rel]

theorem measurableGtRel (x y : L2Filtration L) (r : ℝ) :
    Measurable fun a => rel (x.step a) (y.step (a - r)) := by
  exact (Antitone.measurable fun a b h => L2Filtration.strictMonotoneLe (x.anti h)).sub <| Antitone.measurable
    fun a b h => L2Filtration.strictMonotoneLe (inf_le_inf (x.anti h) (y.anti (by linarith)))

theorem eNNRealIdentity_7 (x y : L2Filtration L) (r : ℝ) :
    ∫⁻ a, ENNReal.ofReal (rel (x.step a) (y.step (a - r))) =
    ∫⁻ p, ENNReal.ofReal (p.1 - p.2 - r) ∂jointRankMeasure x y := by
  set E : Set ((ℝ × ℝ) × ℝ) := {q | q.2 ≤ q.1.1 ∧ q.1.2 < q.2 - r}
  have hE : MeasurableSet E :=
    (measurableSet_le measurable_snd measurable_fst.fst).inter
      (measurableSet_lt measurable_fst.snd (measurable_snd.sub_const r))
  calc _ = ∫⁻ a, jointRankMeasure x y ((fun p => (p, a)) ⁻¹' E) := lintegral_congr fun a => by
        rw [← measureEqENNReal]; rfl
    _ = ∫⁻ p, volume (Prod.mk p ⁻¹' E) ∂jointRankMeasure x y := by
        rw [← Measure.prod_apply_symm hE, Measure.prod_apply hE]
    _ = _ := lintegral_congr fun p => by
        have : Prod.mk p ⁻¹' E = Ioc (p.2 + r) p.1 := by
          ext; simp [E, lt_sub_iff_add_lt, and_comm]
        rw [this, Real.volume_Ioc, sub_sub]

theorem memLpGtMeasure_3 (x y : L2Filtration L) : MemLp (fun p : ℝ × ℝ => p.1 - p.2) 2 (jointRankMeasure x y) :=
  (memLpGtMeasure x y).sub (memLpGtMeasure_2 x y)

theorem integrableGtMax_2 (x y : L2Filtration L) (r : ℝ) :
    Integrable (fun p : ℝ × ℝ => max (p.1 - p.2 - r) 0) (jointRankMeasure x y) :=
  (((memLpGtMeasure_3 x y).integrable (by norm_num)).sub (integrable_const r)).pos_part

theorem eNNRealIdentity_10 (x y : L2Filtration L) (r : ℝ) :
    ENNReal.ofReal (∫ p, max (p.1 - p.2 - r) 0 ∂jointRankMeasure x y) =
    ∫⁻ p, ENNReal.ofReal (p.1 - p.2 - r) ∂jointRankMeasure x y := by
  simp [ofReal_integral_eq_lintegral_ofReal (integrableGtMax_2 x y r)
    (ae_of_all _ fun _ => le_max_right _ _)]

theorem integrableGtRel (x y : L2Filtration L) (r : ℝ) :
    Integrable fun a => rel (x.step a) (y.step (a - r)) :=
  ⟨(measurableGtRel x y r).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (ae_of_all _ fun _ => relNonneg _ _)).2 (by simp [eNNRealIdentity_7, ← eNNRealIdentity_10])⟩

theorem valueNonneg_34 (x y : L2Filtration L) (r : ℝ) : 0 ≤ integratedRelativeRank x y r :=
  integral_nonneg fun _ => relNonneg _ _

theorem eNNRealIdentity_3 (x y : L2Filtration L) (r : ℝ) :
    ENNReal.ofReal (integratedRelativeRank x y r) = ∫⁻ a, ENNReal.ofReal (rel (x.step a) (y.step (a - r))) :=
  ofReal_integral_eq_lintegral_ofReal (integrableGtRel x y r) (ae_of_all _ fun _ => relNonneg _ _)

theorem maxIdentity_2 (x y : L2Filtration L) (r : ℝ) : integratedRelativeRank x y r = ∫ p, max (p.1 - p.2 - r) 0 ∂jointRankMeasure x y := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (valueNonneg_34 x y r)
    (integral_nonneg fun p : ℝ × ℝ => le_max_right (p.1 - p.2 - r) 0),
    eNNRealIdentity_3, eNNRealIdentity_7, eNNRealIdentity_10]

theorem antitoneInProof_3 (x y : L2Filtration L) : Antitone (integratedRelativeRank x y) := fun r s h => by
  rw [maxIdentity_2, maxIdentity_2]
  exact integral_mono (integrableGtMax_2 x y s) (integrableGtMax_2 x y r)
    fun p => max_le_max (by linarith) le_rfl

theorem ioiEqENNReal_4 (u : ℝ) :
    ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (u - r) = ENNReal.ofReal (max u 0 ^ 2 / 2) := by
  rcases le_total u 0 with hu | hu
  · rw [max_eq_right hu, setLIntegral_congr_fun measurableSet_Ioi
      (fun r (hr : 0 < r) => ENNReal.ofReal_of_nonpos (by linarith))]
    simp
  rw [max_eq_left hu, ← Ioc_union_Ioi_eq_Ioi hu,
    lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
    setLIntegral_congr_fun measurableSet_Ioi
      (fun r (hr : u < r) => ENNReal.ofReal_of_nonpos (by linarith)), lintegral_zero, add_zero,
    ← ofReal_integral_eq_lintegral_ofReal
      (by fun_prop : Continuous fun r : ℝ => u - r).integrableOn_Ioc
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => sub_nonneg.2 hr.2),
    ← intervalIntegral.integral_of_le hu,
    intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id]
  simp [integral_id]; ring_nf

theorem integrableGtMax_3 (x y : L2Filtration L) :
    Integrable (fun p : ℝ × ℝ => max (p.1 - p.2) 0 ^ 2 / 2) (jointRankMeasure x y) :=
  (memLpGtMeasure_3 x y).pos_part.integrable_sq.div_const 2

theorem ioiEqENNReal_5 (x y : L2Filtration L) : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (integratedRelativeRank x y r) =
    ENNReal.ofReal (∫ p, max (p.1 - p.2) 0 ^ 2 / 2 ∂jointRankMeasure x y) := by
  simp_rw [eNNRealIdentity_3, eNNRealIdentity_7]
  rw [lintegral_lintegral_swap (by fun_prop), ofReal_integral_eq_lintegral_ofReal
    (integrableGtMax_3 x y) (ae_of_all _ fun _ => by positivity)]
  simp_rw [ioiEqENNReal_4]

theorem integrableOnIoi (x y : L2Filtration L) : IntegrableOn (integratedRelativeRank x y) (Ioi 0) :=
  ⟨(antitoneInProof_3 x y).measurable.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ (valueNonneg_34 x y))).2
      (by simp [ioiEqENNReal_5])⟩

theorem ioiEqMax_2 (x y : L2Filtration L) :
    ∫ r in Ioi (0:ℝ), integratedRelativeRank x y r = ∫ p, max (p.1 - p.2) 0 ^ 2 / 2 ∂jointRankMeasure x y := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (valueNonneg_34 x y))
    (integral_nonneg fun _ => by positivity), ← ioiEqENNReal_5,
    ofReal_integral_eq_lintegral_ofReal (integrableOnIoi x y) (ae_of_all _ (valueNonneg_34 x y))]

theorem powEqIoi (x y : L2Filtration L) :
    l2Dist x y ^ 2 = 2 * ((∫ r in Ioi (0:ℝ), integratedRelativeRank x y r) + ∫ r in Ioi (0:ℝ), integratedRelativeRank y x r) := by
  rw [l2Dist, Real.sq_sqrt (mul_nonneg zero_le_two
    (integral_nonneg fun r => add_nonneg (valueNonneg_34 x y r) (valueNonneg_34 y x r))),
    integral_add (integrableOnIoi x y) (integrableOnIoi y x)]

theorem powEqMeasure (x y : L2Filtration L) : l2Dist x y ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂jointRankMeasure x y := by
  have hneg : Integrable (fun p : ℝ × ℝ => max (p.2 - p.1) 0 ^ 2 / 2) (jointRankMeasure x y) :=
    ((memLpGtMeasure_2 x y).sub (memLpGtMeasure x y)).pos_part.integrable_sq.div_const 2
  rw [powEqIoi, ioiEqMax_2 x y, ioiEqMax_2 y x, measureIdentity_8 x y,
    integral_map measurable_swap.aemeasurable (by fun_prop)]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [← integral_add (integrableGtMax_3 x y) hneg, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  rcases le_total p.1 p.2 with h | h <;> simp [h] <;> ring

end ArithmeticProofFramework.IntegrableSqMeasureTheory
