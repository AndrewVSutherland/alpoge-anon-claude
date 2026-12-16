module

public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.AddIdentity
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.MatrixIdentity

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace L2Filtration
open RadialMetricAction
variable {L : Type*} [CompleteRankLattice L]

theorem stepBoundInProof_3 (x y : L2Filtration L) (a b : ℝ) : x.step a ⊓ y.step b ≤ (x ⊞₂ y).step (a + b) := by
  rw [stepEqIcc]
  exact le_iInf₂ fun c hc =>
    le_iSup_of_le a (inf_le_inf_left _ (y.anti (by linarith [mem_Iio.1 hc])))

theorem xEqY_5 {x y : L2Filtration L} (h : ∀ a, x.step a ≤ y.step a) (hm : y.firstMoment ≤ x.firstMoment) :
    x = y :=
  xEqY_7 h hm

theorem zIdentity_6 {x y z : L2Filtration L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b))
    (hm : z.firstMoment ≤ x.firstMoment + y.firstMoment) : x ⊞₂ y = z :=
  xEqY_5 (stepBoundInProof_5 h) (by rw [addIdentity]; exact hm)

theorem zIdentityAddIdentityEq {x y z : L2Filtration L} (hd : ∀ (s : Finset ℝ) (c t : ℝ),
      (s.sup fun a => x.step a ⊓ y.step (c - a)) ⊓ z.step t ≤
        s.sup fun a => x.step a ⊓ y.step (c - a) ⊓ z.step t) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  refine zIdentity_6 (fun a b => ?_) (by simp only [addIdentity]; linarith)
  rw [stepEqIcc x (y ⊞₂ z), inf_comm]
  refine le_iInf₂ fun d (hd' : d < a + b) => ?_
  set c := (a + d - b) / 2 with hc
  have h : (x ⊞₂ y).step a ≤ ⨆ s : Finset ℝ, s.sup fun u => x.step u ⊓ y.step (c - u) := by
    rw [stepEqIcc]
    exact (iInf₂_le c (mem_Iio.2 (by linarith))).trans
      (iSup_le fun u => le_iSup_of_le {u} (by rw [Finset.sup_singleton]))
  refine (inf_le_inf_left _ h).trans ?_
  rw [CompleteRankLattice.infLeInfLeftRelBoundEq (Monotone.directed_le fun _ _ => Finset.sup_mono)]
  refine iSup_le fun s => ?_
  rw [inf_comm]
  refine (hd s c b).trans (Finset.sup_le fun u _ => le_iSup_of_le u ?_)
  rw [inf_assoc]
  exact inf_le_inf_left _ ((stepBoundInProof_3 y z (c - u) b).trans ((y ⊞₂ z).anti (by linarith)))

theorem tendstoGtStep_12 (y : L2Filtration L) : Tendsto (fun a => val (y.step a)) atTop (𝓝 0) := by
  simpa [y.bot, CompleteRankLattice.val_bot] using CompleteRankLattice.tendstoGtAtTop_6 y.anti

theorem antitoneAnti_2 {L' J : Type*} [CompleteRankLattice L'] [Fintype J] (y : J → L2Filtration L') {s : ℝ → L}
    (anti : Antitone s)
    (inc : ∀ a b, a ≤ b → val (s a) - val (s b) ≤ ∑ j, (val ((y j).step a) - val ((y j).step b)))
    (hi : ∀ a, val (s a) ≤ ∑ j, val ((y j).step a))
    (lo : ∀ a, totalRank L - val (s a) ≤ ∑ j, (totalRank L' - val ((y j).step a))) : IsL2Filtration s := by
  have hmeas : Measurable fun a => val (s a) :=
    (show Antitone fun a => val (s a) from fun a b h => RealValuedLattice.strictMonotoneLe (anti h)).measurable
  refine ⟨anti, fun a => ?_, ?_, ?_, ?_, ?_⟩
  · refine RealValuedLattice.aEqB_3 (le_iInf₂ fun b hb => anti hb.le) ?_
    have hg := (tendsto_const_nhds (x := val (s a))).add (tendsto_finsetSum Finset.univ
      fun j _ => (tendstoGtStep (y j) a).sub_const (val ((y j).step a)))
    simp only [sub_self, Finset.sum_const_zero, add_zero] at hg
    refine ge_of_tendsto hg (eventually_nhdsWithin_of_forall fun b hb => ?_)
    linarith [RealValuedLattice.strictMonotoneLe (iInf₂_le (f := fun b (_ : b ∈ Iio a) => s b) b hb), inc b a hb.le]
  · refine CompleteRankLattice.aEqTop (le_of_tendsto' (x := (atTop : Filter ℝ))
      (f := fun a => totalRank L - ∑ j, (totalRank L' - val ((y j).step (-a)))) ?_ fun a => ?_)
    · have h := fun j => CompleteRankLattice.tendstoGtAtTop_7 (a := fun a => (y j).step (-a))
        fun a b hab => (y j).anti (neg_le_neg hab)
      simp only [neg_surjective.iSup_comp, L2Filtration.top] at h
      simpa [totalRank] using (tendsto_const_nhds (x := totalRank L)).sub (tendsto_finsetSum Finset.univ
        fun j _ => (tendsto_const_nhds (x := totalRank L')).sub (h j))
    · linarith [lo (-a), RealValuedLattice.strictMonotoneLe (le_iSup s (-a))]
  · refine CompleteRankLattice.aEqBot (ge_of_tendsto' (x := (atTop : Filter ℝ))
      (f := fun a => ∑ j, val ((y j).step a)) ?_ fun a => ?_)
    · simpa using tendsto_finsetSum (Finset.univ : Finset J) fun j _ => tendstoGtStep_12 (y j)
    · exact (RealValuedLattice.strictMonotoneLe (iInf_le s a)).trans (hi a)
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun j _ => (y j).integrableOn_Ioi_mul_val)
      (measurable_id.mul hmeas).aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).2
        (Eventually.of_forall fun a (ha : 0 < a) => ?_))
    simpa [abs_of_pos ha, abs_of_nonneg (CompleteRankLattice.padicValRatNonneg _), ← Finset.mul_sum] using
      mul_le_mul_of_nonneg_left (hi a) ha.le
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun j _ => (y j).integrableOn_Iio_mul_sub_val.neg)
      (measurable_id.mul (measurable_const.sub hmeas)).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Iio).2
        (Eventually.of_forall fun a (ha : a < 0) => ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_of_neg ha,
      abs_of_nonneg (sub_nonneg.2 (CompleteRankLattice.leTopOrdNonnegLe _))]
    simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]
    nlinarith [lo a]

theorem stepIdentity_16 (x : L2Filtration L) :
    x.firstMoment = ∫ a, (val (x.step a) - if a ≤ 0 then totalRank L else 0) := by
  simpa only [topIdentity_3, top_inf_eq, totalRank] using stepIdentity_3 (⊤ : L) x

theorem sqEqSqValueNonnegLe (hm : totalRank L = 1) (x : L2Filtration L) : |x.firstMoment| ≤ radius x := by
  have h := matrixLeMul (ofLatticeElement (⊤ : L)) x
  rwa [topIdentity_3, (pow_eq_one_iff_of_nonneg (a := radius (ofLatticeElement (⊤ : L))) dist_nonneg
    two_ne_zero).1 ((powIdentity_5 ⊤).trans hm), one_mul] at h

end L2Filtration
end ArithmeticProofFramework
