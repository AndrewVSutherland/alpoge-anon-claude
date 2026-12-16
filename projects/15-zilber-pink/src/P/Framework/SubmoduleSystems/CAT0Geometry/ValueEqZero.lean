module

public import P.Framework.SubmoduleSystems.CAT0Geometry.MaxBound
public import P.Framework.SubmoduleSystems.CAT0Geometry.ProdMkLeftHn

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.L2Filtration.InfEqLeftStepTheory
open RadialMetricAction
variable {L : Type*} [CompleteRankLattice L]

variable {x x' : L2Filtration L}

theorem measureIff : IsOpposite x x' ↔ ∀ᵐ p ∂jointRankMeasure x x', p.1 + p.2 = 0 := by
  have hi : Integrable (fun p : ℝ × ℝ => (p.1 + p.2) ^ 2) (jointRankMeasure x x') :=
    ((memLpGtMeasure x x').add (memLpGtMeasure_2 x x')).integrable_sq
  rw [IsOpposite, ← iffDistEqZeroDistIdentity, ← pow_eq_zero_iff two_ne_zero, powEqIntegral, measureIdentity_9,
    integral_map (by fun_prop) (by fun_prop),
    integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi]
  simp [EventuallyEq]

theorem measureIdentity_47 (h : IsOpposite x x') : jointRankMeasure x x' = x.rankMeasure.map fun a => (a, -a) := by
  rw [← map_fst_jointRankMeasure x x', Measure.map_map (by fun_prop) measurable_fst]
  refine Measure.map_id.symm.trans (Measure.map_congr ?_)
  filter_upwards [measureIff.1 h] with p hp
  exact Prod.ext rfl (by simp; linarith)

theorem negIdentity (h : IsOpposite x x') : x'.rankMeasure = x.rankMeasure.map Neg.neg := by
  rw [← map_snd_jointRankMeasure x x', measureIdentity_47 h, Measure.map_map measurable_snd (by fun_prop)]
  rfl

theorem negIdentityIntegralMapEq (h : IsOpposite x x') : x'.firstMoment = -x.firstMoment := by
  rw [measureIdentity_6 x x', measureIdentity_7 x x', ← integral_neg]
  exact integral_congr_ae (by filter_upwards [measureIff.1 h] with p hp; linarith)

theorem stepEqReal (h : IsOpposite x x') (a b : ℝ) :
    val (x.step a ⊓ x'.step (-b)) = x.rankMeasure.real (Icc a b) := by
  rw [← jointRankMeasure_Ici_prod_Ici, measureIdentity_47 h,
    map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
  congr 1
  ext
  simp

theorem stepBoundInProof_61 (h : IsOpposite x x') (a : ℝ) : totalRank L ≤ val (x.step a) + val (x'.step (-a)) := by
  have h2 : val (x'.step (-a)) = x.rankMeasure.real (Iic a) := by
    rw [← rankMeasure_Ici_eq_val_step, negIdentity h, map_measureReal_apply measurable_neg measurableSet_Ici]
    simp
  linarith [realEqStep_2 x a, measureReal_mono (μ := x.rankMeasure) (Iio_subset_Iic_self (a := a))]

theorem stepEqBot_15 (h : IsOpposite x x') {a b : ℝ} (hab : x.rankMeasure (Icc a b) = 0) :
    x.step a ⊓ x'.step (-b) = ⊥ :=
  CompleteRankLattice.aEqBot (by rw [stepEqReal h, measureReal_def, hab]; simp)

private theorem addIdentity_358 {S T : L} (h : S ⊓ T = ⊥) : val (S ⊔ T) = val S + val T := by
  simpa [h, CompleteRankLattice.val_bot] using RealValuedLattice.val_sup_add_val_inf S T

theorem isComplStep_2 (h : IsOpposite x x') {a : ℝ} (ha : x.rankMeasure {a} = 0) :
    IsCompl (x.step a) (x'.step (-a)) := by
  have hd : x.step a ⊓ x'.step (-a) = ⊥ := stepEqBot_15 h (by rwa [Icc_self])
  exact IsCompl.of_eq hd
    (CompleteRankLattice.aEqTop ((stepBoundInProof_61 h a).trans (addIdentity_358 hd).ge))

private def aevalEqZero_3 (c : ℝ) : ℝ → ℝ := fun b => if c < b then 1 else 0

private theorem monoUnfold_2 (c : ℝ) : PrimesPminLogPminData (aevalEqZero_3 c) where
  mono b d _ := by
    unfold aevalEqZero_3
    split_ifs <;> linarith
  rankLePow := ⟨1, fun b => by
    unfold aevalEqZero_3
    split_ifs <;> simp
    positivity⟩

private theorem iffUnfold_4 {c b : ℝ} : 1 ≤ aevalEqZero_3 c b ↔ c < b := by
  unfold aevalEqZero_3
  split_ifs <;> simp [*]

private theorem monotoneId : PrimesPminLogPminData (id : ℝ → ℝ) :=
  ⟨monotone_id, 1, fun a => by simp only [id, one_mul]; linarith⟩

theorem isComplMemIoi_2 (h : IsOpposite x x') (a : ℝ) : IsCompl (x.step a) (⨆ b ∈ Ioi (-a), x'.step b) := by
  have hl := monoUnfold_2 (-a)
  have hlm := hl.mono.measurable
  have hT : (comp _ hl x').step 1 = ⨆ b ∈ Ioi (-a), x'.step b := by
    simp [comp_step, iffUnfold_4]
  have key := measureIdentity_10 id _ monotoneId hl x x'
  rw [monotoneIdEqX, measureIdentity_47 h, Measure.map_map (by fun_prop) (by fun_prop)] at key
  have hT' : val (⨆ b ∈ Ioi (-a), x'.step b) = x.rankMeasure.real (Iio a) := by
    rw [← hT, ← measureEqStep_3 x, key,
      map_measureReal_apply (by fun_prop) (MeasurableSet.univ.prod measurableSet_Ici)]
    congr 1
    ext
    simp [iffUnfold_4]
  have hinf : val (x.step a ⊓ ⨆ b ∈ Ioi (-a), x'.step b) = 0 := by
    rw [← hT, ← jointRankMeasure_Ici_prod_Ici x, key,
      map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
    convert measureReal_empty (μ := x.rankMeasure)
    ext
    simp [iffUnfold_4]
  have hd := CompleteRankLattice.aEqBot hinf.le
  refine IsCompl.of_eq hd (CompleteRankLattice.aEqTop ?_)
  rw [addIdentity_358 hd, hT']
  linarith [realEqStep_2 x a]

private theorem measureInProof_17 {a b : ℝ} (h : IsCompl (x.step a) (x'.step b)) :
    ∀ᵐ p ∂jointRankMeasure x x', ¬(a ≤ p.1 ∧ b ≤ p.2) ∧ (a ≤ p.1 ∨ b ≤ p.2) := by
  have hinf : (jointRankMeasure x x').real (Ici a ×ˢ Ici b) = 0 := by
    rw [jointRankMeasure_Ici_prod_Ici, h.inf_eq_bot, CompleteRankLattice.val_bot]
  have hu := measureReal_union_add_inter (μ := jointRankMeasure x x') (s := Ici a ×ˢ (univ : Set ℝ))
    (MeasurableSet.univ.prod (measurableSet_Ici (a := b)))
  rw [prod_inter_prod, inter_univ, univ_inter, hinf, measureEqStep_2, measureEqStep_3] at hu
  have hc : (jointRankMeasure x x').real (Ici a ×ˢ univ ∪ univ ×ˢ Ici b)ᶜ = 0 := by
    rw [measureReal_compl
      ((measurableSet_Ici.prod .univ).union (MeasurableSet.univ.prod measurableSet_Ici)), measureIdentity_5]
    linarith [h.sup_eq_top ▸ addIdentity_358 h.inf_eq_bot, show val (⊤ : L) = totalRank L from rfl]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 hinf),
    mem_ae_iff.2 ((measureReal_eq_zero_iff).1 hc)] with p h1 h2
  exact ⟨h1, by simpa using h2⟩

theorem matrixInProof_166 {D : Set ℝ} (hD : Dense D)
    (h : ∀ a ∈ D, IsCompl (x.step a) (x'.step (-a))) : IsOpposite x x' := by
  obtain ⟨t, hRangeEqBy, htc, htd⟩ := hD.exists_countable_dense_subset
  have := htc.to_subtype
  rw [measureIff]
  filter_upwards [ae_all_iff.2 fun a : t => measureInProof_17 (h a (hRangeEqBy a.2))] with p hp
  by_contra hNeInProof
  rcases lt_or_gt_of_ne hNeInProof with hlt | hgt
  · obtain ⟨a, ha, h1, h2⟩ := htd.exists_between (show p.1 < -p.2 by linarith)
    rcases (hp ⟨a, ha⟩).2 with h3 | h3 <;> simp only at h3 <;> linarith
  · obtain ⟨a, ha, h1, h2⟩ := htd.exists_between (show -p.2 < p.1 by linarith)
    exact (hp ⟨a, ha⟩).1 ⟨h2.le, by simp only; linarith⟩

theorem measurableMono (h : IsOpposite x x') (φ : ℝ → ℝ) (hφ : PrimesPminLogPminData φ) (hφ' : PrimesPminLogPminData fun a => -φ (-a)) :
    IsOpposite (comp φ hφ x) (comp _ hφ' x') := by
  have measurableInProof_43 := hφ.mono.measurable
  have hMonoIdentity_47 := hφ'.mono.measurable
  rw [measureIff, measureIdentity_10,
    ae_map_iff (by fun_prop) (measurableSet_eq_fun (by fun_prop) measurable_const)]
  filter_upwards [measureIff.1 h] with p hp
  simp [show -p.2 = p.1 by linarith]

theorem valueEqZero_141 (x : L2Filtration L) : ∀ᵐ a, x.rankMeasure {a} = 0 := by
  have hc : Set.Countable {a : ℝ | 0 < x.rankMeasure {a}} :=
    Measure.countable_meas_pos_of_disjoint_iUnion (fun _ => measurableSet_singleton _)
      (fun a b hab => disjoint_singleton.2 hab)
  rw [ae_iff]
  simpa [pos_iff_ne_zero] using hc.measure_zero volume

end ArithmeticProofFramework.L2Filtration.InfEqLeftStepTheory
