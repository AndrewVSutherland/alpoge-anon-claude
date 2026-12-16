module

public import P.Framework.SubmoduleSystems.L2Filtrations.MemLpGtMeasure

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.L2Filtration.IsUpperSetMeasurableSndTheory
variable {L : Type*} [CompleteRankLattice L]

section Limits
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] [SemilatticeSup ι]
  [Nonempty ι] [(atTop : Filter ι).IsCountablyGenerated] {s : ι → Set Ω} {u : ι → L}

theorem realIdentity_5 (hs : Monotone s) (hu : Monotone u) (h : ∀ i, μ.real (s i) = val (u i)) :
    μ.real (⋃ i, s i) = val (⨆ i, u i) :=
  tendsto_nhds_unique (((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iUnion_atTop hs)).congr h) (CompleteRankLattice.tendstoGtAtTop_7 hu)

theorem realIdentity_12 (hm : ∀ i, MeasurableSet (s i)) (hs : Antitone s) (hu : Antitone u)
    (h : ∀ i, μ.real (s i) = val (u i)) : μ.real (⋂ i, s i) = val (⨅ i, u i) :=
  tendsto_nhds_unique (((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iInter_atTop (fun i => (hm i).nullMeasurableSet) hs
      ⟨Classical.arbitrary ι, measure_ne_top _ _⟩)).congr h) (CompleteRankLattice.tendstoGtAtTop_6 hu)
end Limits

def distBound_4 (x y : L2Filtration L) (p : ℝ × ℝ) : L := x.step p.1 ⊓ y.step p.2

variable (x y : L2Filtration L)

theorem antitoneDistBound : Antitone (distBound_4 x y) := fun _ _ h => inf_le_inf (x.anti h.1) (y.anti h.2)

theorem realEqDistBound (p : ℝ × ℝ) : (jointRankMeasure x y).real (Ici p) = val (distBound_4 x y p) :=
  Ici_prod_eq p ▸ jointRankMeasure_Ici_prod_Ici x y p.1 p.2

theorem distBoundEqSup {ι : Type*} (p : ℝ × ℝ) (s : Finset ι) (f : ι → ℝ × ℝ) :
    distBound_4 x y p ⊓ s.sup (fun i => distBound_4 x y (f i)) = s.sup fun i => distBound_4 x y (p ⊔ f i) := by
  classical
  simpa [distBound_4, Finset.sup_image, Function.comp_def] using supIdentity_5 x.anti y.anti {p} (s.image f)

theorem realEqSup {ι : Type*} (s : Finset ι) (f : ι → ℝ × ℝ) :
    (jointRankMeasure x y).real (⋃ i ∈ s, Ici (f i)) = val (s.sup fun i => distBound_4 x y (f i)) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp [CompleteRankLattice.val_bot]
  | insert j s hj ih =>
    have e1 := measureReal_union_add_inter (μ := jointRankMeasure x y) (s := Ici (f j))
      (Finset.measurableSet_biUnion s fun i _ => measurableSet_Ici (a := f i))
      (measure_ne_top _ _) (measure_ne_top _ _)
    have e2 := RealValuedLattice.val_sup_add_val_inf (distBound_4 x y (f j)) (s.sup fun i => distBound_4 x y (f i))
    simp only [inter_iUnion₂, Ici_inter_Ici, ih, realEqDistBound] at e1
    rw [distBoundEqSup] at e2
    rw [Finset.set_biUnion_insert, Finset.sup_insert]
    linarith

theorem realEqDistBound_2 {ι : Type*} [Countable ι] (f : ι → ℝ × ℝ) :
    (jointRankMeasure x y).real (⋃ i, Ici (f i)) = val (⨆ i, distBound_4 x y (f i)) := by
  classical
  rw [iUnion_eq_iUnion_finset, iSup_eq_iSup_finset]
  exact realIdentity_5
    (fun _ _ h => iUnion₂_mono' fun i hi => ⟨i, Finset.mem_of_subset h hi, le_rfl⟩)
    (fun _ _ h => biSup_mono fun _ => Finset.mem_of_subset h)
    fun t => by rw [realEqSup, Finset.sup_eq_iSup]

theorem realEqDistBound_3 {ι κ : Type*} [Countable ι] [Countable κ] (f : ι → ℝ × ℝ)
    (g : κ → ℝ × ℝ) :
    (jointRankMeasure x y).real ((⋃ i, Ici (f i)) ∩ ⋃ k, Ici (g k)) =
      val ((⨆ i, distBound_4 x y (f i)) ⊓ ⨆ k, distBound_4 x y (g k)) := by
  have e1 := measureReal_union_add_inter (μ := jointRankMeasure x y) (s := ⋃ i, Ici (f i))
    (MeasurableSet.iUnion fun k => measurableSet_Ici (a := g k))
  have e3Impl := realEqDistBound_2 x y (Sum.elim f g)
  simp only [iUnion_sum, iSup_sum, Sum.elim_inl, Sum.elim_inr] at e3Impl
  rw [realEqDistBound_2 x y f, realEqDistBound_2 x y g] at e1
  linarith [RealValuedLattice.val_sup_add_val_inf (⨆ i, distBound_4 x y (f i)) (⨆ k, distBound_4 x y (g k))]

theorem distBoundEqStep (a : ℝ) : ⨆ n : ℕ, distBound_4 x y (a, -n) = x.step a := by
  have hm : Monotone fun n : ℕ => y.step (-n) := fun _ _ h => y.anti (by simpa)
  have htop : ⨆ n : ℕ, y.step (-n) = ⊤ := top_unique <| y.top ▸ iSup_le fun b =>
    (exists_nat_ge (-b)).elim fun n hn =>
      (y.anti (neg_le.1 hn)).trans (le_iSup (fun n : ℕ => y.step (-n)) n)
  exact (CompleteRankLattice.infLeInfLeftRelBoundEq hm.directed_le (x.step a)).symm.trans (by rw [htop, inf_top_eq])

theorem iciIdentity_7 (a : ℝ) : ⋃ n : ℕ, Ici (a, (-n : ℝ)) = {p : ℝ × ℝ | a ≤ p.1} := by
  ext p
  simp only [mem_iUnion, mem_Ici, Prod.le_def, mem_ofPred_eq]
  exact ⟨fun ⟨_, h, _⟩ => h, fun h => (exists_nat_ge (-p.2)).imp fun n hn => ⟨h, neg_le.1 hn⟩⟩

def HermiteCondition (c : ℝ) : Type := {q : ℚ × ℚ // c < q.1 + q.2}

instance (c : ℝ) : Countable (HermiteCondition c) := inferInstanceAs (Countable {q : ℚ × ℚ // c < q.1 + q.2})

def HermiteCondition.mvPolynomialEqAeval {c : ℝ} (q : HermiteCondition c) : ℝ × ℝ := (q.1.1, q.1.2)

theorem valuationLtOne_12 {c : ℝ} {p : ℝ × ℝ} (h : c < p.1 + p.2) : ∃ q : HermiteCondition c, q.mvPolynomialEqAeval ≤ p := by
  obtain ⟨q₁, h₁, h₁'⟩ := exists_rat_btwn (show p.1 - (p.1 + p.2 - c) / 2 < p.1 by linarith)
  obtain ⟨q₂, h₂, h₂'⟩ := exists_rat_btwn (show p.2 - (p.1 + p.2 - c) / 2 < p.2 by linarith)
  exact ⟨⟨(q₁, q₂), by push_cast; linarith⟩, h₁'.le, h₂'.le⟩

theorem iciEqAdd (c : ℝ) : ⋃ q : HermiteCondition c, Ici q.mvPolynomialEqAeval = {p : ℝ × ℝ | c < p.1 + p.2} := by
  ext p
  simp only [mem_iUnion, mem_Ici, mem_ofPred_eq]
  exact ⟨fun ⟨q, hq⟩ => (show c < q.mvPolynomialEqAeval.1 + q.mvPolynomialEqAeval.2 from q.2).trans_le (add_le_add hq.1 hq.2),
    valuationLtOne_12⟩

def mulMemOfReal (c : ℝ) : L := ⨆ q : HermiteCondition c, distBound_4 x y q.mvPolynomialEqAeval

theorem distBoundBound_4 {c : ℝ} {p : ℝ × ℝ} (h : c < p.1 + p.2) : distBound_4 x y p ≤ mulMemOfReal x y c := by
  obtain ⟨q, hq⟩ := valuationLtOne_12 h
  exact (antitoneDistBound x y hq).trans (le_iSup (fun q : HermiteCondition c => distBound_4 x y q.mvPolynomialEqAeval) q)

theorem antitoneInProof_15 : Antitone (mulMemOfReal x y) := fun _ _ h =>
  iSup_le fun q => distBoundBound_4 x y (h.trans_lt (show _ < q.mvPolynomialEqAeval.1 + q.mvPolynomialEqAeval.2 from q.2))

theorem realEqStep_5 (a c : ℝ) :
    (jointRankMeasure x y).real ({p | a ≤ p.1} ∩ {p | c < p.1 + p.2}) = val (x.step a ⊓ mulMemOfReal x y c) := by
  simpa only [iciIdentity_7, iciEqAdd, distBoundEqStep, mulMemOfReal] using
    realEqDistBound_3 x y (fun n : ℕ => (a, (-n : ℝ))) (fun q : HermiteCondition c => q.mvPolynomialEqAeval)

theorem stepEqIio_4 (c : ℝ) : (convolution x y).step c = ⨅ c' : Iio c, mulMemOfReal x y c' := by
  rw [stepEqIio_2]
  apply le_antisymm
  · refine le_iInf fun c' => ?_
    obtain ⟨m, h1, h2⟩ := exists_between c'.2
    exact (iInf₂_le m h2).trans (iSup_le fun a => distBoundBound_4 x y (p := (a, m - a)) (by simpa))
  · refine le_iInf₂ fun c' hc' => (iInf_le _ ⟨c', hc'⟩).trans (iSup_le fun q => ?_)
    have hle : ((q.mvPolynomialEqAeval.1, c' - q.mvPolynomialEqAeval.1) : ℝ × ℝ) ≤ q.mvPolynomialEqAeval :=
      ⟨le_rfl, sub_le_iff_le_add'.2 (show c' < q.mvPolynomialEqAeval.1 + q.mvPolynomialEqAeval.2 from q.2).le⟩
    exact (antitoneDistBound x y hle).trans (le_iSup (fun a => x.step a ⊓ y.step (c' - a)) q.mvPolynomialEqAeval.1)

theorem evalIffEqMeasure : jointRankMeasure x (convolution x y) = (jointRankMeasure x y).map fun p => (p.1, p.1 + p.2) := by
  refine measureIdentity x (convolution x y) fun a b => ?_
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
  obtain ⟨d, hd, hdb, hdt⟩ := exists_seq_strictMono_tendsto b
  have hpre : (fun p : ℝ × ℝ => (p.1, p.1 + p.2)) ⁻¹' (Ici a ×ˢ Ici b) =
      ⋂ n, ({p : ℝ × ℝ | a ≤ p.1} ∩ {p | d n < p.1 + p.2}) :=
    ext fun p => ⟨fun h => mem_iInter.2 fun n => ⟨h.1, (hdb n).trans_le h.2⟩,
      fun h => ⟨(mem_iInter.1 h 0).1, le_of_tendsto' hdt fun n => (mem_iInter.1 h n).2.le⟩⟩
  rw [hpre, realIdentity_12 (s := fun n => {p : ℝ × ℝ | a ≤ p.1} ∩ {p | d n < p.1 + p.2})
    (u := fun n => x.step a ⊓ mulMemOfReal x y (d n)) (fun _ => by measurability)
    (fun _ _ h => inter_subset_inter_right _ fun _ hp => (hd.monotone h).trans_lt hp)
    (fun _ _ h => inf_le_inf_left _ (antitoneInProof_15 x y (hd.monotone h)))
    (fun n => realEqStep_5 x y a (d n)), ← inf_iInf, stepEqIio_4]
  congr 2
  refine le_antisymm (le_iInf fun c' => ?_) (le_iInf fun n => iInf_le_of_le ⟨d n, hdb n⟩ le_rfl)
  obtain ⟨n, hn⟩ := (hdt.eventually (lt_mem_nhds c'.2)).exists
  exact iInf_le_of_le n (antitoneInProof_15 x y hn.le)

theorem addIdentity_60 : (convolution x y).rankMeasure = (jointRankMeasure x y).map fun p => p.1 + p.2 := by
  rw [← map_snd_jointRankMeasure x (convolution x y), evalIffEqMeasure, Measure.map_map measurable_snd (by fun_prop)]
  rfl

end ArithmeticProofFramework.L2Filtration.IsUpperSetMeasurableSndTheory
