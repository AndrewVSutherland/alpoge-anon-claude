module

public import P.Framework.SubmoduleSystems.L2Filtrations.MulMemOfReal

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.L2Filtration.IsUpperSetMeasurableSndTheory
variable {L : Type*} [CompleteRankLattice L]

private theorem antitoneLeB {U : Set ℝ} (hNeInProof : U.Nonempty) :
    ∃ a : ℕ → ℝ, Antitone a ∧ (∀ n, a n ∈ U) ∧ ∀ b ∈ U, ∃ n, a n ≤ b := by
  by_cases hminImpl : ∃ m ∈ U, ∀ b ∈ U, m ≤ b
  · obtain ⟨m, hm, hle⟩ := hminImpl
    exact ⟨fun _ => m, antitone_const, fun _ => hm, fun b hb => ⟨0, hle b hb⟩⟩
  push Not at hminImpl
  obtain ⟨u, hu, -, hlim, hmem⟩ :=
    (isGLB_sInf (((↑) : ℝ → EReal) '' U)).exists_seq_antitone_tendsto (hNeInProof.image _)
  choose a haU hau using hmem
  refine ⟨a, fun m n h => by simpa [← hau] using hu h, haU, fun b hb => ?_⟩
  obtain ⟨c, hc, hcb⟩ := hminImpl b hb
  have hlt := (sInf_le (mem_image_of_mem _ hc)).trans_lt (EReal.coe_lt_coe_iff.2 hcb)
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hlt)).exists
  exact ⟨n, by simpa [← hau] using hn.le⟩

private theorem leAntisymmISupMem {α : Type*} [CompleteLattice α] {f : ℝ → α} (hf : Antitone f)
    {U : Set ℝ} {a : ℕ → ℝ} (haU : ∀ n, a n ∈ U) (hValuedStrictBound : ∀ b ∈ U, ∃ n, a n ≤ b) :
    ⨆ b ∈ U, f b = ⨆ n, f (a n) :=
  le_antisymm (iSup₂_le fun b hb => (hValuedStrictBound b hb).elim fun n hn => (hf hn).trans (le_iSup (f ∘ a) n))
    (iSup_le fun n => le_iSup₂_of_le (a n) (haU n) le_rfl)

theorem realEqStep_4 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (z : L2Filtration L) (w : L)
    {s : ℝ → Set Ω} (hs : Antitone s) (h : ∀ a, μ.real (s a) = val (w ⊓ z.step a)) {U : Set ℝ}
    (hU : U.OrdConnected) : μ.real (⋃ a ∈ U, s a) = val (w ⊓ ⨆ a ∈ U, z.step a) := by
  rcases U.eq_empty_or_nonempty with rfl | hNeInProof
  · simp [CompleteRankLattice.val_bot]
  obtain ⟨a, ha, haU, hValuedStrictBound⟩ := antitoneLeB hNeInProof
  have hmono : Monotone fun n => z.step (a n) := Antitone.comp z.anti ha
  rw [show ⋃ b ∈ U, s b = _ from leAntisymmISupMem hs haU hValuedStrictBound,
    leAntisymmISupMem z.anti haU hValuedStrictBound, CompleteRankLattice.infLeInfLeftRelBoundEq hmono.directed_le]
  exact realIdentity_5 (Antitone.comp hs ha) (monotone_const.inf hmono) fun n => h (a n)

theorem iciEqU {U : Set ℝ} (hU : IsUpperSet U) : ⋃ a ∈ U, Ici a = U :=
  Subset.antisymm (iUnion₂_subset fun _ ha _ hat => hU hat ha) fun _ ht => mem_biUnion ht le_rfl

theorem measureEqStep_5 (x y : L2Filtration L) {U V : Set ℝ} (hU : IsUpperSet U) (hV : IsUpperSet V) :
    (jointRankMeasure x y).real (U ×ˢ V) = val ((⨆ a ∈ U, x.step a) ⊓ ⨆ b ∈ V, y.step b) := by
  have mulLeAdd : ∀ a, (jointRankMeasure x y).real (Ici a ×ˢ V) = val (x.step a ⊓ ⨆ b ∈ V, y.step b) := fun a => by
    rw [← realEqStep_4 (s := fun b => Ici a ×ˢ Ici b) y (x.step a)
      (fun b c h => prod_mono subset_rfl (Ici_subset_Ici.2 h)) (jointRankMeasure_Ici_prod_Ici x y a) hV.ordConnected,
      ← prod_iUnion₂, iciEqU hV]
  rw [inf_comm, ← realEqStep_4 (s := fun a => Ici a ×ˢ V) x _
    (fun a c h => prod_mono (Ici_subset_Ici.2 h) subset_rfl) (fun a => by rw [mulLeAdd, inf_comm])
    hU.ordConnected, ← iUnion₂_prod_const, iciEqU hU]

theorem measureIdentity_10 (φ ψ : ℝ → ℝ) (hφ : PrimesPminLogPminData φ) (hψ : PrimesPminLogPminData ψ) (x y : L2Filtration L) :
    jointRankMeasure (comp φ hφ x) (comp ψ hψ y) = (jointRankMeasure x y).map fun p => (φ p.1, ψ p.2) := by
  have := hφ.mono.measurable
  have := hψ.mono.measurable
  refine measureIdentity _ _ fun a b => ?_
  rw [measureReal_def, Measure.map_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici),
    ← measureReal_def, comp_step, comp_step]
  exact measureEqStep_5 x y (U := {t | a ≤ φ t}) (V := {t | b ≤ ψ t})
    (fun _ _ h h' => h'.trans (hφ.mono h)) fun _ _ h h' => h'.trans (hψ.mono h)

theorem measureIdentity_12 (x : L2Filtration L) : jointRankMeasure x x = x.rankMeasure.map fun a => (a, a) := by
  refine measureIdentity _ _ fun a b => ?_
  have hpre : (fun t : ℝ => (t, t)) ⁻¹' (Ici a ×ˢ Ici b) = Ici (max a b) := by ext; simp
  rw [measureReal_def, Measure.map_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici),
    ← measureReal_def, hpre, rankMeasure_Ici_eq_val_step]
  rcases le_total a b with h | h <;> simp [h, x.anti h]

theorem iciEqStep_2 (x : L2Filtration L) (a : ℝ) : ⨆ b ∈ Ici a, x.step b = x.step a :=
  le_antisymm (iSup₂_le fun _ hb => x.anti hb) (le_iSup₂_of_le a le_rfl le_rfl)

theorem mulGt_9 (t : ℝ≥0) : PrimesPminLogPminData fun a => (t : ℝ) * a :=
  ⟨fun a b hab => by gcongr, t, fun a => by rw [abs_mul, NNReal.abs_eq]; gcongr; linarith⟩

theorem evalIffEqMulGt (t : ℝ≥0) (x : L2Filtration L) : dilate t x = comp _ (mulGt_9 t) x := by
  refine L2Filtration.ext (funext fun a => ?_)
  rw [comp_step]
  rcases eq_or_ne t 0 with rfl | ht
  · by_cases ha : a ≤ 0 <;> simp [zModEqCone, constEqBot, ha, x.top]
  · have hsetImpl : {b : ℝ | a ≤ (t : ℝ) * b} = Ici (a / t) := by
      ext b
      simp [div_le_iff₀' (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht))]
    rw [hsetImpl, iciEqStep_2, evalIffEqStep ht]

theorem measureIdentity_13 (s t : ℝ≥0) (x y : L2Filtration L) :
    jointRankMeasure (dilate s x) (dilate t y) = (jointRankMeasure x y).map fun p => ((s : ℝ) * p.1, (t : ℝ) * p.2) := by
  rw [evalIffEqMulGt, evalIffEqMulGt, measureIdentity_10]

theorem monotoneId : PrimesPminLogPminData id :=
  ⟨monotone_id, ⟨1, fun a => by simp only [id, one_mul]; linarith [abs_nonneg a]⟩⟩

theorem monotoneIdEqX (x : L2Filtration L) : comp id monotoneId x = x :=
  L2Filtration.ext (funext fun a => by rw [comp_step]; exact iciEqStep_2 x a)

theorem indicatorInProof_4 {U : Set ℝ} (hU : IsUpperSet U) : PrimesPminLogPminData (U.indicator 1) :=
  ⟨fun a b hab => by by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;> simp_all [hU hab],
    1, fun a => by by_cases ha : a ∈ U <;> simp [ha]; positivity⟩

theorem stepEqIndicator (x : L2Filtration L) {U : Set ℝ} (hU : IsUpperSet U) :
    ofLatticeElement (⨆ b ∈ U, x.step b) = comp _ (indicatorInProof_4 hU) x := by
  refine L2Filtration.ext (funext fun a => ?_)
  rw [stepEqBot_2, comp_step]
  have hsetImpl : {b | a ≤ U.indicator 1 b} = if a ≤ 0 then univ else if a ≤ 1 then U else ∅ := by
    ext b
    by_cases b ∈ U <;> split_ifs <;> simp [*]
    linarith
  split_ifs at hsetImpl ⊢ <;> simp [hsetImpl, x.top]

end ArithmeticProofFramework.L2Filtration.IsUpperSetMeasurableSndTheory
