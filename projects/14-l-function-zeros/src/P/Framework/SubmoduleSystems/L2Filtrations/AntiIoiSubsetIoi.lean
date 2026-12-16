module

public import P.Framework.SubmoduleSystems.L2Filtrations.L2Filtration

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.LeIInfLeISupTheory
open RealValuedLattice CompleteRankLattice

structure LimTendstoAtTopAntiData (w : ℝ → ℝ) : Prop where
  lim : Tendsto w atTop (𝓝 0)
  int : ∃ r, IntegrableOn (fun a => a * w a) (Ioi r)

theorem LimTendstoAtTopAntiData.aevalIff : LimTendstoAtTopAntiData fun _ => 0 := ⟨tendsto_const_nhds, 0, by simp⟩

theorem LimTendstoAtTopAntiData.add {u w : ℝ → ℝ} (hu : LimTendstoAtTopAntiData u) (hw : LimTendstoAtTopAntiData w) : LimTendstoAtTopAntiData fun a => u a + w a := by
  obtain ⟨r, hr⟩ := hu.int
  obtain ⟨r', hr'⟩ := hw.int
  refine ⟨by simpa using hu.lim.add hw.lim, max r r', ?_⟩
  simp only [mul_add]
  exact (hr.mono_set (Ioi_subset_Ioi (le_max_left r r'))).add
    (hr'.mono_set (Ioi_subset_Ioi (le_max_right r r')))

theorem LimTendstoAtTopAntiData.algebraMapInProof_6 {w : ℝ → ℝ} (hw : LimTendstoAtTopAntiData w) (C : ℝ) : LimTendstoAtTopAntiData fun a => C * w a := by
  obtain ⟨r, hr⟩ := hw.int
  exact ⟨by simpa using hw.lim.const_mul C, r, by simp only [mul_left_comm]; exact hr.const_mul C⟩

theorem LimTendstoAtTopAntiData.evalLePow {w : ℝ → ℝ} (hw : LimTendstoAtTopAntiData w) {k : ℝ} (hk : 0 < k) : LimTendstoAtTopAntiData fun a => w (a / k) := by
  obtain ⟨r, hr⟩ := hw.int
  refine ⟨hw.lim.comp (tendsto_id.atTop_div_const hk), r * k, ?_⟩
  have h := (integrableOn_Ioi_comp_mul_right_iff (fun t => t * w t) (r * k) (inv_pos.2 hk)).2
    (by rwa [mul_inv_cancel_right₀ hk.ne'])
  refine IntegrableOn.congr_fun (h.const_mul k) (fun a _ => ?_) measurableSet_Ioi
  field_simp

theorem LimTendstoAtTopAntiData.integrableOnGtIoc {v w : ℝ → ℝ} (hw : LimTendstoAtTopAntiData w) (anti : Antitone v)
    (nonneg : ∀ a, 0 ≤ v a) (le : ∀ᶠ a in atTop, v a ≤ w a) :
    IntegrableOn (fun a => a * v a) (Ioi 0) := by
  obtain ⟨r, hr⟩ := hw.int
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 le
  obtain ⟨R, hrR, hByIdentity_309, hR⟩ : ∃ R, r ≤ R ∧ R₀ ≤ R ∧ 0 ≤ R := ⟨max r (max R₀ 0), by simp⟩
  rw [← Ioc_union_Ioi_eq_Ioi hR]
  refine IntegrableOn.union (IntegrableOn.mono_set ?_ Ioc_subset_Icc_self) ?_
  · exact (anti.locallyIntegrable.integrableOn_isCompact isCompact_Icc).continuousOn_mul
      continuousOn_id isCompact_Icc
  refine Integrable.mono' (hr.mono_set (Ioi_subset_Ioi hrR))
    (measurable_id.mul anti.measurable).aestronglyMeasurable.restrict
    (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_)
  have ha0 : 0 ≤ a := hR.trans ha.le
  rw [Real.norm_of_nonneg (mul_nonneg ha0 (nonneg a))]
  exact mul_le_mul_of_nonneg_left (hR₀ a (hByIdentity_309.trans ha.le)) ha0

variable {L : Type*} [CompleteRankLattice L]

theorem integrableOnIff (v : ℝ → ℝ) :
    IntegrableOn (fun a => a * v a) (Iio 0) ↔ IntegrableOn (fun a => a * v (-a)) (Ioi 0) := by
  have e := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (MeasurableEquiv.neg ℝ).measurableEmbedding (f := fun a => a * v a) (s := Iio 0)
  rw [show Neg.neg ⁻¹' Iio (0 : ℝ) = Ioi 0 by ext; simp] at e
  simpa [Function.comp_def, neg_mul, IntegrableOn] using e.symm

theorem stepGt_7 (x : L2Filtration L) : LimTendstoAtTopAntiData fun a => val (x.step a) :=
  ⟨by simpa [x.bot, CompleteRankLattice.val_bot] using CompleteRankLattice.tendstoGtAtTop_6 x.anti, 0, x.integrableOn_Ioi_mul_val⟩

theorem stepGt_15 (x : L2Filtration L) : LimTendstoAtTopAntiData fun a => totalRank L - val (x.step (-a)) := by
  have h := (CompleteRankLattice.tendstoGtAtTop_7 fun a b h => x.anti (neg_le_neg h)).const_sub (totalRank L)
  rw [neg_surjective.iSup_comp x.step, x.top] at h
  exact ⟨by simpa [totalRank] using h, 0,
    (integrableOnIff fun a => totalRank L - val (x.step a)).1 x.integrableOn_Iio_mul_sub_val⟩

def IioCondition_2 (s : ℝ → L) : Prop := ∀ a, ⨅ b ∈ Iio a, s b ≤ s a

theorem antiLeAntisymm {s : ℝ → L} (anti : Antitone s) (left : IioCondition_2 s) {u w : ℝ → ℝ}
    (hu : LimTendstoAtTopAntiData u) (hw : LimTendstoAtTopAntiData w) (hi : ∀ᶠ a in atTop, val (s a) ≤ u a)
    (lo : ∀ᶠ a in atTop, totalRank L - val (s (-a)) ≤ w a) : IsL2Filtration s := by
  refine ⟨anti, fun a => le_antisymm (le_iInf₂ fun b hb => anti (le_of_lt hb)) (left a), ?_, ?_,
    hu.integrableOnGtIoc (fun a b h => strictMonotoneLe (anti h)) (fun a => padicValRatNonneg _) hi, ?_⟩
  · refine aEqTop (le_of_tendsto (f := fun a => totalRank L - w a)
      (by simpa using hw.lim.const_sub (totalRank L)) (lo.mono fun a h => ?_))
    linarith [strictMonotoneLe (le_iSup s (-a))]
  · exact aEqBot (ge_of_tendsto hu.lim (hi.mono fun a h => (strictMonotoneLe (iInf_le s a)).trans h))
  · exact (integrableOnIff fun a => totalRank L - val (s a)).2
      (hw.integrableOnGtIoc (fun a b h => sub_le_sub_left (strictMonotoneLe (anti (neg_le_neg h))) _)
        (fun a => sub_nonneg.2 (leTopOrdNonnegLe _)) lo)

theorem antiStepGt {s : ℝ → L} (anti : Antitone s) (left : IioCondition_2 s) (x y : L2Filtration L) {k : ℝ}
    (hk : 0 < k) (hi : ∀ᶠ a in atTop, s a ≤ x.step (a / k))
    (lo : ∀ᶠ a in atTop, y.step (-(a / k)) ≤ s (-a)) : IsL2Filtration s :=
  antiLeAntisymm anti left ((stepGt_7 x).evalLePow hk) ((stepGt_15 y).evalLePow hk)
    (hi.mono fun _ h => strictMonotoneLe h) (lo.mono fun _ h => sub_le_sub_left (strictMonotoneLe h) _)

theorem antiAevalIff {s : ℝ → L} (anti : Antitone s) (left : IioCondition_2 s)
    (hi : ∀ᶠ a in atTop, s a = ⊥) (lo : ∀ᶠ a in atTop, s (-a) = ⊤) : IsL2Filtration s :=
  antiLeAntisymm anti left LimTendstoAtTopAntiData.aevalIff LimTendstoAtTopAntiData.aevalIff (hi.mono fun _ h => by simp [h, CompleteRankLattice.val_bot])
    (lo.mono fun _ h => by simp [h, totalRank])

theorem iioCondition {s : ℝ → L} (h : ∀ a, ∀ᶠ b in 𝓝[<] a, s b ≤ s a) : IioCondition_2 s := by
  intro a
  obtain ⟨b, hb, hb'⟩ := ((h a).and eventually_mem_nhdsWithin).exists
  exact (iInf₂_le b hb').trans hb

theorem iffLeOrGtFilterUpwards (a c : ℝ) : ∀ᶠ b in 𝓝[<] a, b ≤ c ↔ a ≤ c := by
  rcases le_or_gt a c with h | h
  · exact eventually_mem_nhdsWithin.mono fun b hb => iff_of_true ((le_of_lt hb).trans h) h
  · exact Eventually.mono (Ioo_mem_nhdsLT h) fun b hb =>
      iff_of_false (not_le.2 hb.1) (not_le.2 h)

theorem sLeStep (x : L2Filtration L) {S : L} {a : ℝ} (h : ∀ b < a, S ≤ x.step b) : S ≤ x.step a := by
  rw [x.left a]
  exact le_iInf₂ h

theorem directedGtStep (x : L2Filtration L) (a : ℝ) : Directed (· ≥ ·) fun b : Iio a => x.step b :=
  fun i j => ⟨⟨max (i : ℝ) j, max_lt i.2 j.2⟩, x.anti (le_max_left _ _), x.anti (le_max_right _ _)⟩

theorem stepEqIio_3 (x : L2Filtration L) (a : ℝ) : x.step a = ⨅ b : Iio a, x.step b := by
  rw [x.left a, iInf_subtype']

theorem stepGt_14 (x : L2Filtration L) {g : ℝ → ℝ} (mono : Monotone g)
    (left : ∀ a, ∀ b < g a, ∃ c < a, b ≤ g c) {k : ℝ} (hk : 0 < k)
    (hi : ∀ᶠ a in atTop, a / k ≤ g a) (lo : ∀ᶠ a in atTop, g (-a) ≤ -(a / k)) :
    IsL2Filtration fun a => x.step (g a) := by
  refine antiStepGt (fun a b h => x.anti (mono h)) (fun a => sLeStep x fun b hb => ?_) x x hk
    (hi.mono fun _ h => x.anti h) (lo.mono fun _ h => x.anti h)
  obtain ⟨c, hc, hbc⟩ := left a b hb
  exact (iInf₂_le c hc).trans (x.anti hbc)

end ArithmeticProofFramework.LeIInfLeISupTheory
