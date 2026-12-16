module

public import P.Framework.SubmoduleSystems.L2Filtrations.IntOfRealOfNonpos

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.IntegrableSqMeasureTheory
open RealValuedLattice L2Filtration
variable {L : Type*} [CompleteRankLattice L]

theorem eNNRealLeC {μ : Measure ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {C : ℝ≥0∞}
    (hf : ∀ n, Measurable (f n))
    (lim : ∀ᵐ a ∂μ, Tendsto (fun n => f n a) atTop (𝓝 (g a)))
    (valuationLePow : ∀ᶠ n in atTop, ∫⁻ a, ENNReal.ofReal (f n a) ∂μ ≤ C) :
    ∫⁻ a, ENNReal.ofReal (g a) ∂μ ≤ C :=
  calc ∫⁻ a, ENNReal.ofReal (g a) ∂μ = ∫⁻ a, liminf (fun n => ENNReal.ofReal (f n a)) atTop ∂μ :=
        lintegral_congr_ae (lim.mono fun _ ha =>
          ((ENNReal.continuous_ofReal.tendsto _).comp ha).liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ a, ENNReal.ofReal (f n a) ∂μ) atTop :=
        lintegral_liminf_le fun n => (hf n).ennreal_ofReal
    _ ≤ C := liminf_le_of_frequently_le' valuationLePow.frequently

theorem eNNRealBound_27 (x y : L2Filtration L) :
    ∫⁻ a, ENNReal.ofReal (rankDistance (x.step a) (y.step a)) ≤ ENNReal.ofReal (√(totalRank L) * l2Dist x y) :=
  (ofReal_integral_eq_lintegral_ofReal (integrableGtStep_9 x y)
    (ae_of_all _ fun _ => valueNonneg_8 _ _)).ge.trans (ENNReal.ofReal_le_ofReal (integrableLeDist x y))

theorem summableGtStep_2 {x y : ℕ → L2Filtration L} (h : Summable fun n => l2Dist (x n) (y n)) :
    ∀ᵐ a, Summable fun n => rankDistance ((x n).step a) ((y n).step a) := by
  have fin : ∫⁻ a, ∑' n, ENNReal.ofReal (rankDistance ((x n).step a) ((y n).step a)) ≠ ∞ := by
    rw [lintegral_tsum fun n => (measurableGtStep_2 _ _).ennreal_ofReal.aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun n => eNNRealBound_27 _ _)
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n => mul_nonneg (Real.sqrt_nonneg _) (ioiNonneg _ _)) (h.mul_left _)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum fun n =>
    (measurableGtStep_2 (x n) (y n)).ennreal_ofReal) fin] with a ha
  simpa [ENNReal.toReal_ofReal (valueNonneg_8 _ _)] using ENNReal.summable_toReal ha.ne

theorem strictMonoGtStep {x : ℕ → L2Filtration L} {y : L2Filtration L}
    (h : Tendsto (fun n => l2Dist (x n) y) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ᵐ a, Tendsto (fun n => rankDistance ((x (k n)).step a) (y.step a)) atTop (𝓝 0) := by
  obtain ⟨k, hk, hlt⟩ := extraction_forall_of_eventually
    (P := fun n m => l2Dist (x m) y < (1 / 2 : ℝ) ^ n) fun n =>
      h.eventually (gt_mem_nhds (pow_pos (by norm_num) n))
  exact ⟨k, hk, (summableGtStep_2 (x := fun n => x (k n)) (y := fun _ => y)
    (.of_nonneg_of_le (fun n => ioiNonneg _ _) (fun n => (hlt n).le)
      summable_geometric_two)).mono fun a ha => ha.tendsto_atTop_zero⟩

theorem tendstoGtAtTop_62 {s : ℕ → L} (h : Summable fun n => rankDistance (s n) (s (n + 1))) :
    ∃ b, Tendsto (fun n => rankDistance (s n) b) atTop (𝓝 0) := by
  let _ : MetricSpace L := RealValuedLattice.metricSpaceInProof
  have _ := RealValuedLattice.isAdicCompleteIdeal_3 (L := L)
  have h' : Summable fun n => dist (s n) (s (n + 1)) := h
  exact ⟨_, tendsto_iff_dist_tendsto_zero.1
    (cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist h')).choose_spec⟩

theorem antitoneEqIio {u : ℕ → L2Filtration L}
    (h : ∀ᵐ a, ∃ s, Tendsto (fun n => rankDistance ((u n).step a) s) atTop (𝓝 0)) :
    ∃ y : ℝ → L, Antitone y ∧ (∀ a, y a = ⨅ b ∈ Iio a, y b) ∧
      ∀ᵐ a, Tendsto (fun n => rankDistance ((u n).step a) (y a)) atTop (𝓝 0) := by
  classical
  set A := {a : ℝ | ∃ s, Tendsto (fun n => rankDistance ((u n).step a) s) atTop (𝓝 0)}
  let w : ℝ → L := fun a => if ha : a ∈ A then ha.choose else ⊤
  have hw : ∀ a ∈ A, Tendsto (fun n => rankDistance ((u n).step a) (w a)) atTop (𝓝 0) := fun a ha => by
    simpa [w, ha] using ha.choose_spec
  have hOfMulPow_2 : ∀ a ∈ A, ∀ c ∈ A, c ≤ a → w a ≤ w c := fun a ha c hc hca =>
    xLeY_2 (hw a ha) (hw c hc) (Eventually.of_forall fun n => (u n).anti hca)
  let y : ℝ → L := fun a => ⨅ c ∈ A ∩ Iio a, w c
  have anti : Antitone y := fun a a' h => le_iInf₂ fun c hc => iInf₂_le c ⟨hc.1, hc.2.trans_le h⟩
  have hcoordEach : ∀ a ∈ A, w a ≤ y a := fun a ha => le_iInf₂ fun c hc => hOfMulPow_2 a ha c hc.1 hc.2.le
  have NumberFieldLamCondition : ∀ a ∈ A, ∀ a', a < a' → y a' ≤ w a := fun a ha a' h => iInf₂_le a ⟨ha, h⟩
  refine ⟨y, anti, fun a => le_antisymm (le_iInf₂ fun b hb => anti (le_of_lt hb))
    (le_iInf₂ fun c hc => ?_), ?_⟩
  · obtain ⟨b, hcb, hba⟩ := exists_between hc.2
    exact (iInf₂_le b hba).trans (iInf₂_le c ⟨hc.1, hcb⟩)
  · have hψ : Antitone fun a => val (y a) := fun a a' h => RealValuedLattice.strictMonotoneLe (anti h)
    filter_upwards [h, hψ.countable_not_continuousAt.ae_notMem volume] with a ha hca
    have hc : ContinuousAt (fun a => val (y a)) a := not_not.1 hca
    have hle : val (y a) ≤ val (w a) :=
      le_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi a)))
        (eventually_nhdsWithin_of_forall fun a' h' => RealValuedLattice.strictMonotoneLe (NumberFieldLamCondition a ha a' h'))
    rw [← RealValuedLattice.aEqB_3 (hcoordEach a ha) hle]
    exact hw a ha

theorem ioiLeENNReal_3 (x : L2Filtration L) : ∫⁻ t in Ioi (0:ℝ), x.rankMeasure {s | t ≤ |s|} * ENNReal.ofReal t ≤
    ENNReal.ofReal (∫ s, s ^ 2 ∂x.rankMeasure) := by
  have lc := lintegral_rpow_eq_lintegral_meas_le_mul (μ := x.rankMeasure) (f := fun s => |s|)
    (ae_of_all _ fun s => abs_nonneg s) (by fun_prop) two_pos
  norm_num [Real.rpow_two, sq_abs] at lc
  rw [ofReal_integral_eq_lintegral_ofReal (memLpInProof x).integrable_sq
    (ae_of_all _ fun s => sq_nonneg s), lc]
  exact le_mul_of_one_le_left zero_le (by norm_num)

theorem ioiLeENNReal (x : L2Filtration L) :
    ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t * val (x.step t)) ≤
      ENNReal.ofReal (∫ s, s ^ 2 ∂x.rankMeasure) := by
  refine (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_).trans (ioiLeENNReal_3 x)
  rw [ENNReal.ofReal_mul (le_of_lt ht), mul_comm, ← rankMeasure_Ici_eq_val_step, ofReal_measureReal]
  exact mul_le_mul' (measure_mono fun s hs => le_trans hs (le_abs_self s)) le_rfl

theorem ioiLeENNReal_2 (x : L2Filtration L) :
    ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t * (totalRank L - val (x.step (-t)))) ≤
      ENNReal.ofReal (∫ s, s ^ 2 ∂x.rankMeasure) := by
  refine (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_).trans (ioiLeENNReal_3 x)
  rw [ENNReal.ofReal_mul (le_of_lt ht), mul_comm, ← realEqStep_2, ofReal_measureReal]
  exact mul_le_mul' (measure_mono fun s (hs : s < -t) =>
    show t ≤ |s| by linarith [neg_le_abs s]) le_rfl

theorem tendstoGtAtTop_8 {s : ℕ → L} {b : L} (h : Tendsto (fun n => rankDistance (s n) b) atTop (𝓝 0)) :
    Tendsto (fun n => val (s n)) atTop (𝓝 (val b)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun n => by rw [Real.dist_eq]; exact subBound _ _) h

theorem cEqZero_17 {g : ℝ → ℝ} {c : ℝ} (int : IntegrableOn (fun t => t * g t) (Ioi 0))
    (hc : 0 ≤ c) (h : ∀ t, c ≤ g t) : c = 0 := by
  by_contra hNeInProof
  have hi : IntegrableOn (fun _ : ℝ => c) (Ioi 1) :=
    Integrable.mono' (int.mono_set (Ioi_subset_Ioi zero_le_one)) aestronglyMeasurable_const
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t (ht : 1 < t) => by
        rw [Real.norm_of_nonneg hc]
        exact (h t).trans (le_mul_of_one_le_left (hc.trans (h t)) ht.le)))
  exact hNeInProof (by simpa using (integrableOn_const_iff (C := c)).1 hi)

private theorem integrableOnIoi_8 {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {B : ℝ}
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g) (g0Impl : ∀ t ∈ Ioi (0:ℝ), 0 ≤ g t)
    (lim : ∀ᵐ t ∂(volume.restrict (Ioi 0)), Tendsto (fun n => f n t) atTop (𝓝 (g t)))
    (valuationLePow : ∀ n, ∫⁻ t in Ioi 0, ENNReal.ofReal (f n t) ≤ ENNReal.ofReal B) :
    IntegrableOn g (Ioi 0) :=
  ⟨hg.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal ((ae_restrict_iff' measurableSet_Ioi).2
    (ae_of_all _ g0Impl))).2 ((eNNRealLeC hf lim (.of_forall valuationLePow)).trans_lt
      ENNReal.ofReal_lt_top)⟩

theorem antitoneMeasurable {u : ℕ → L2Filtration L} {y : ℝ → L} {B : ℝ} (anti : Antitone y)
    (left : ∀ a, y a = ⨅ b ∈ Iio a, y b)
    (lim : ∀ᵐ a, Tendsto (fun n => rankDistance ((u n).step a) (y a)) atTop (𝓝 0))
    (valuationLePow : ∀ n, ∫ s, s ^ 2 ∂(u n).rankMeasure ≤ B) :
    IsL2Filtration y := by
  have mv : ∀ z : ℝ → L, Antitone z → Measurable fun a => val (z a) := fun z hz =>
    Antitone.measurable fun _ _ h => RealValuedLattice.strictMonotoneLe (hz h)
  have hPos : IntegrableOn (fun t => t * val (y t)) (Ioi 0) :=
    integrableOnIoi_8 (f := fun n t => t * val ((u n).step t))
      (fun n => measurable_id.mul (mv _ (u n).anti)) (measurable_id.mul (mv y anti))
      (fun t ht => mul_nonneg (le_of_lt ht) (L2Filtration.padicValRatNonneg _))
      (ae_restrict_of_ae (lim.mono fun t ht => (tendstoGtAtTop_8 ht).const_mul t))
      fun n => (ioiLeENNReal (u n)).trans (ENNReal.ofReal_le_ofReal (valuationLePow n))
  have hMeasurableIdentity_3 : ∀ z : ℝ → L, Antitone z → Measurable fun t : ℝ => t * (totalRank L - val (z (-t))) :=
    fun z hz => measurable_id.mul (measurable_const.sub ((mv z hz).comp measurable_neg))
  have argumentInProof_41 : IntegrableOn (fun t => t * (totalRank L - val (y (-t)))) (Ioi 0) :=
    integrableOnIoi_8 (f := fun n t => t * (totalRank L - val ((u n).step (-t))))
      (fun n => hMeasurableIdentity_3 _ (u n).anti) (hMeasurableIdentity_3 y anti)
      (fun t ht => mul_nonneg (le_of_lt ht) (sub_nonneg.2 (L2Filtration.leTopOrdNonnegLe _)))
      (ae_restrict_of_ae (((Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae
        lim).mono fun t ht => ((tendstoGtAtTop_8 ht).const_sub _).const_mul t))
      fun n => (ioiLeENNReal_2 (u n)).trans (ENNReal.ofReal_le_ofReal (valuationLePow n))
  have bot : ⨅ a, y a = ⊥ := CompleteRankLattice.aEqBot (le_of_eq
    (cEqZero_17 (g := fun t => val (y t)) hPos (L2Filtration.padicValRatNonneg _)
      fun t => RealValuedLattice.strictMonotoneLe (iInf_le y t)))
  have top : ⨆ a, y a = ⊤ := CompleteRankLattice.aEqTop (by
    linarith [cEqZero_17 (g := fun t => totalRank L - val (y (-t))) argumentInProof_41
      (sub_nonneg.2 (L2Filtration.leTopOrdNonnegLe (⨆ a, y a)))
      fun t => sub_le_sub_left (RealValuedLattice.strictMonotoneLe (le_iSup y (-t))) _])
  refine ⟨anti, left, top, bot, hPos, ?_⟩
  rw [← (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]
  simpa [Function.comp_def, neg_preimage, neg_Iio] using argumentInProof_41.neg

theorem integralBound_10 (x y : L2Filtration L) :
    ∫ s, s ^ 2 ∂x.rankMeasure ≤ 2 * l2Dist x y ^ 2 + 2 * ∫ s, s ^ 2 ∂y.rankMeasure := by
  have h1 := ((memLpGtMeasure_3 x y).integrable_sq).const_mul 2
  have h2 := ((memLpGtMeasure_2 x y).integrable_sq).const_mul 2
  rw [← map_fst_jointRankMeasure x y, ← map_snd_jointRankMeasure x y,
    integral_map measurable_fst.aemeasurable (by fun_prop),
    integral_map measurable_snd.aemeasurable (by fun_prop), powEqMeasure, ← integral_const_mul,
    ← integral_const_mul, ← integral_add h1 h2]
  exact integral_mono (memLpGtMeasure x y).integrable_sq (h1.add h2) fun p => by
    nlinarith [sq_nonneg (p.1 - 2 * p.2)]

theorem addLeStep (x y v : L2Filtration L) (r : ℝ) :
    integratedRelativeRank x y r + integratedRelativeRank y x r ≤ integratedRelativeRank x v r + integratedRelativeRank v x r + ∫ a, rankDistance (v.step a) (y.step a) := by
  have h1 := addBound_146 x v y r 0
  have h2 := addBound_146 y v x 0 r
  simp only [add_zero, zero_add] at h1 h2
  have h3 : integratedRelativeRank v y 0 + integratedRelativeRank y v 0 = ∫ a, rankDistance (v.step a) (y.step a) := by
    simpa [L2Filtration.integratedRelativeRank, relIdentity_2] using (integral_add (integrableGtRel v y 0) (integrableGtRel y v 0)).symm
  linarith

theorem ioiEqENNReal_6 (x y : L2Filtration L) :
    ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (integratedRelativeRank x y r + integratedRelativeRank y x r) =
      ENNReal.ofReal (l2Dist x y ^ 2 / 2) := by
  rw [powEqIoi, ← integral_add (integrableOnIoi x y) (integrableOnIoi y x),
    mul_div_cancel_left₀ _ two_ne_zero,
    ofReal_integral_eq_lintegral_ofReal (f := fun r => integratedRelativeRank x y r + integratedRelativeRank y x r)
      ((integrableOnIoi x y).add (integrableOnIoi y x))
      (ae_of_all _ fun r => add_nonneg (valueNonneg_34 _ _ _) (valueNonneg_34 _ _ _))]

theorem cBound_15 {x y : L2Filtration L} {v : ℕ → L2Filtration L} {C : ℝ} (hC : 0 ≤ C)
    (lim : Tendsto (fun n => ∫ a, rankDistance ((v n).step a) (y.step a)) atTop (𝓝 0))
    (valuationLePow : ∀ᶠ n in atTop, l2Dist x (v n) ≤ C) : l2Dist x y ≤ C := by
  have hε : ∀ n, 0 ≤ ∫ a, rankDistance ((v n).step a) (y.step a) := fun n =>
    integral_nonneg fun a => valueNonneg_8 _ _
  have hm : ∀ a b : L2Filtration L, Measurable (integratedRelativeRank a b) := fun a b => (antitoneInProof_3 a b).measurable
  have key : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (integratedRelativeRank x y r + integratedRelativeRank y x r) ≤
      ENNReal.ofReal (C ^ 2 / 2) := by
    refine eNNRealLeC
      (f := fun n r => min (integratedRelativeRank x y r + integratedRelativeRank y x r) (integratedRelativeRank x (v n) r + integratedRelativeRank (v n) x r))
      (fun n => ((hm x y).add (hm y x)).min ((hm _ _).add (hm _ _)))
      (ae_of_all _ fun r => ?_) (valuationLePow.mono fun n hn => ?_)
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using lim.const_sub (integratedRelativeRank x y r + integratedRelativeRank y x r)) tendsto_const_nhds
        (fun n => le_min (by linarith [hε n]) (by linarith [addLeStep x y (v n) r]))
        fun n => min_le_left _ _
    · refine (lintegral_mono fun r => ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans ?_
      rw [ioiEqENNReal_6]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [ioiNonneg x (v n)])
  rw [ioiEqENNReal_6, ENNReal.ofReal_le_ofReal_iff (by positivity)] at key
  nlinarith [ioiNonneg x y]

theorem tendstoGtStep_2 (p : L) {s : ℕ → L} {b : L} (h : Tendsto (fun n => rankDistance (s n) b) atTop (𝓝 0)) :
    Tendsto (fun n => rankDistance p (s n)) atTop (𝓝 (rankDistance p b)) := by
  let _ : MetricSpace L := RealValuedLattice.metricSpaceInProof
  have h' : Tendsto (fun n => dist (s n) b) atTop (𝓝 0) := h
  exact tendsto_const_nhds.dist (tendsto_iff_dist_tendsto_zero.2 h')

theorem tendstoGtAtTop_41 (u : ℕ → L2Filtration L)
    (h : ∀ N n m, N ≤ n → N ≤ m → l2Dist (u n) (u m) < (1 / 2) ^ N) :
    ∃ y, Tendsto (fun n => l2Dist (u n) y) atTop (𝓝 0) := by
  obtain ⟨y, anti, left, lim⟩ := antitoneEqIio (u := u)
    ((summableGtStep_2 (x := u) (y := fun n => u (n + 1)) (.of_nonneg_of_le
      (fun n => ioiNonneg _ _) (fun n => (h n n (n + 1) le_rfl n.le_succ).le)
      summable_geometric_two)).mono fun a ha =>
      tendstoGtAtTop_62 (s := fun n => (u n).step a) ha)
  have hy : IsL2Filtration y := antitoneMeasurable (B := 2 + 2 * ∫ s, s ^ 2 ∂(u 0).rankMeasure) anti left lim
    fun n => by
      nlinarith [integralBound_10 (u n) (u 0), h 0 n 0 (Nat.zero_le n) le_rfl, ioiNonneg (u n) (u 0)]
  have aMemIntermediateField := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hl : ∀ m, ∫ a, rankDistance ((u m).step a) ((L2Filtration.ofIsL2Filtration y hy).step a) ≤ √(totalRank L) * (1 / 2) ^ m :=
    fun m => by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_integral_eq_lintegral_ofReal
      (integrableGtStep_9 (u m) (L2Filtration.ofIsL2Filtration y hy)) (ae_of_all _ fun a => valueNonneg_8 _ _)]
    exact eNNRealLeC (fun j => measurableGtStep_2 (u m) (u j))
      (lim.mono fun a ha => tendstoGtStep_2 _ ha)
      ((eventually_ge_atTop m).mono fun j hj => (eNNRealBound_27 _ _).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (h m m j le_rfl hj).le
          (Real.sqrt_nonneg _))))
  have hAlgebraMapNeZero : Tendsto (fun m => ∫ a, rankDistance ((u m).step a) ((L2Filtration.ofIsL2Filtration y hy).step a)) atTop (𝓝 0) :=
    squeeze_zero (fun m => integral_nonneg fun a => valueNonneg_8 _ _) hl
      (by simpa using aMemIntermediateField.const_mul (√(totalRank L)))
  exact ⟨L2Filtration.ofIsL2Filtration y hy, squeeze_zero (fun n => ioiNonneg _ _) (fun n => cBound_15
    (v := u) (by positivity) hAlgebraMapNeZero ((eventually_ge_atTop n).mono fun m hm => (h n n m le_rfl hm).le))
    aMemIntermediateField⟩

end ArithmeticProofFramework.IntegrableSqMeasureTheory
