module

public import P.Framework.GaussianModelRealization.GaussianModels.GramRead
public import P.Framework.GaussianModelRealization.PartitionPaths.UniformDyadicSamples
import P.Framework.GaussianModelRealization.PartitionPaths.ElimInr

@[expose] public section

open Finset Filter Topology MeasureTheory
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.CastSuccLtLastIntegrableOnConstTheory
variable {I : Finset BinaryIndex}

theorem elimInrEqZero_2 (I : Finset BinaryIndex) : partitionEntropy I (⊤ : SamplePartition BinaryIndex) = 0 := by
  unfold partitionEntropy
  exact expect_eq_zero fun a _ => by simp [Setoid.top_def]

open Classical in
private theorem densStrictBound (Y : SamplePartition BinaryIndex) (a : MatrixAckData I) :
    (0 : ℝ) < dens (univ.filter fun b : MatrixAckData I => Y (extendByZero I a) (extendByZero I b)) := by
  exact_mod_cast Nonempty.dens_pos ⟨a, mem_filter.2 ⟨mem_univ _, Y.iseqv.refl _⟩⟩

private theorem valuationBoundGt (ω : SampleSpace BinaryIndex) : coordinatePartition I ω (extendByZero I fun n => ω n) :=
  ElimCondition.valuationBoundIff.2 fun n hn => by simp [extendByZero, hn]

theorem univFilterLt {Y Y' : SamplePartition BinaryIndex} (hY : Y.IsSupportedOn I) (h : Y < Y') : partitionEntropy I Y' < partitionEntropy I Y := by
  classical
  obtain ⟨hle, hn⟩ := lt_iff_le_not_ge.1 h
  obtain ⟨ω, ω', h1, h2⟩ : ∃ ω ω', Y' ω ω' ∧ ¬ Y ω ω' := by
    by_contra! H
    exact hn fun a b hab => H a b hab
  have F : ∀ {ω}, Y' ω (extendByZero I fun n => ω n) := (hY.trans hle) (valuationBoundGt _)
  have sub (a : MatrixAckData I) : (univ.filter fun b : MatrixAckData I => Y (extendByZero I a) (extendByZero I b)) ⊆
      univ.filter fun b => Y' (extendByZero I a) (extendByZero I b) :=
    fun b hb => mem_filter.2 ⟨mem_univ _, hle (mem_filter.1 hb).2⟩
  have ssImpl := (ssubset_iff_of_subset (sub fun n => ω n)).2 ⟨fun n => ω' n,
    mem_filter.2 ⟨mem_univ _, Y'.iseqv.trans (Y'.iseqv.symm F) (Y'.iseqv.trans h1 F)⟩,
    fun hb => h2 <| Y.iseqv.trans (hY (valuationBoundGt ω)) <|
      Y.iseqv.trans (mem_filter.1 hb).2 (Y.iseqv.symm (hY (valuationBoundGt ω')))⟩
  unfold partitionEntropy
  exact expect_lt_expect (fun a _ => neg_le_neg (Real.log_le_log (densStrictBound Y a)
    (by exact_mod_cast dens_le_dens (sub a)))) ⟨fun n => ω n, mem_univ _, neg_lt_neg
    (Real.log_lt_log (densStrictBound Y _) (by exact_mod_cast dens_lt_dens ssImpl))⟩

private theorem polynomialIdentity_2 {a b k : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (hf : ∀ h ∈ Set.Ioc a b, f h = k) :
    IntervalIntegrable f volume a b ∧ ∫ h in a..b, f h = k * (b - a) := by
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
    ((integrableOn_const (C := k) measure_Ioc_lt_top.ne).congr_fun (fun h hh => (hf h hh).symm)
      measurableSet_Ioc), ?_⟩
  rw [intervalIntegral.integral_congr_ae (g := fun _ => k) (.of_forall fun h hh =>
    hf h (by rwa [Set.uIoc_of_le hab] at hh)), intervalIntegral.integral_const, smul_eq_mul,
    mul_comm]

theorem lastEqCastSucc {q : ℕ} (E : Fin (q + 1) → ℝ) (hE : Antitone E) (f : ℝ → ℝ)
    (c : Fin q → ℝ) (hf : ∀ i : Fin q, ∀ h ∈ Set.Ioc (E i.succ) (E i.castSucc), f h = c i) :
    ∫ h in E (Fin.last q)..E 0, f h = ∑ i, c i * (E i.castSucc - E i.succ) := by
  suffices ∀ q (E : Fin (q + 1) → ℝ), Antitone E → ∀ c : Fin q → ℝ,
      (∀ i : Fin q, ∀ h ∈ Set.Ioc (E i.succ) (E i.castSucc), f h = c i) →
      IntervalIntegrable f volume (E (Fin.last q)) (E 0) ∧
        ∫ h in E (Fin.last q)..E 0, f h = ∑ i, c i * (E i.castSucc - E i.succ) from
    (this q E hE c hf).2
  intro q
  induction q with
  | zero =>
    intro E _ c _
    exact ⟨.refl, by rw [Fin.sum_univ_zero]; exact intervalIntegral.integral_same⟩
  | succ q ih =>
    intro E hE c hf
    obtain ⟨i1Impl, h1⟩ := ih (E ∘ Fin.succ) (hE.comp_monotone (Fin.strictMono_succ.monotone))
      (c ∘ Fin.succ) fun i h hh => hf i.succ h
        (by simpa only [Function.comp_apply, Fin.succ_castSucc] using hh)
    obtain ⟨i0, h0⟩ := polynomialIdentity_2 (hE (Fin.castSucc_lt_succ (i := (0 : Fin (q + 1)))).le) (hf 0)
    simp only [Function.comp_apply, Fin.succ_last, Nat.succ_eq_add_one, Fin.castSucc_zero]
      at i1Impl h1 i0 h0
    refine ⟨i1Impl.trans i0, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals i1Impl i0, h1, h0, Fin.sum_univ_succ]
    simp only [Fin.castSucc_zero, Fin.succ_castSucc]
    ring

structure MatrixElimInrMonoAntitoneData (I : Finset BinaryIndex) where
  q : ℕ
  Y : Fin (q + 1) → SamplePartition BinaryIndex
  mono : StrictMono Y
  bot : Y 0 = coordinatePartition I
  top : Y (Fin.last q) = ⊤

theorem yIdentity_40 {S : Set (SamplePartition BinaryIndex)} (hS : S.Finite) (hc : IsChain (· ≤ ·) S)
    (hI : ∀ Y ∈ S, SamplePartition.IsSupportedOn Y I) : ∃ c : MatrixElimInrMonoAntitoneData I, ∀ Y ∈ S, ∃ m, c.Y m = Y := by
  classical
  have hT := (hS.insert ⊤).insert (coordinatePartition I)
  have lo : ∀ Y ∈ insert (coordinatePartition I) (insert ⊤ S), coordinatePartition I ≤ Y := by
    rintro Y (rfl | rfl | hY)
    exacts [le_rfl, le_top, hI Y hY]
  have ch : IsChain (· ≤ ·) (insert (coordinatePartition I) (insert ⊤ S)) :=
    (hc.insert fun _ _ _ => .inr le_top).insert fun b hb _ => .inl (lo b (.inr hb))
  let F := hT.toFinset
  let _ : LinearOrder F := { (inferInstance : PartialOrder F) with
    le_total := fun a b => ch.total (hT.mem_toFinset.1 a.2) (hT.mem_toFinset.1 b.2)
    toDecidableLE := Classical.decRel _ }
  have mem {Y} (h : Y ∈ insert (coordinatePartition I) (insert ⊤ S)) : Y ∈ F := hT.mem_toFinset.2 h
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card F = q + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (Fintype.card_pos_iff.2 ⟨⟨_, mem (.inl rfl)⟩⟩)).symm⟩
  let e := monoEquivOfFin F hq
  refine ⟨⟨q, fun m => (e m).1, Subtype.strictMono_coe _ |>.comp e.strictMono, ?_, ?_⟩,
    fun Y hY => ⟨e.symm ⟨Y, mem (.inr (.inr hY))⟩, by simp⟩⟩
  · exact le_antisymm ((e.monotone (Fin.zero_le _)).trans_eq
      (e.apply_symm_apply ⟨_, mem (.inl rfl)⟩)) (lo _ (hT.mem_toFinset.1 (e 0).2))
  · exact le_antisymm le_top
      ((e.apply_symm_apply ⟨⊤, mem (.inr (.inl rfl))⟩).symm.trans_le (e.monotone (Fin.le_last _)))

namespace MatrixElimInrMonoAntitoneData
variable (c : MatrixElimInrMonoAntitoneData I)

theorem on (m : Fin (c.q + 1)) : (c.Y m).IsSupportedOn I := by
  rw [SamplePartition.IsSupportedOn, ← c.bot]
  exact c.mono.monotone (Fin.zero_le m)

def e (i : Fin c.q) : ℝ := partitionEntropy I (c.Y i.castSucc) - partitionEntropy I (c.Y i.succ)

theorem strictAntiGt : StrictAnti fun m => partitionEntropy I (c.Y m) :=
  fun _ _ h => univFilterLt (c.on _) (c.mono h)

theorem valuePos (i : Fin c.q) : 0 < c.e i :=
  sub_pos.2 (c.strictAntiGt (Fin.castSucc_lt_succ (i := i)))

structure PrimesPminLogPminData (x : PartitionPath BinaryIndex) (ξ : Fin c.q → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ ξ i
  eq : ∀ t, 0 < t → ∃ m, x t = c.Y m ∧ ∀ i : Fin c.q, m ≤ i.castSucc ↔ t ≤ ξ i

variable {c} {x x' : PartitionPath BinaryIndex} {ξ finiteIndexInProof : Fin c.q → ℝ}

private theorem supEqLeftPosEq_2 (hx : TagCondition I x) {t : ℝ} (ht : 0 < t) : x.restrict I t = x t :=
  sup_eq_left.2 (hx.2.pos t ht)

private theorem valuationBoundIdentity_41 (hx : TagCondition I x) {t : ℝ} (ht : t ≤ 0) : x.restrict I t = coordinatePartition I := by
  rw [PartitionPath.restrict, hx.1.2 t ht, bot_sup_eq]

theorem containsSpecialLinearIdentity (hx : TagCondition I x) (h : ∀ t, ∃ m, c.Y m = x.restrict I t) : ∃ ξ, c.PrimesPminLogPminData x ξ := by
  obtain ⟨t₀, ht₀⟩ := hx.2.high
  have zero (i : Fin c.q) : (0 : ℝ) ∈ {t | x t ≤ c.Y i.castSucc} :=
    (hx.1.2 0 le_rfl).trans_le bot_le
  have bdd (i : Fin c.q) : BddAbove {t | x t ≤ c.Y i.castSucc} := by
    refine ⟨t₀, fun t (ht : x t ≤ _) => le_of_not_gt fun hlt => ?_⟩
    have h1 := (hx.2.mono hlt.le).trans ht
    rw [ht₀, ← c.top] at h1
    exact (c.mono (Fin.castSucc_lt_last i)).not_ge h1
  refine ⟨fun i => sSup {t | x t ≤ c.Y i.castSucc}, fun i => le_csSup (bdd i) (zero i),
    fun t ht => ?_⟩
  obtain ⟨m, hm⟩ := h t
  rw [supEqLeftPosEq_2 hx ht] at hm
  refine ⟨m, hm.symm, fun i => ⟨fun hmi => le_csSup (bdd i) ?_, fun hti => ?_⟩⟩
  · exact hm.symm.trans_le (c.mono.monotone hmi)
  by_contra hmi
  obtain ⟨ε, hε, hl⟩ := hx.2.left t
  obtain ⟨s, hs : x s ≤ _, htsImpl⟩ :=
    exists_lt_of_lt_csSup ⟨0, zero i⟩ ((sub_lt_self t hε).trans_le hti)
  have : x t ≤ c.Y i.castSucc := by
    rcases le_or_gt t s with h1 | h1
    · exact (hx.2.mono h1).trans hs
    · exact (hl s ⟨htsImpl, h1.le⟩).symm.trans_le hs
  exact (c.mono (not_le.1 hmi)).not_ge (hm.trans_le this)

theorem subMembershipEqZero : c.PrimesPminLogPminData PartitionPath.zero 0 :=
  ⟨fun _ => le_rfl, fun t ht => ⟨Fin.last _, by simp [PartitionPath.zero, PartitionPath.F, ht.not_ge, c.top],
    fun i => by simp [(Fin.castSucc_lt_last i).not_ge, ht.not_ge]⟩⟩

theorem PrimesPminLogPminData.aevalIffEvalIff (h : c.PrimesPminLogPminData x ξ) {y : ℝ} (hy : 0 ≤ y) : c.PrimesPminLogPminData (aevalIffEvalIff x y) (y • ξ) := by
  rcases hy.eq_or_lt with rfl | hy
  · simpa [FlatRealization.aevalIffEvalIff] using subMembershipEqZero
  refine ⟨fun i => mul_nonneg hy.le (h.nonneg i), fun t ht => ?_⟩
  obtain ⟨m, hm, hi⟩ := h.eq (t / y) (div_pos ht hy)
  exact ⟨m, by simp [FlatRealization.aevalIffEvalIff, hy.not_ge, PartitionPath.dilate, hm], fun i => by
    rw [hi, div_le_iff₀' hy]; rfl⟩

theorem PrimesPminLogPminData.existsLogCard (h : c.PrimesPminLogPminData x ξ) (hx : TagCondition I x) (i : Fin c.q) {s : ℝ}
    (hs : s ∈ Set.Ioc (partitionEntropy I (c.Y i.succ)) (partitionEntropy I (c.Y i.castSucc))) : x.entropyQuantile I s = ξ i := by
  have key (m) : s ≤ partitionEntropy I (c.Y m) ↔ m ≤ i.castSucc := by
    refine ⟨fun hm => not_lt.1 fun H => ?_, fun hm => hs.2.trans (c.strictAntiGt.antitone hm)⟩
    exact (hs.1.trans_le hm).not_ge (c.strictAntiGt.antitone (Fin.castSucc_lt_iff_succ_le.1 H))
  have : {t | s ≤ partitionEntropy I (x.restrict I t)} = Set.Iic (ξ i) := by
    ext t
    rcases le_or_gt t 0 with ht | ht
    · simp [valuationBoundIdentity_41 hx ht, ← c.bot, key, ht.trans (h.nonneg i)]
    · obtain ⟨m, hm, hi⟩ := h.eq t ht
      simp [supEqLeftPosEq_2 hx ht, hm, key, hi]
  rw [PartitionPath.entropyQuantile, this, csSup_Iic]

theorem PrimesPminLogPminData.valuationBound_16 (h : c.PrimesPminLogPminData x ξ) (h' : c.PrimesPminLogPminData x' finiteIndexInProof) (hx : TagCondition I x) (hx' : TagCondition I x') :
    PartitionPath.entropyProfilePairing I x x' = ∑ i, ξ i * finiteIndexInProof i * c.e i := by
  have := lastEqCastSucc (fun m => partitionEntropy I (c.Y m)) c.strictAntiGt.antitone
    (fun s => x.entropyQuantile I s * x'.entropyQuantile I s) (fun i => ξ i * finiteIndexInProof i)
    fun i s hs => by rw [h.existsLogCard hx i hs, h'.existsLogCard hx' i hs]
  simp only [c.top, c.bot, elimInrEqZero_2] at this
  exact this

private theorem aLeB_43 {n : ℕ} (a b : Fin (n + 1))
    (H : ∀ i : Fin n, b ≤ i.castSucc → a ≤ i.castSucc) : a ≤ b := by
  rcases Fin.eq_castSucc_or_eq_last b with ⟨j, rfl⟩ | rfl
  exacts [H j le_rfl, Fin.le_last a]

open Classical in
theorem PrimesPminLogPminData.univStrictBound (h : c.PrimesPminLogPminData x ξ) : RenamingCondition_2 x ((univ.image ξ).filter (0 < ·)) := by
  refine ⟨fun e he => (mem_filter.1 he).2, fun s t hs hst hE => ?_⟩
  obtain ⟨m, hm, hi⟩ := h.eq s hs
  obtain ⟨m', hm', hi'⟩ := h.eq t (hs.trans_le hst)
  have iff (i : Fin c.q) : m ≤ i.castSucc ↔ m' ≤ i.castSucc := by
    rw [hi, hi']
    exact ⟨fun hsi => (hE _ (mem_filter.2 ⟨mem_image_of_mem _ (mem_univ i),
      hs.trans_le hsi⟩)).resolve_left hsi.not_gt, hst.trans⟩
  rw [hm, hm', le_antisymm (aLeB_43 _ _ fun i => (iff i).2)
    (aLeB_43 _ _ fun i => (iff i).1)]

theorem PrimesPminLogPminData.eMembership_2 (h : c.PrimesPminLogPminData x ξ) {E : Finset ℝ} (hE : RenamingCondition_2 x E) {i : Fin c.q}
    (hi : 0 < ξ i) : ξ i ∈ E := by
  by_contra hn
  have ev : ∀ᶠ t in 𝓝[>] ξ i, ξ i < t ∧ ∀ e ∈ E, e < ξ i ∨ t ≤ e := by
    refine (eventually_mem_nhdsWithin (a := ξ i) (s := Set.Ioi _)).and
      ((eventually_all_finset E).2 fun e he => ?_)
    rcases lt_or_gt_of_ne (ne_of_mem_of_not_mem he hn) with hl | hl
    · exact .of_forall fun _ => .inl hl
    · exact (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds hl)).mono
        fun _ => .inr
  obtain ⟨t, ht, hEMembership_3⟩ := ev.exists
  obtain ⟨m, hm, hmi⟩ := h.eq _ hi
  obtain ⟨m', hm', sideInProof_7⟩ := h.eq t (hi.trans ht)
  have := hE.2 _ _ hi ht.le hEMembership_3
  rw [hm, hm'] at this
  exact ht.not_ge ((sideInProof_7 i).1 (c.mono.injective this ▸ (hmi i).2 le_rfl))

end MatrixElimInrMonoAntitoneData

theorem existsMatrixRange {x x' : PartitionPath BinaryIndex} (hx : TagCondition I x) (hx' : TagCondition I x')
    (hc : PartitionPath.OnCommonChain I x x') :
    ∃ (c : MatrixElimInrMonoAntitoneData I) (ξ finiteIndexInProof : Fin c.q → ℝ), c.PrimesPminLogPminData x ξ ∧ c.PrimesPminLogPminData x' finiteIndexInProof := by
  have mono {z : PartitionPath BinaryIndex} (hz : TagCondition I z) : Monotone (z.restrict I) :=
    fun _ _ hst => sup_le_sup_right (hz.2.mono hst) _
  have fin {z : PartitionPath BinaryIndex} (hz : TagCondition I z) : (Set.range (z.restrict I)).Finite :=
    (hz.2.finite.image (· ⊔ coordinatePartition I)).subset (Set.range_subset_iff.2 fun t => ⟨z t, ⟨t, rfl⟩, rfl⟩)
  obtain ⟨c, hcSImpl⟩ := yIdentity_40 (S := Set.range (x.restrict I) ∪ Set.range (x'.restrict I))
    ((fin hx).union (fin hx'))
    (by
      rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩) _ (⟨t, rfl⟩ | ⟨t, rfl⟩) -
      · exact (le_total s t).imp (fun h => mono hx h) (fun h => mono hx h)
      · exact hc.2.2 s t
      · exact (hc.2.2 t s).symm
      · exact (le_total s t).imp (fun h => mono hx' h) (fun h => mono hx' h))
    (by rintro _ (⟨t, rfl⟩ | ⟨t, rfl⟩) <;> exact le_sup_right)
  obtain ⟨ξ, h⟩ := MatrixElimInrMonoAntitoneData.containsSpecialLinearIdentity hx fun t => hcSImpl _ (.inl ⟨t, rfl⟩)
  obtain ⟨finiteIndexInProof, h'⟩ := MatrixElimInrMonoAntitoneData.containsSpecialLinearIdentity hx' fun t => hcSImpl _ (.inr ⟨t, rfl⟩)
  exact ⟨c, ξ, finiteIndexInProof, h, h'⟩

end ArithmeticProofFramework.FlatRealization.CastSuccLtLastIntegrableOnConstTheory
