module

public import P.Framework.GaussianModelRealization.GaussianModels.AevalIff
public import P.Framework.GaussianModelRealization.PartitionPaths.ElimInr

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TagDensLeOneTheory
variable {I I' : Finset BinaryIndex} {x x' : PartitionPath BinaryIndex}

theorem renamingInProof_2 {g : Equiv.Perm (SampleSpace BinaryIndex)} (hg : Renaming g I) : Renaming g.symm I := by
  classical
  have hoff (ω : SampleSpace BinaryIndex) n (hn : n ∉ I) : g.symm ω n = ω n := by
    simpa using (ElimCondition.iffElimCondition.1 (hg.1 (g.symm ω)) n hn).symm
  refine ⟨fun ω => ElimCondition.iffElimCondition.2 fun n hn => hoff ω n hn,
    fun ω ω' h => ElimCondition.valuationBoundIff.2 fun n hn => ?_⟩
  let η : SampleSpace BinaryIndex := fun m => if m ∈ I then g.symm ω' m else g.symm ω m
  have hη : g η = ω := funext fun m => by
    by_cases hm : m ∈ I
    · have h1 := ElimCondition.valuationBoundIff.1 (hg.2 η (g.symm ω')
        (ElimCondition.valuationBoundIff.2 fun k hk => by simp [η, hk])) m hm
      rw [h1, Equiv.apply_symm_apply, ElimCondition.valuationBoundIff.1 h m hm]
    · rw [ElimCondition.iffElimCondition.1 (hg.1 η) m hm]
      simp [η, hm, hoff ω m hm]
  rw [← show η = g.symm ω by simp [← hη]]
  simp [η, hn]

theorem monoFinite_4 (mono : Monotone x) (finite : (Set.range x).Finite)
    (left : ∀ t, 0 < t → ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, x s = x t) (high : ∃ t, x t = ⊤)
    (pos : ∀ t, 0 < t → SamplePartition.IsSupportedOn (x t) I) (neg : ∀ t ≤ 0, x t = ⊥) : TagCondition I x := by
  have hon : x.IsFiltrationOn I := by
    refine ⟨mono, finite, fun t => ?_, ⟨0, neg 0 le_rfl⟩, high, pos, fun t ht => ?_⟩
    · rcases lt_or_ge 0 t with ht | ht
      · exact left t ht
      · exact ⟨1, one_pos, fun s hs => by rw [neg t ht, neg s (hs.2.trans ht)]⟩
    · classical
      refine (neg t ht).trans (le_antisymm bot_le fun a b hab => ?_)
      rw [PartitionPath.restrict, neg t ht, bot_sup_eq, Setoid.inf_iff_and, ElimCondition.valuationBoundIff, ElimCondition.iffElimCondition] at hab
      rw [Setoid.bot_def]
      exact funext fun n => if hn : n ∈ I then hab.1 n hn else hab.2 n hn
  exact ⟨⟨⟨I, hon⟩, neg⟩, hon⟩

theorem elimConditionMonoFinite_2 (h : TagCondition I x) (hI : I ⊆ I') : TagCondition I' x := ⟨h.1, ElimCondition.monoFinite h.2 hI⟩

theorem aevalIff_10 (I : Finset BinaryIndex) : TagCondition I PartitionPath.zero :=
  ⟨⟨⟨∅, ElimCondition.aevalIff_6⟩, fun t ht => by simp [ElimCondition.aevalIffEqBot, ht]⟩,
    ElimCondition.monoFinite ElimCondition.aevalIff_6 (Finset.empty_subset I)⟩

theorem evalIff_39 (h : TagCondition I x) {y : ℝ} (hy : 0 < y) : TagCondition I (x.dilate y) := by
  refine monoFinite_4 (fun s t hst => h.2.mono (div_le_div_of_nonneg_right hst hy.le))
    (h.2.finite.subset (Set.range_comp_subset_range (· / y) x)) (fun t _ => ?_) ?_
    (fun t ht => h.2.pos _ (div_pos ht hy))
    (fun t ht => h.1.2 _ (div_nonpos_of_nonpos_of_nonneg ht hy.le))
  · obtain ⟨ε, hε, hc⟩ := h.2.left (t / y)
    refine ⟨ε * y, mul_pos hε hy, fun s hs => hc _ ⟨?_, div_le_div_of_nonneg_right hs.2 hy.le⟩⟩
    rw [sub_lt_comm, ← sub_div, div_lt_iff₀ hy]
    linarith [hs.1]
  · obtain ⟨t, ht⟩ := h.2.high
    exact ⟨t * y, by simp [PartitionPath.dilate, hy.ne', ht]⟩

theorem aevalIffIdentity_3 (x : PartitionPath BinaryIndex) : aevalIffEvalIff x 0 = PartitionPath.zero := by simp [aevalIffEvalIff]

theorem unfoldExacts_2 (h : TagCondition I x) (y : ℝ) : TagCondition I (aevalIffEvalIff x y) := by
  unfold aevalIffEvalIff; split_ifs with hy
  exacts [aevalIff_10 I, evalIff_39 h (not_le.1 hy)]

theorem unfoldExacts (h : x.IsNonnegativeFiltration) (y : ℝ) : (aevalIffEvalIff x y).IsNonnegativeFiltration :=
  let ⟨_, hI⟩ := h.1; (unfoldExacts_2 ⟨h, hI⟩ y).1

private theorem negPos (h : TagCondition I x) (h' : TagCondition I x') : TagCondition I (x.add x') := by
  have e : x.add x' = fun t => x t ⊓ x' t := funext fun t => by
    unfold PartitionPath.add; split_ifs with ht
    exacts [by simp [h.1.2 t ht, h'.1.2 t ht], rfl]
  rw [e]
  refine monoFinite_4 (fun s t hst => inf_le_inf (h.2.mono hst) (h'.2.mono hst))
    ((h.2.finite.image2 (· ⊓ ·) h'.2.finite).subset ?_) (fun t _ => ?_) ?_
    (fun t ht => le_inf (h.2.pos t ht) (h'.2.pos t ht))
    (fun t ht => by simp [h.1.2 t ht, h'.1.2 t ht])
  · rintro _ ⟨t, rfl⟩; exact Set.mem_image2_of_mem ⟨t, rfl⟩ ⟨t, rfl⟩
  · obtain ⟨a, ha, hc⟩ := h.2.left t
    obtain ⟨b, hb, hc'⟩ := h'.2.left t
    refine ⟨min a b, lt_min ha hb, fun s hs => ?_⟩
    simp only [hc s ⟨by linarith [hs.1, min_le_left a b], hs.2⟩,
      hc' s ⟨by linarith [hs.1, min_le_right a b], hs.2⟩]
  · obtain ⟨a, ha⟩ := h.2.high
    obtain ⟨b, hb⟩ := h'.2.high
    exact ⟨max a b, eq_top_iff.2 (le_inf (ha.symm.trans_le (h.2.mono (le_max_left a b)))
      (hb.symm.trans_le (h'.2.mono (le_max_right a b))))⟩

theorem negPosSubsetUnionLeft (h : TagCondition I x) (h' : TagCondition I' x') : TagCondition (I ∪ I') (x.add x') :=
  negPos (elimConditionMonoFinite_2 h Finset.subset_union_left) (elimConditionMonoFinite_2 h' Finset.subset_union_right)

theorem moveInProof_2 (h : TagCondition I x) {g : Equiv.Perm (SampleSpace BinaryIndex)} (hg : Renaming g I) :
    TagCondition I (x.move g) := by
  have hon := ElimCondition.moveInProof_3 h.2 hg (renamingInProof_2 hg)
  refine ⟨⟨⟨I, hon⟩, fun t ht => ?_⟩, hon⟩
  show ElimCondition.elimInr_8 g (x t) = ⊥
  rw [h.1.2 t ht, map_bot]

theorem aevalIffIdentity_7 (x : PartitionPath BinaryIndex) : x.add PartitionPath.zero = x ∧ PartitionPath.zero.add x = x := by
  constructor <;> funext t <;> unfold PartitionPath.add <;> split_ifs <;> simp [ElimCondition.aevalIffEqBot, *]

theorem aevalIffIdentity_2 (g : Equiv.Perm (SampleSpace BinaryIndex)) : (PartitionPath.zero : PartitionPath BinaryIndex).move g = PartitionPath.zero := by
  funext t
  show ElimCondition.elimInr_8 g _ = _
  rw [ElimCondition.aevalIffEqBot]
  split_ifs <;> simp

theorem moveIdentity_19 (x : PartitionPath BinaryIndex) (g : Equiv.Perm (SampleSpace BinaryIndex)) (y : ℝ) :
    aevalIffEvalIff (x.move g) y = (aevalIffEvalIff x y).move g := by
  unfold aevalIffEvalIff; split_ifs
  exacts [(aevalIffIdentity_2 g).symm, rfl]

theorem unfoldEvalIffEq (x x' : PartitionPath BinaryIndex) (y : ℝ) : aevalIffEvalIff (x.add x') y = (aevalIffEvalIff x y).add (aevalIffEvalIff x' y) := by
  unfold aevalIffEvalIff; split_ifs with hy
  · exact (aevalIffIdentity_7 _).1.symm
  · funext t
    simp [PartitionPath.add, PartitionPath.dilate, div_le_iff₀ (not_le.1 hy)]

theorem leTotalImp (h : x.IsFiltrationOn I) : PartitionPath.OnCommonChain I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun hst => sup_le_sup_right (h.mono hst) _)
    (fun htsImpl => sup_le_sup_right (h.mono htsImpl) _)⟩

theorem valueNonneg_53 (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) : 0 ≤ PartitionPath.entropyProfilePairing I x x := by
  refine intervalIntegral.integral_nonneg (Finset.expect_nonneg fun a _ => ?_)
    fun _ _ => mul_self_nonneg _
  exact neg_nonneg.2 (Real.log_nonpos (by positivity) (by exact_mod_cast Finset.dens_le_one))

end ArithmeticProofFramework.FlatRealization.TagDensLeOneTheory
