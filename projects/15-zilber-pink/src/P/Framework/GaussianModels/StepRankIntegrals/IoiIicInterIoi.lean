module
public import P.Framework.GaussianModelRealization.PartitionPaths.SumMemSubmodule

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.ClassDefReducibilityWarnTheory
open RadialMetricAction PartitionPath

variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {I : Finset N} {x x' : PartitionPath N}

def completionIdentity (I : Finset N) (Y Y' : SamplePartition N) : ℝ := √(partitionEntropy I (Y ⊓ Y') - partitionEntropy I Y') + √(partitionEntropy I (Y ⊓ Y') - partitionEntropy I Y)

theorem completionIdentityNonneg (I : Finset N) (Y Y' : SamplePartition N) : 0 ≤ completionIdentity I Y Y' :=
  add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem completionIdentityEqZero_3 (I : Finset N) (Y : SamplePartition N) : completionIdentity I Y Y = 0 := by simp [completionIdentity]

theorem distEqSub_4 (m : GaussianSeedModel N) {Z Y : SamplePartition N} (hZImpl : Z.IsSupportedOn I) (le : Z ≤ Y) :
    dist (m.F (PartitionPath.F Z)) (m.F (PartitionPath.F Y)) = √(partitionEntropy I Z - partitionEntropy I Y) := by
  obtain ⟨hc, hZY⟩ := valuationBoundIdentity_5 hZImpl le
  have sq : dist (m.F (PartitionPath.F Z)) (m.F (PartitionPath.F Y)) ^ 2 = partitionEntropy I Z - partitionEntropy I Y := by
    rw [m.rep.distEqValuationBound leTopImpMap m.uniformMordellCountSharpIffRoot (iteEqLeftEvalIff hZImpl) (iteEqLeftEvalIff (hZImpl.trans le)) hc, valuationBoundIdentity_2 hc.1 hc.2.1,
      (valuationBoundIdentity_5 hZImpl le_rfl).2, (valuationBoundIdentity_5 (hZImpl.trans le) le_rfl).2, hZY]
    ring
  rw [← sq, Real.sqrt_sq dist_nonneg]

theorem distLeReal (m : GaussianSeedModel N) {Y Y' : SamplePartition N} (hY : Y.IsSupportedOn I) (hY' : Y'.IsSupportedOn I) :
    dist (m.F (PartitionPath.F Y)) (m.F (PartitionPath.F Y')) ≤ completionIdentity I Y Y' := by
  have hm : (Y ⊓ Y').IsSupportedOn I := le_inf hY hY'
  refine (dist_triangle_left _ _ (m.F (PartitionPath.F (Y ⊓ Y')))).trans_eq ?_
  rw [distEqSub_4 m hm inf_le_left, distEqSub_4 m hm inf_le_right, completionIdentity, add_comm]

def IoiCondition_2 (x : PartitionPath N) (B : Finset ℝ) : Prop :=
  ∀ s t, 0 < s → s ≤ t → (∀ b ∈ B, b < s ∨ t ≤ b) → x s = x t

omit [DecidableEq N] in
theorem IoiCondition_2.mono {B B' : Finset ℝ} (h : IoiCondition_2 x B) (le : B ⊆ B') : IoiCondition_2 x B' :=
  fun s t hs hst hB => h s t hs hst fun b hb => hB b (le hb)

omit [DecidableEq N] in
theorem existsFiniteToFinset (h : x.IsFiltrationOn I) : ∃ B : Finset ℝ, (∀ b ∈ B, 0 < b) ∧ IoiCondition_2 x B := by
  classical
  obtain ⟨mono, fin, left, -, -, -, -⟩ := h
  refine ⟨(fin.toFinset.image fun v => sSup {u | x u = v}).filter (0 < ·),
    fun b hb => (Finset.mem_filter.1 hb).2, fun s t hs hst hB => ?_⟩
  by_contra hNeInProof
  set S : Set ℝ := {u | x u = x s}
  have below : ∀ u ∈ S, u < t := fun u hu =>
    lt_of_not_ge fun hut => hNeInProof (le_antisymm (mono hst) (hu ▸ mono hut))
  have ne : S.Nonempty := ⟨s, rfl⟩
  have ub : t ∈ upperBounds S := fun u hu => (below u hu).le
  have hs' : s ≤ sSup S := le_csSup ⟨t, ub⟩ rfl
  have lt : sSup S < t := by
    refine (csSup_le ne ub).lt_of_ne fun e => ?_
    obtain ⟨ε, hε, hc⟩ := left t
    obtain ⟨u, hu, hut⟩ := exists_lt_of_lt_csSup ne (show t - ε < sSup S by linarith)
    exact hNeInProof (hu.symm.trans (hc u ⟨hut, ub hu⟩))
  rcases hB _ (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨x s, fin.mem_toFinset.2 ⟨s, rfl⟩, rfl⟩,
    hs.trans_le hs'⟩) with h1 | h1 <;> linarith

omit [DecidableEq N] in
theorem IoiCondition_2.sumMemSubmodule_2 {B : Finset ℝ} (h : IoiCondition_2 x B) {a : ℝ} (ha : 0 ≤ a) :
    IoiCondition_2 (sumMemSubmodule_2 a x) ((B.erase a).image (· - a)) := by
  intro s t hs hst hB
  show aevalEqRange (fun t => x (t + a)) s = aevalEqRange (fun t => x (t + a)) t
  rw [iteEqRightNotGeEq _ hs, iteEqRightNotGeEq _ (hs.trans_le hst)]
  refine h (s + a) (t + a) (by linarith) (by linarith) fun b hb => ?_
  rcases eq_or_ne b a with rfl | hba
  · left; linarith
  rcases hB (b - a) (Finset.mem_image.2 ⟨b, Finset.mem_erase.2 ⟨hba, hb⟩, rfl⟩) with h | h
  exacts [Or.inl (by linarith), Or.inr (by linarith)]

omit [DecidableEq N] in
theorem IoiCondition_2.topIdentity_11 (h : IoiCondition_2 x ∅) (on : x.IsFiltrationOn I) {t : ℝ} (ht : 0 < t) : x t = ⊤ := by
  obtain ⟨T, hT⟩ := on.high
  rw [h t (max t T) ht (le_max_left t T) (by simp)]
  exact top_unique (hT ▸ on.mono (le_max_right t T))

theorem integrableOnEqIoi_4 {f g : ℝ → ℝ} {a c : ℝ} (ha : 0 < a) (first : ∀ t, 0 < t → t ≤ a → f t = c)
    (tail : ∀ t, 0 < t → g t = f (t + a)) (hg : IntegrableOn g (Set.Ioi 0)) :
    IntegrableOn f (Set.Ioi 0) ∧ ∫ t in Set.Ioi 0, f t = a * c + ∫ t in Set.Ioi 0, g t := by
  have h1 : IntegrableOn f (Set.Ioc 0 a) :=
    (integrableOn_const (C := c) measure_Ioc_lt_top.ne).congr_fun
      (fun t ht => (first t ht.1 ht.2).symm) measurableSet_Ioc
  have shift : (Set.Ioi a).indicator f = fun t => (Set.Ioi 0).indicator g (t - a) := by
    funext t
    simp only [Set.indicator_apply, Set.mem_Ioi, sub_pos]
    split_ifs with ht
    · rw [tail _ (sub_pos.2 ht), sub_add_cancel]
    · rfl
  have h2 : IntegrableOn f (Set.Ioi a) := by
    rw [← integrable_indicator_iff measurableSet_Ioi, shift]
    exact ((integrable_indicator_iff measurableSet_Ioi).2 hg).comp_sub_right a
  have split : Set.Ioc 0 a ∪ Set.Ioi a = Set.Ioi (0 : ℝ) := Set.Ioc_union_Ioi_eq_Ioi ha.le
  refine ⟨split ▸ h1.union h2, ?_⟩
  rw [← split, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi h1 h2,
    setIntegral_congr_fun measurableSet_Ioc fun t ht => first t ht.1 ht.2, setIntegral_const,
    ← integral_indicator measurableSet_Ioi, shift, integral_sub_right_eq_self (fun t => (Set.Ioi 0).indicator g t) a,
    integral_indicator measurableSet_Ioi, split]
  simp [measureReal_def, ha.le]

theorem integrableOnLeIoi (m : GaussianSeedModel N) (n : ℕ) : ∀ {x x' : PartitionPath N} (B : Finset ℝ), B.card ≤ n →
    (∀ b ∈ B, 0 < b) → x.IsNonnegativeFiltration → x'.IsNonnegativeFiltration → x.IsFiltrationOn I → x'.IsFiltrationOn I → IoiCondition_2 x B → IoiCondition_2 x' B →
      IntegrableOn (fun t => completionIdentity I (x t) (x' t)) (Set.Ioi 0) ∧
      dist (m.F x) (m.F x') ≤ ∫ t in Set.Ioi 0, completionIdentity I (x t) (x' t) := by
  induction n with
  | zero =>
    intro x x' B hB _ hx hx' h h' b b'
    obtain rfl : B = ∅ := by simpa using hB
    obtain rfl : x = x' := funext fun t => (le_or_gt t 0).elim (fun ht => by rw [hx.2 t ht, hx'.2 t ht])
      fun ht => by rw [b.topIdentity_11 h ht, b'.topIdentity_11 h' ht]
    simp [completionIdentityEqZero_3]
  | succ n ih =>
    intro x x' B hB pos hx hx' h h' b b'
    rcases B.eq_empty_or_nonempty with rfl | hNeInProof
    · exact ih ∅ (by simp) pos hx hx' h h' b b'
    set a := B.min' hNeInProof
    have ha : 0 < a := pos a (B.min'_mem hNeInProof)
    have first : ∀ {y : PartitionPath N}, IoiCondition_2 y B → ∀ t : ℝ, 0 < t → t ≤ a → y t = y a :=
      fun hy t ht addBoundCls => hy t a ht addBoundCls fun c hc => Or.inr (B.min'_le c hc)
    have card : ((B.erase a).image (· - a)).card ≤ n :=
      Finset.card_image_le.trans (by rw [Finset.card_erase_of_mem (B.min'_mem hNeInProof)]; omega)
    have pos' : ∀ c ∈ (B.erase a).image (· - a), 0 < c := by
      simp only [Finset.forall_mem_image, Finset.mem_erase, sub_pos]
      exact fun c ⟨hca, hc⟩ => (B.min'_le c hc).lt_of_ne' hca
    obtain ⟨rc, comapInProof_2⟩ := monoFinite_2 h ha.le
    obtain ⟨submoduleArgProdGt, rh'⟩ := monoFinite_2 h' ha.le
    obtain ⟨int, le⟩ := ih _ card pos' rc submoduleArgProdGt comapInProof_2 rh' (b.sumMemSubmodule_2 ha.le) (b'.sumMemSubmodule_2 ha.le)
    obtain ⟨fint, canonicalHeights_26⟩ := integrableOnEqIoi_4 (f := fun t => completionIdentity I (x t) (x' t)) (c := completionIdentity I (x a) (x' a)) ha
      (fun t ht addBoundCls => by simp only [first b t ht addBoundCls, first b' t ht addBoundCls])
      (fun t ht => by simp only [ClassDefReducibilityWarnTheory.sumMemSubmodule_2, iteEqRightNotGeEq _ ht]) int
    refine ⟨fint, ?_⟩
    rw [haPosEq m hx h (a := (⟨a, ha.le⟩ : ℝ≥0)) ha (first b),
      haPosEq m hx' h' (a := (⟨a, ha.le⟩ : ℝ≥0)) ha (first b'), canonicalHeights_26]
    refine (distBound _ _ _ _).trans (add_le_add ?_ le)
    erw [RadialMetricAction.distIdentity]
    exact mul_le_mul_of_nonneg_left (distLeReal m (h.pos a ha) (h'.pos a ha)) ha.le

theorem filterLeDist (m : GaussianSeedModel N) (hx : x.IsNonnegativeFiltration) (hx' : x'.IsNonnegativeFiltration) (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I) :
    dist (m.F x) (m.F x') ≤ ∫ t in Set.Ioi 0, completionIdentity I (x t) (x' t) := by
  obtain ⟨B, hB, powBoundCastInjective⟩ := existsFiniteToFinset h
  obtain ⟨B', hB', hHB_5⟩ := existsFiniteToFinset h'
  exact (integrableOnLeIoi m _ (B ∪ B') le_rfl
    (fun b hb => (Finset.mem_union.1 hb).elim (hB b) (hB' b)) hx hx' h h'
    (powBoundCastInjective.mono Finset.subset_union_left) (hHB_5.mono Finset.subset_union_right)).2

theorem distLeMul_28 (m : GaussianSeedModel N) (hx : x.IsNonnegativeFiltration) (hx' : x'.IsNonnegativeFiltration) (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I) {T ε : ℝ}
    (hT : 0 ≤ T) (top : ∀ t, T < t → x t = x' t) (close : ∀ t, 0 < t → completionIdentity I (x t) (x' t) ≤ ε) :
    dist (m.F x) (m.F x') ≤ T * ε := by
  refine (filterLeDist m hx hx' h h').trans ?_
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Set.Ioc 0 T) measurableSet_Ioi
    Set.Ioc_subset_Ioi_self fun t ht => ?_]
  · refine (Real.le_norm_self _).trans <|
      (norm_setIntegral_le_of_norm_le_const (C := ε) measure_Ioc_lt_top fun t ht => ?_).trans_eq
        (by simp [measureReal_def, hT, mul_comm])
    rw [Real.norm_of_nonneg (completionIdentityNonneg I _ _)]
    exact close t ht.1
  · rw [top t (lt_of_not_ge fun hle => ht.2 ⟨ht.1, hle⟩), completionIdentityEqZero_3]

end ArithmeticProofFramework.ClassDefReducibilityWarnTheory
