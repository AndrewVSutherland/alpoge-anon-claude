module
public import P.Framework.GaussianModelRealization.PartitionPaths.ElimActCondition

@[expose] public section

open Filter Topology
noncomputable section
namespace ArithmeticProofFramework.DisjointUnusedSectionVarsTheory
open ElimCondition PartitionPath

structure AntiAntitoneLowAntiData {α : Type*} (f : ℝ → α) : Prop where
  finite : (Set.range f).Finite
  left : ∀ t, ∀ᶠ s in 𝓝[≤] t, f s = f t

namespace AntiAntitoneLowAntiData
variable {α β γ : Type*} {f : ℝ → α} {g : ℝ → β}

theorem const (a : α) : AntiAntitoneLowAntiData fun _ : ℝ => a :=
  ⟨(Set.finite_singleton a).subset Set.range_const_subset, fun _ => .of_forall fun _ => rfl⟩

theorem map₂ (hf : AntiAntitoneLowAntiData f) (hg : AntiAntitoneLowAntiData g) (φ : α → β → γ) : AntiAntitoneLowAntiData fun t => φ (f t) (g t) :=
  ⟨(hf.finite.image2 φ hg.finite).subset
      (Set.range_subset_iff.2 fun t => Set.mem_image2_of_mem ⟨t, rfl⟩ ⟨t, rfl⟩),
    fun t => ((hf.left t).and (hg.left t)).mono fun s h => by rw [h.1, h.2]⟩

theorem map (hf : AntiAntitoneLowAntiData f) (φ : α → γ) : AntiAntitoneLowAntiData fun t => φ (f t) :=
  hf.map₂ (const ()) fun a _ => φ a

theorem aevalEqRange (c : ℝ) : AntiAntitoneLowAntiData fun t : ℝ => t ≤ c := by
  refine ⟨Set.toFinite _, fun t => ?_⟩
  rcases le_or_gt t c with h | h
  · exact eventually_nhdsWithin_of_forall fun s hs => propext (iff_of_true (le_trans hs h) h)
  · exact eventually_nhdsWithin_of_eventually_nhds ((lt_mem_nhds h).mono fun s hs =>
      propext (iff_of_false (not_le.2 hs) (not_le.2 h)))

theorem computableGt_2 {f' : ℝ → α} (hf : AntiAntitoneLowAntiData f) (hf' : AntiAntitoneLowAntiData f') (c : ℝ) : AntiAntitoneLowAntiData fun t => if t ≤ c then f t else f' t := by
  classical
  convert (aevalEqRange c).map₂ (hf.map₂ hf' Prod.mk) fun b p => if b then p.1 else p.2

theorem comp (hf : AntiAntitoneLowAntiData f) {φ : ℝ → ℝ} (hc : Continuous φ) (hm : Monotone φ) : AntiAntitoneLowAntiData fun t => f (φ t) :=
  ⟨hf.finite.subset (Set.range_comp_subset_range φ f), fun t =>
    ((hc.continuousWithinAt.tendsto_nhdsWithin fun _ hs => hm hs :
      Tendsto φ (𝓝[≤] t) (𝓝[≤] (φ t))).eventually (hf.left (φ t)))⟩

theorem iocIdentity_17 (hf : AntiAntitoneLowAntiData f) (t : ℝ) : ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, f s = f t := by
  obtain ⟨l, hl, h⟩ := mem_nhdsLE_iff_exists_Ioc_subset.1 (hf.left t)
  exact ⟨t - l, sub_pos.2 hl, fun s hs => h (by rwa [sub_sub_cancel] at hs)⟩

end AntiAntitoneLowAntiData

set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {I I' : Finset N} {x x' : PartitionPath N} {Y Y' : ℝ → SamplePartition N}

theorem finiteFilterUpwards (h : x.IsFiltrationOn I) : AntiAntitoneLowAntiData x :=
  ⟨h.finite, fun t => by
    obtain ⟨ε, hε, hs⟩ := h.left t
    exact mem_nhdsLE_iff_exists_Ioc_subset.2 ⟨t - ε, sub_lt_self t hε, hs⟩⟩

structure PropextCondition (I : Finset N) (Y : ℝ → SamplePartition N) : Prop where
  of_applyInProof : AntiAntitoneLowAntiData Y
  mono : Monotone Y
  on : ∀ t, (Y t).IsSupportedOn I
  low : ∃ t, Y t ≤ coordinatePartition I
  high : ∃ t, Y t = ⊤

def iocMemNhdsLE (I : Finset N) (Y : ℝ → SamplePartition N) : PartitionPath N := fun t => if t ≤ 0 then Y t ⊓ outsidePartition I else Y t

private theorem computableGt_203 (h : AntiAntitoneLowAntiData Y) : AntiAntitoneLowAntiData (iocMemNhdsLE I Y) :=
  AntiAntitoneLowAntiData.computableGt_2 (h.map (· ⊓ outsidePartition I)) h 0

theorem subringInProof_69 (x : PartitionPath N) (I : Finset N) (t : ℝ) : (x.restrict I t).IsSupportedOn I := le_sup_right

theorem yIdentity_23 (h : ∀ t, (Y t).IsSupportedOn I) : (iocMemNhdsLE I Y).restrict I = Y := by
  funext t
  simp only [PartitionPath.restrict, iocMemNhdsLE]
  split_ifs
  exacts [valuationBoundEqY (h t), sup_eq_left.2 (h t)]

theorem xIdentity_45 (h : x.IsFiltrationOn I) : iocMemNhdsLE I (x.restrict I) = x := by
  funext t
  simp only [iocMemNhdsLE]
  split_ifs with ht
  exacts [(h.neg t ht).symm, sup_eq_left.2 (h.pos t (not_le.1 ht))]

theorem ofApplyValuationBound (h : x.IsFiltrationOn I) : PropextCondition I (x.restrict I) where
  of_applyInProof := (finiteFilterUpwards h).map (· ⊔ coordinatePartition I)
  mono _ _ hst := sup_le_sup_right (h.mono hst) _
  on := subringInProof_69 x I
  low := h.low.imp fun t ht => show x t ⊔ coordinatePartition I ≤ coordinatePartition I by rw [ht, bot_sup_eq]
  high := h.high.imp fun t ht => show x t ⊔ coordinatePartition I = ⊤ by rw [ht, top_sup_eq]

theorem PropextCondition.moveInProof (h : PropextCondition I Y) : (iocMemNhdsLE I Y).IsFiltrationOn I where
  mono s t hst := by
    simp only [iocMemNhdsLE]
    split_ifs with hs ht ht
    exacts [inf_le_inf_right _ (h.mono hst), inf_le_left.trans (h.mono hst),
      absurd (hst.trans ht) hs, h.mono hst]
  finite := (computableGt_203 h.of_applyInProof).finite
  left := (computableGt_203 h.of_applyInProof).iocIdentity_17
  low := h.low.elim fun t ht => ⟨min t 0, by
    simpa only [iocMemNhdsLE, ite_eq_left (min_le_right t 0)] using
      botIdentity_16 ((h.mono (min_le_left t 0)).trans ht)⟩
  high := h.high.elim fun t ht => ⟨max t 1, by
    simpa only [iocMemNhdsLE, ite_eq_right (not_le.2 (one_pos.trans_le (le_max_right t 1)))] using
      top_unique (ht.ge.trans (h.mono (le_max_left t 1)))⟩
  pos t ht := by simpa only [iocMemNhdsLE, ite_eq_right (not_le.2 ht)] using h.on t
  neg t ht := by simp only [yIdentity_23 h.on, iocMemNhdsLE, ite_eq_left ht]

theorem PropextCondition.comp (h : PropextCondition I Y) {φ : ℝ → ℝ} (hc : Continuous φ) (hm : Monotone φ) (hs : φ.Surjective) :
    PropextCondition I fun t => Y (φ t) where
  of_applyInProof := h.of_applyInProof.comp hc hm
  mono := h.mono.comp hm
  on t := h.on (φ t)
  low := hs.exists.1 h.low
  high := hs.exists.1 h.high

theorem PropextCondition.degreeOfLeN (h : PropextCondition I Y) (h' : PropextCondition I' Y') : PropextCondition (I ∪ I') fun t => Y t ⊓ Y' t where
  of_applyInProof := h.of_applyInProof.map₂ h'.of_applyInProof (· ⊓ ·)
  mono _ _ hst := inf_le_inf (h.mono hst) (h'.mono hst)
  on t := subringInProof_130 (h.on t) (h'.on t)
  low := h.low.elim fun t ht => h'.low.elim fun t' ht' =>
    ⟨min t t', (inf_le_inf ((h.mono (min_le_left t t')).trans ht)
      ((h'.mono (min_le_right t t')).trans ht')).trans fun _ _ e =>
      valuationBoundIff.2 fun n hn => (Finset.mem_union.1 hn).elim (valuationBoundIff.1 e.1 n) (valuationBoundIff.1 e.2 n)⟩
  high := h.high.elim fun t ht => h'.high.elim fun t' ht' => ⟨max t t', by
    rw [top_unique (ht.ge.trans (h.mono (le_max_left t t'))),
      top_unique (ht'.ge.trans (h'.mono (le_max_right t t'))), inf_top_eq]⟩

theorem valuationBoundGt_2 {Z : SamplePartition N} (h : Z.IsSupportedOn I) (a b : ℝ) (hab : a ≤ b) :
    PropextCondition I fun t => if t ≤ a then coordinatePartition I else if t ≤ b then Z else ⊤ where
  of_applyInProof := (AntiAntitoneLowAntiData.const _).computableGt_2 ((AntiAntitoneLowAntiData.const _).computableGt_2 (AntiAntitoneLowAntiData.const _) b) a
  mono s t hst := by
    dsimp only
    split_ifs <;> first | exact le_rfl | exact h | exact le_top | linarith
  on t := show coordinatePartition I ≤ _ by split_ifs; exacts [le_rfl, h, le_top]
  low := ⟨a, by rw [ite_eq_left le_rfl]⟩
  high := ⟨b + 1, by rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]⟩

theorem diteEqLeftConstEq_2 (Z : SamplePartition N) (I : Finset N) :
    F Z = iocMemNhdsLE I fun t => if t ≤ 0 then coordinatePartition I else if t ≤ 1 then Z else ⊤ := by
  funext t
  simp only [PartitionPath.F, iocMemNhdsLE]
  split_ifs <;> first | rfl | exact valuationBoundEqBot.symm

theorem valuationBoundIdentity_26 (Z : SamplePartition N) (I : Finset N) :
    negativeStep Z I = iocMemNhdsLE I fun t => if t ≤ -1 then coordinatePartition I else if t ≤ 0 then Z else ⊤ := by
  funext t
  simp only [PartitionPath.negativeStep, iocMemNhdsLE]
  split_ifs <;> first | rfl | exact valuationBoundEqBot.symm | linarith

theorem polynomialIdentity_16 (ϱ : ℝ) (I : Finset N) (x : PartitionPath N) : x.lift ϱ I = iocMemNhdsLE I fun t => x.restrict I (t - ϱ) :=
  rfl

theorem iffDivLeIffZeroMul {ξ t : ℝ} (hξ : 0 < ξ) : t / ξ ≤ 0 ↔ t ≤ 0 := by
  rw [div_le_iff₀ hξ, zero_mul]

theorem evalIffIdentity_13 {ξ : ℝ} (hξ : 0 < ξ) : (iocMemNhdsLE I Y).dilate ξ = iocMemNhdsLE I fun t => Y (t / ξ) := by
  funext t
  simp only [PartitionPath.dilate, iocMemNhdsLE, iffDivLeIffZeroMul hξ]

theorem unionIdentity_9 (h : ∀ t, (Y t).IsSupportedOn I) (h' : ∀ t, (Y' t).IsSupportedOn I') (hd : Disjoint I I') :
    (iocMemNhdsLE I Y).add (iocMemNhdsLE I' Y') = iocMemNhdsLE (I ∪ I') fun t => Y t ⊓ Y' t := by
  funext t
  simp only [PartitionPath.add, iocMemNhdsLE]
  split_ifs
  exacts [unionIdentity_8 (h t) (h' t) hd, rfl]

theorem moveIdentity_18 {g : Equiv.Perm (SampleSpace N)} (h : (outsidePartition I).move g = outsidePartition I') :
    (iocMemNhdsLE I Y).move g = iocMemNhdsLE I' fun t => (Y t).move g := by
  funext t
  simp only [PartitionPath.move, iocMemNhdsLE]
  split_ifs
  exacts [by rw [← h]; exact (elimInr_8 g).map_inf _ _, rfl]

theorem PropextCondition.move (h : PropextCondition I Y) {g : Equiv.Perm (SampleSpace N)} (hg : (coordinatePartition I).move g = coordinatePartition I') :
    PropextCondition I' fun t => (Y t).move g where
  of_applyInProof := h.of_applyInProof.map (SamplePartition.move g)
  mono := (monotoneElimInr g).comp h.mono
  on t := show coordinatePartition I' ≤ _ by rw [← hg]; exact monotoneElimInr g (h.on t)
  low := h.low.imp fun t ht => by rw [← hg]; exact monotoneElimInr g ht
  high := h.high.imp fun t ht => by rw [ht, elimInrEqTop]

theorem unionIdentity_5 (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I') (hd : Disjoint I I') :
    x.add x' = iocMemNhdsLE (I ∪ I') fun t => x.restrict I t ⊓ x'.restrict I' t :=
  by rw [← unionIdentity_9 (subringInProof_69 x I) (subringInProof_69 x' I') hd, xIdentity_45 h, xIdentity_45 h']

theorem monoFinite_3 (h : x.IsFiltrationOn I) (h' : x.IsFiltrationOn I') : x.IsFiltrationOn (I ∩ I') :=
  { h with
    pos := fun t ht => subringInProof_146 (h.pos t ht) (h'.pos t ht)
    neg := fun t ht => by
      have b {J} (hJImpl : x.IsFiltrationOn J) : ElimActCondition J (x t) ∧ x t ≤ outsidePartition J := by
        rw [hJImpl.neg t ht]; exact ⟨valuationBound_45 (subringInProof_69 x J t), inf_le_right⟩
      exact ((b h).1.aevalIdentity_24 (b h').1).zEqValuationBound (zLeInter (b h).2 (b h').2) }

end ArithmeticProofFramework.DisjointUnusedSectionVarsTheory
