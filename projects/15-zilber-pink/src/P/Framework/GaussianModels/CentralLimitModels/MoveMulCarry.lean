module
public import P.GaloisGaussianGeometry.PartitionConditions.FoundationsLemmas

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PairwiseDisjointMemSigmaTheory

structure NullCondition (g : Equiv.Perm (SampleSpace MixedAlphabetIndex)) (I B : Finset MixedAlphabetIndex) : Prop where
  atTopAlgebraMap : (coordinatePartition I).move g = coordinatePartition B
  hMoveIdentity : (outsidePartition I).move g = outsidePartition B

private theorem valuationBoundIff {I : Finset MixedAlphabetIndex} {ω ω' : SampleSpace MixedAlphabetIndex} : coordinatePartition I ω ω' ↔ ∀ n ∈ I, ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

private theorem iffElimCondition {I : Finset MixedAlphabetIndex} {ω ω' : SampleSpace MixedAlphabetIndex} : outsidePartition I ω ω' ↔ ∀ n ∉ I, ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

namespace NullCondition
variable {g g' : Equiv.Perm (SampleSpace MixedAlphabetIndex)} {I B B' : Finset MixedAlphabetIndex}

theorem mul (h' : NullCondition g' B B') (h : NullCondition g I B) : NullCondition (g' * g) I B' :=
  ⟨by rw [SamplePartition.move_mul, h.atTopAlgebraMap, h'.atTopAlgebraMap], by rw [SamplePartition.move_mul, h.hMoveIdentity, h'.hMoveIdentity]⟩

theorem fderivIdentity (h : NullCondition g I B) : NullCondition g⁻¹ B I :=
  ⟨by rw [← h.atTopAlgebraMap, ← SamplePartition.move_mul, inv_mul_cancel, SamplePartition.tagIdentity_3],
    by rw [← h.hMoveIdentity, ← SamplePartition.move_mul, inv_mul_cancel, SamplePartition.tagIdentity_3]⟩

theorem moveInProof (h : NullCondition g I B) {x : PartitionPath MixedAlphabetIndex} (hx : x.IsFiltrationOn I) : (x.move g).IsFiltrationOn B :=
  hx.move h.atTopAlgebraMap h.hMoveIdentity

theorem coeffIff_11 (h : NullCondition g I B) {ω ω' : SampleSpace MixedAlphabetIndex} :
    (∀ n ∈ B, g ω n = g ω' n) ↔ ∀ n ∈ I, ω n = ω' n := by
  rw [← valuationBoundIff, ← valuationBoundIff, ← h.atTopAlgebraMap]
  show coordinatePartition I (g.symm (g ω)) (g.symm (g ω')) ↔ _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
end NullCondition

private theorem moveIdentity_37 {B : Finset MixedAlphabetIndex} {g g' : Equiv.Perm (SampleSpace MixedAlphabetIndex)}
    (h₁ : ∀ ω, coordinatePartition B (g.symm ω) (g'.symm ω)) (h₂ : (outsidePartition B).move g = (outsidePartition B).move g')
    {x : PartitionPath MixedAlphabetIndex} (hx : x.IsFiltrationOn B) : x.move g = x.move g' := by
  have key : ∀ Y : SamplePartition MixedAlphabetIndex, coordinatePartition B ≤ Y → Y.move g = Y.move g' := fun Y hY => by
    ext a b
    show Y (g.symm a) (g.symm b) ↔ Y (g'.symm a) (g'.symm b)
    exact ⟨fun e => Y.trans (Y.symm (hY (h₁ a))) (Y.trans e (hY (h₁ b))),
      fun e => Y.trans (hY (h₁ a)) (Y.trans e (Y.symm (hY (h₁ b))))⟩
  funext t
  show SamplePartition.move g (x t) = SamplePartition.move g' (x t)
  by_cases ht : t ≤ 0
  · rw [hx.neg t ht, SamplePartition.moveIdentity_7, SamplePartition.moveIdentity_7, h₂, key (x.restrict B t) le_sup_right]
  · exact key _ (hx.pos t (not_le.1 ht))

section Swap
variable {u : Equiv.Perm (SampleSpace MixedAlphabetIndex)} {B B' : Finset MixedAlphabetIndex}

private def imageInvFunOn (u : Equiv.Perm (SampleSpace MixedAlphabetIndex)) (B B' : Finset MixedAlphabetIndex) (ω : SampleSpace MixedAlphabetIndex) : SampleSpace MixedAlphabetIndex :=
  fun n => if n ∈ B' then u ω n else if n ∈ B then u⁻¹ ω n else ω n

private theorem iteEqLeftEq_2 {n : MixedAlphabetIndex} (hn : n ∈ B') (ω : SampleSpace MixedAlphabetIndex) :
    imageInvFunOn u B B' ω n = u ω n := by simp [imageInvFunOn, hn]

private theorem iteEqRightDisjointLeftEq (hd : Disjoint B B') {n : MixedAlphabetIndex} (hn : n ∈ B) (ω : SampleSpace MixedAlphabetIndex) :
    imageInvFunOn u B B' ω n = u⁻¹ ω n := by simp [imageInvFunOn, hn, Finset.disjoint_left.1 hd hn]

private theorem iteEqRightHnEq {n : MixedAlphabetIndex} (hn : n ∉ B) (hn' : n ∉ B') (ω : SampleSpace MixedAlphabetIndex) :
    imageInvFunOn u B B' ω n = ω n := by simp [imageInvFunOn, hn, hn']

private theorem involutiveInProof (hu : NullCondition u B B') (hd : Disjoint B B') :
    Function.Involutive (imageInvFunOn u B B') := by
  intro ω
  funext n
  by_cases h' : n ∈ B'
  · rw [iteEqLeftEq_2 h', hu.coeffIff_11.2 (fun m hm => iteEqRightDisjointLeftEq hd hm ω) n h',
      ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
  · by_cases h : n ∈ B
    · rw [iteEqRightDisjointLeftEq hd h, hu.fderivIdentity.coeffIff_11.2 (fun m hm => iteEqLeftEq_2 hm ω) n h,
        ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
    · rw [iteEqRightHnEq h h', iteEqRightHnEq h h']

theorem NullCondition.moveIdentity_8 (hu : NullCondition u B B') (hd : Disjoint B B') :
    ∃ h, Renaming h (B ∪ B') ∧ ∀ x : PartitionPath MixedAlphabetIndex, x.IsFiltrationOn B → x.move h = x.move u := by
  have hi := involutiveInProof hu hd
  refine ⟨⟨imageInvFunOn u B B', imageInvFunOn u B B', hi, hi⟩, ⟨fun ω => ?_, fun ω ω' hω => ?_⟩,
    fun x hx => moveIdentity_37 (fun ω => ?_) ?_ hx⟩
  · show outsidePartition (B ∪ B') (imageInvFunOn u B B' ω) ω
    refine iffElimCondition.2 fun n hn => ?_
    rw [Finset.mem_union, not_or] at hn
    exact iteEqRightHnEq hn.1 hn.2 ω
  · show coordinatePartition (B ∪ B') (imageInvFunOn u B B' ω) (imageInvFunOn u B B' ω')
    have hScIdentity_4 := valuationBoundIff.1 hω
    refine valuationBoundIff.2 fun n hn => ?_
    rcases Finset.mem_union.1 hn with hn | hn
    · rw [iteEqRightDisjointLeftEq hd hn, iteEqRightDisjointLeftEq hd hn]
      exact hu.fderivIdentity.coeffIff_11.2 (fun m hm => hScIdentity_4 m (Finset.mem_union_right _ hm)) n hn
    · rw [iteEqLeftEq_2 hn, iteEqLeftEq_2 hn]
      exact hu.coeffIff_11.2 (fun m hm => hScIdentity_4 m (Finset.mem_union_left _ hm)) n hn
  · exact valuationBoundIff.2 fun n hn => iteEqRightDisjointLeftEq hd hn ω
  · rw [hu.hMoveIdentity]
    ext a b
    show outsidePartition B (imageInvFunOn u B B' a) (imageInvFunOn u B B' b) ↔ outsidePartition B' a b
    rw [iffElimCondition, iffElimCondition]
    constructor
    · intro h n hn
      by_cases hB : n ∈ B
      · refine hu.coeffIff_11.1 (fun m hm => ?_) n hB
        rw [← iteEqLeftEq_2 hm, ← iteEqLeftEq_2 hm]
        exact h m (Finset.disjoint_right.1 hd hm)
      · simpa only [iteEqRightHnEq hB hn] using h n hB
    · intro h n hn
      by_cases hB' : n ∈ B'
      · rw [iteEqLeftEq_2 hB', iteEqLeftEq_2 hB']
        exact hu.coeffIff_11.2 (fun m hm => h m (Finset.disjoint_left.1 hd hm)) n hB'
      · rw [iteEqRightHnEq hn hB', iteEqRightHnEq hn hB']
        exact h n hB'
end Swap

variable {A : Type} {s : Finset A} {u : A → Equiv.Perm (SampleSpace MixedAlphabetIndex)} {B B' : A → Finset MixedAlphabetIndex}

private theorem moveIdentity_36 (hu : ∀ a ∈ s, NullCondition (u a) (B a) (B' a))
    (hd : ∀ a ∈ s, Disjoint (B a) (B' a)) (hs : (s : Set A).PairwiseDisjoint fun a => B a ∪ B' a) :
    ∃ h, Renaming h (s.biUnion fun a => B a ∪ B' a) ∧
      ∀ a ∈ s, ∀ x : PartitionPath MixedAlphabetIndex, x.IsFiltrationOn (B a) → x.move h = x.move (u a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Renaming.ackMembership _, by simp⟩
  | insert b s hb ih =>
    obtain ⟨h₁, hr₁, hm₁⟩ := ih (fun a ha => hu a (Finset.mem_insert_of_mem ha))
      (fun a ha => hd a (Finset.mem_insert_of_mem ha)) (hs.subset (by simp))
    obtain ⟨h₀, hr₀, hm₀⟩ := (hu b (Finset.mem_insert_self b s)).moveIdentity_8
      (hd b (Finset.mem_insert_self b s))
    have hdis : Disjoint (B b ∪ B' b) (s.biUnion fun a => B a ∪ B' a) := by
      refine (Finset.disjoint_biUnion_right _ _ _).2 fun a ha =>
        hs (by simp) (by simp [ha]) fun e => hb (e ▸ ha)
    refine ⟨h₁ * h₀, ?_, fun a ha x hx => ?_⟩
    · rw [Finset.biUnion_insert]
      exact (hr₁.mono Finset.subset_union_right).mul (hr₀.mono Finset.subset_union_left)
    rw [PartitionPath.move_mul]
    obtain rfl | ha := Finset.mem_insert.1 ha
    · rw [hm₀ x hx]
      exact ((hu a (Finset.mem_insert_self a s)).moveInProof hx).moveEqX hr₁
        (hdis.symm.mono_right Finset.subset_union_right)
    · rw [hx.moveEqX hr₀ (hdis.mono_right
        (Finset.subset_union_left.trans (Finset.subset_biUnion_of_mem (fun a => B a ∪ B' a) ha))), hm₁ a ha x hx]

theorem moveIdentity_29 (hu : ∀ a ∈ s, NullCondition (u a) (B a) (B' a)) (hB : (s : Set A).PairwiseDisjoint B)
    (hB' : (s : Set A).PairwiseDisjoint B') :
    ∃ h, IsRenaming h ∧ ∀ a ∈ s, ∀ x : PartitionPath MixedAlphabetIndex, x.IsFiltrationOn (B a) → x.move h = x.move (u a) := by
  classical
  obtain ⟨σ, hσ, -, etaInProof_2, hfix⟩ := ArithmeticProofFramework.nIdentity_4 (s.biUnion B) (s.biUnion B')
  obtain ⟨w, hw, -, hwmImpl⟩ := renamingEqValuationBound σ (fun n => congrArg (· + 2) (hσ n)) _ hfix
  have hC : ∀ a ∈ s, (B a).image σ ⊆ (s.biUnion B).image σ := fun a ha =>
    Finset.image_subset_image (Finset.subset_biUnion_of_mem B ha)
  have hwc : ∀ a, NullCondition w (B a) ((B a).image σ) := fun a => ⟨(hwmImpl _).1, (hwmImpl _).2⟩
  have indepFunGt : ∀ a ∈ s, ∀ b ∈ s, Disjoint ((B a).image σ) (B' b) := fun a ha b hb =>
    (etaInProof_2.mono (hC a ha) Finset.subset_union_left).mono_right (Finset.subset_biUnion_of_mem B' hb)
  obtain ⟨h₂, hr₂, hm₂⟩ := moveIdentity_36 (u := fun a => u a * w⁻¹)
    (B := fun a => (B a).image σ) (B' := B') (fun a ha => (hu a ha).mul (hwc a).fderivIdentity)
    (fun a ha => indepFunGt a ha a ha) (fun a ha b hb hab => by
      refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_right.2 ⟨?_, indepFunGt a ha b hb⟩,
        Finset.disjoint_union_right.2 ⟨(indepFunGt b hb a ha).symm, hB' ha hb hab⟩⟩
      exact (Finset.disjoint_image σ.injective).2 (hB ha hb hab))
  refine ⟨h₂ * w, IsRenaming.mul ⟨_, hr₂⟩ ⟨_, hw⟩, fun a ha x hx => ?_⟩
  rw [PartitionPath.move_mul, hm₂ a ha _ ((hwc a).moveInProof hx), ← PartitionPath.move_mul, inv_mul_cancel_right]

def NullConditionMoveCondition (φ : PartitionPath MixedAlphabetIndex → PartitionPath MixedAlphabetIndex) (I B : Finset MixedAlphabetIndex) : Prop :=
  ∃ g, IsRenaming g ∧ NullCondition g I B ∧ ∀ x : PartitionPath MixedAlphabetIndex, x.IsFiltrationOn I → φ x = x.move g

namespace NullConditionMoveCondition
variable {φ φ' : PartitionPath MixedAlphabetIndex → PartitionPath MixedAlphabetIndex} {I B B' : Finset MixedAlphabetIndex} {x : PartitionPath MixedAlphabetIndex}

theorem moveInProof (h : NullConditionMoveCondition φ I B) (hx : x.IsFiltrationOn I) : (φ x).IsFiltrationOn B :=
  let ⟨_, _, hc, hφ⟩ := h
  hφ x hx ▸ hc.moveInProof hx

theorem norm (h : NullConditionMoveCondition φ I B) (hx : x.IsFiltrationOn I) : (φ x).norm = x.norm :=
  let ⟨_, hg, _, hφ⟩ := h
  hφ x hx ▸ PartitionPath.IsFinitelySupportedFiltration.moveEqNorm ⟨I, hx⟩ hg

theorem comp (h' : NullConditionMoveCondition φ' B B') (h : NullConditionMoveCondition φ I B) : NullConditionMoveCondition (fun x => φ' (φ x)) I B' := by
  obtain ⟨g, hg, hc, hφ⟩ := h
  obtain ⟨g', hg', hc', hφ'⟩ := h'
  refine ⟨g' * g, hg'.mul hg, hc'.mul hc, fun x hx => ?_⟩
  show φ' (φ x) = _
  rw [hφ x hx, hφ' _ (hc.moveInProof hx), PartitionPath.move_mul]
end NullConditionMoveCondition

theorem imageSupIdentity_2 (c : ℕ) (I : Finset MixedAlphabetIndex) : NullConditionMoveCondition (PartitionPath.mvPolynomialIffAeval_2 c) I (I.image (MixedAlphabetIndex.supIdentity c)) := by
  obtain ⟨g, h₁, h₂, h₃⟩ := moveIdentity_5 c I
  exact ⟨g.1, g.2, ⟨h₁, h₂⟩, h₃⟩

theorem moveInProof_4 {m : ℕ} (c : BlockCopies m) (j : Fin m) (k : Fin (c.q j)) :
    NullConditionMoveCondition (PartitionPath.move (c.g j k).1) (c.I j) (c.I' j k) :=
  ⟨_, (c.g j k).2, ⟨c.move_coordinatePartition j k, c.move_outsidePartition j k⟩, fun _ _ => rfl⟩

theorem moveIdentity_22 {I : A → Finset MixedAlphabetIndex} {φ φ' : A → PartitionPath MixedAlphabetIndex → PartitionPath MixedAlphabetIndex}
    (h : ∀ a ∈ s, NullConditionMoveCondition (φ a) (I a) (B a)) (h' : ∀ a ∈ s, NullConditionMoveCondition (φ' a) (I a) (B' a))
    (hB : (s : Set A).PairwiseDisjoint B) (hB' : (s : Set A).PairwiseDisjoint B') :
    ∃ g, IsRenaming g ∧ ∀ a ∈ s, ∀ x : PartitionPath MixedAlphabetIndex, x.IsFiltrationOn (I a) → (φ a x).move g = φ' a x := by
  simp only [NullConditionMoveCondition] at h h'
  choose! g hg using h
  choose! g' hg' using h'
  obtain ⟨k, hk, injRingHom⟩ := moveIdentity_29 (u := fun a => g' a * (g a)⁻¹)
    (fun a ha => (hg' a ha).2.1.mul (hg a ha).2.1.fderivIdentity) hB hB'
  refine ⟨k, hk, fun a ha x hx => ?_⟩
  rw [(hg a ha).2.2 x hx, injRingHom a ha _ ((hg a ha).2.1.moveInProof hx), ← PartitionPath.move_mul, inv_mul_cancel_right, (hg' a ha).2.2 x hx]

end ArithmeticProofFramework.PairwiseDisjointMemSigmaTheory
