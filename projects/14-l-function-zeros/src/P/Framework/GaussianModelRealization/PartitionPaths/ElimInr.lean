module

public import P.Framework.GaussianModelRealization.GaussianModels.BinaryGaussianModel

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework
namespace ElimCondition
variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {I I' : Finset N}

omit [DecidableEq N] in
theorem valuationBoundIff {ω ω' : SampleSpace N} : coordinatePartition I ω ω' ↔ ∀ n ∈ I, ω n = ω' n :=
  funext_iff.trans Subtype.forall

omit [DecidableEq N] in
theorem iffElimCondition {ω ω' : SampleSpace N} : outsidePartition I ω ω' ↔ ∀ n ∉ I, ω n = ω' n :=
  funext_iff.trans Subtype.forall

omit [DecidableEq N] in
theorem valuationBoundBound (h : I ⊆ I') : coordinatePartition I' ≤ coordinatePartition I :=
  fun _ _ hw => valuationBoundIff.2 fun n hn => valuationBoundIff.1 hw n (h hn)

omit [DecidableEq N] in
theorem hnLeInProof (h : I ⊆ I') : outsidePartition I ≤ outsidePartition I' :=
  fun _ _ hw => iffElimCondition.2 fun n hn => iffElimCondition.1 hw n fun hI => hn (h hI)

theorem memSdiffLe : outsidePartition I ≤ coordinatePartition (I' \ I) :=
  fun _ _ hw => valuationBoundIff.2 fun n hn => iffElimCondition.1 hw n (Finset.mem_sdiff.1 hn).2

theorem hnMemSdiffLe : coordinatePartition (I' \ I) ⊓ outsidePartition I' ≤ outsidePartition I := fun _ _ hw =>
  iffElimCondition.2 fun n hn => if hn' : n ∈ I' then valuationBoundIff.1 hw.1 n (Finset.mem_sdiff.2 ⟨hn', hn⟩)
    else iffElimCondition.1 hw.2 n hn'

theorem monoFinite {x : PartitionPath N} (hx : x.IsFiltrationOn I) (h : I ⊆ I') : x.IsFiltrationOn I' :=
  { hx with
    pos t ht := (valuationBoundBound h).trans (hx.pos t ht)
    neg t ht := by
      have e := hx.neg t ht
      have hoff : x t ≤ outsidePartition I := e.trans_le inf_le_right
      refine le_antisymm (le_inf le_sup_left (hoff.trans (hnLeInProof h)))
        ((le_inf ?_ ?_).trans_eq e.symm)
      · exact inf_le_left.trans (sup_le_sup_left (valuationBoundBound h) _)
      · exact (inf_le_inf_right _ (sup_le (hoff.trans memSdiffLe)
          (valuationBoundBound Finset.sdiff_subset))).trans hnMemSdiffLe }

omit [DecidableEq N] in
theorem renamingInProof {g : Equiv.Perm (SampleSpace N)} (hg : Renaming g I) (h : I ⊆ I') :
    Renaming g I' :=
  ⟨fun ω => hnLeInProof h (hg.1 ω), fun ω ω' hw => valuationBoundIff.2 fun n hn =>
    (em (n ∈ I)).elim (fun hI => valuationBoundIff.1 (hg.2 ω ω' (valuationBoundBound h hw)) n hI) fun hI =>
    (iffElimCondition.1 (hg.1 ω) n hI).trans ((valuationBoundIff.1 hw n hn).trans (iffElimCondition.1 (hg.1 ω') n hI).symm)⟩

omit [DecidableEq N] in
theorem elimInrIff {g : Equiv.Perm (SampleSpace N)} {Y : SamplePartition N} {a b : SampleSpace N} :
    SamplePartition.move g Y a b ↔ Y (g.symm a) (g.symm b) := Iff.rfl

omit [DecidableEq N] in
theorem elimInrEqY (g : Equiv.Perm (SampleSpace N)) (Y : SamplePartition N) :
    SamplePartition.move g.symm (SamplePartition.move g Y) = Y :=
  Setoid.ext fun _ _ => by simp [elimInrIff]

omit [DecidableEq N] in
theorem monotoneElimInr (g : Equiv.Perm (SampleSpace N)) : Monotone (SamplePartition.move g) :=
  fun _ _ h _ _ hab => h hab

def elimInr_8 (g : Equiv.Perm (SampleSpace N)) : SamplePartition N ≃o SamplePartition N :=
  Equiv.toOrderIso ⟨SamplePartition.move g, SamplePartition.move g.symm, elimInrEqY g, elimInrEqY g.symm⟩
    (monotoneElimInr g) (monotoneElimInr g.symm)

omit [DecidableEq N] in
theorem elimInrIdentity_3 {g : Equiv.Perm (SampleSpace N)} (hg : Renaming g I) (hg' : Renaming g.symm I) :
    elimInr_8 g (coordinatePartition I) = coordinatePartition I :=
  Setoid.ext fun a b => ⟨fun h => by simpa using hg.2 (g.symm a) (g.symm b) h, hg'.2 a b⟩

omit [DecidableEq N] in
theorem elimInrIdentity_4 {g : Equiv.Perm (SampleSpace N)} (hg' : Renaming g.symm I) :
    elimInr_8 g (outsidePartition I) = outsidePartition I :=
  Setoid.ext fun a b => ⟨fun h => Eq.trans (hg'.1 a).symm (Eq.trans h (hg'.1 b)),
    fun h => Eq.trans (hg'.1 a) (Eq.trans h (hg'.1 b).symm)⟩

omit [DecidableEq N] in
theorem moveInProof_3 {x : PartitionPath N} (hx : x.IsFiltrationOn I) {g : Equiv.Perm (SampleSpace N)} (hg : Renaming g I)
    (hg' : Renaming g.symm I) : (x.move g).IsFiltrationOn I where
  mono := (monotoneElimInr g).comp hx.mono
  finite := (hx.finite.image _).subset (Set.range_comp (SamplePartition.move g) x).le
  left t := (hx.left t).imp fun _ ⟨hε, h⟩ => ⟨hε, fun s hs => congrArg (SamplePartition.move g) (h s hs)⟩
  low := hx.low.imp fun _ ht => (congrArg (elimInr_8 g) ht).trans (elimInr_8 g).map_bot
  high := hx.high.imp fun _ ht => (congrArg (elimInr_8 g) ht).trans (elimInr_8 g).map_top
  pos t ht := (elimInrIdentity_3 hg hg').symm.le.trans ((elimInr_8 g).monotone (hx.pos t ht))
  neg t ht := by
    have e := congrArg (elimInr_8 g) (hx.neg t ht)
    simp only [PartitionPath.restrict, OrderIso.map_inf, OrderIso.map_sup, elimInrIdentity_3 hg hg',
      elimInrIdentity_4 hg'] at e
    exact e

theorem moveInProof_5 {x : PartitionPath N} (hx : x.IsFinitelySupportedFiltration) {g : Equiv.Perm (SampleSpace N)} (hg : IsRenaming g)
    (hg' : IsRenaming g.symm) : (x.move g).IsFinitelySupportedFiltration := by
  obtain ⟨I, hI⟩ := hx
  obtain ⟨J, hJImpl⟩ := hg
  obtain ⟨K, hK⟩ := hg'
  refine ⟨I ∪ J ∪ K, moveInProof_3 (monoFinite hI ?_) (renamingInProof hJImpl ?_) (renamingInProof hK ?_)⟩ <;>
    intro n hn <;> simp [hn]

omit [DecidableEq N] in
theorem emptyEqTop : coordinatePartition (∅ : Finset N) = ⊤ :=
  eq_top_iff.2 fun _ _ _ => valuationBoundIff.2 fun n hn => by simp at hn

omit [DecidableEq N] in
theorem emptyEqBot_2 : outsidePartition (∅ : Finset N) = ⊥ :=
  eq_bot_iff.2 fun _ _ h => funext fun n => iffElimCondition.1 h n (by simp)

omit [DecidableEq N] in
theorem aevalIffEqBot (t : ℝ) : (PartitionPath.zero : PartitionPath N) t = if t ≤ 0 then ⊥ else ⊤ := by
  simp [PartitionPath.zero, PartitionPath.F]

omit [DecidableEq N] in
theorem aevalIff_6 : (PartitionPath.zero : PartitionPath N).IsFiltrationOn ∅ where
  mono s t hst := by
    rw [aevalIffEqBot, aevalIffEqBot]
    split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | (exfalso; linarith)
  finite := (Set.toFinite ({⊥, ⊤} : Set (SamplePartition N))).subset
    (Set.range_subset_iff.2 fun t => by rw [aevalIffEqBot]; split_ifs <;> simp)
  left t := by
    by_cases ht : t ≤ 0
    · exact ⟨1, one_pos, fun s hs => by simp [aevalIffEqBot, hs.2.trans ht, ht]⟩
    · exact ⟨t, not_le.1 ht, fun s hs => by simp [aevalIffEqBot, ht, show ¬s ≤ 0 by linarith [hs.1]]⟩
  low := ⟨0, by simp [aevalIffEqBot]⟩
  high := ⟨1, by simp [aevalIffEqBot]⟩
  pos t ht := by simp [SamplePartition.IsSupportedOn, aevalIffEqBot, not_le.2 ht]
  neg t ht := by simp [PartitionPath.restrict, aevalIffEqBot, ht, emptyEqBot_2]

end ElimCondition
end ArithmeticProofFramework
