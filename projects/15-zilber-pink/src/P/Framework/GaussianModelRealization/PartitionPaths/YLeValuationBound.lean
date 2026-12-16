module
public import P.Framework.GaussianModelRealization.PartitionPaths.BlockCopies
public import P.Framework.GaussianModelRealization.PartitionPaths.ElimInr

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.RenamingLeBotIffTheory
open ElimCondition PartitionPath
variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {I I' D : Finset N} {x x' : PartitionPath N} {Y Y' Z : SamplePartition N}

private def normLeBoundedContinuousFunction (I : Finset N) (a b : SampleSpace N) : SampleSpace N := fun n => if n ∈ I then b n else a n
private theorem valuationBound_49 (a b : SampleSpace N) : coordinatePartition I (normLeBoundedContinuousFunction I a b) b := valuationBoundIff.2 fun n hn => by simp [normLeBoundedContinuousFunction, hn]
private theorem iteEqRight (a b : SampleSpace N) : outsidePartition I a (normLeBoundedContinuousFunction I a b) := iffElimCondition.2 fun n hn => by simp [normLeBoundedContinuousFunction, hn]
private theorem elimInrSizeCarrier (h : Y.IsSupportedOn I) {a b : SampleSpace N} (e : coordinatePartition I a b) : Y a b := h e
private theorem relEqENNReal_16 {r s : SamplePartition N} {a c b : SampleSpace N} (h₁ : r a c) (h₂ : s c b) : (r ⊔ s) a b :=
  Setoid.trans' _ (le_sup_left (b := s) h₁) (le_sup_right (a := r) h₂)

theorem valuationBoundBound_2 (hd : Disjoint I D) : outsidePartition I ≤ coordinatePartition D :=
  fun _ _ e => valuationBoundIff.2 fun n hn => iffElimCondition.1 e n (Finset.disjoint_right.1 hd hn)

theorem valuationBoundEqBot : coordinatePartition I ⊓ outsidePartition I = ⊥ :=
  le_bot_iff.1 fun _ _ e => funext fun n => by
    by_cases hn : n ∈ I
    exacts [valuationBoundIff.1 e.1 n hn, iffElimCondition.1 e.2 n hn]

theorem valuationBoundEqY (h : Y.IsSupportedOn I) : Y ⊓ outsidePartition I ⊔ coordinatePartition I = Y :=
  le_antisymm (sup_le inf_le_left h) fun a b e =>
    relEqENNReal_16 ⟨Setoid.trans' Y e (Setoid.symm' Y (elimInrSizeCarrier h (valuationBound_49 a b))),
        iteEqRight a b⟩ (valuationBound_49 a b)

theorem yLeZ (hY : Y.IsSupportedOn I) (hZImpl : Z.IsSupportedOn I) (hd : Disjoint I D) (h : Y ⊓ coordinatePartition D ≤ Z) : Y ≤ Z := fun a b e => by
  have hc : (Y ⊓ coordinatePartition D) a (normLeBoundedContinuousFunction I a b) :=
    ⟨Setoid.trans' Y e (Setoid.symm' Y (elimInrSizeCarrier hY (valuationBound_49 a b))), valuationBoundBound_2 hd (iteEqRight a b)⟩
  exact Setoid.trans' Z (h hc) (elimInrSizeCarrier hZImpl (valuationBound_49 a b))

theorem subringInProof_69 (x : PartitionPath N) (I : Finset N) (t : ℝ) : (x.restrict I t).IsSupportedOn I := le_sup_right

theorem monotoneInProof_16 (h : x.IsFiltrationOn I) : Monotone (x.restrict I) := fun _ _ hst => sup_le_sup_right (h.mono hst) _

theorem supEqLeftPosEq (h : x.IsFiltrationOn I) {t : ℝ} (ht : 0 < t) : x.restrict I t = x t := sup_eq_left.2 (h.pos t ht)

theorem liftEqSub (ϱ t : ℝ) : (x.lift ϱ I).restrict I t = x.restrict I (t - ϱ) := by
  simp only [PartitionPath.restrict, PartitionPath.lift]
  split_ifs
  · exact valuationBoundEqY (subringInProof_69 x I _)
  · exact sup_eq_left.2 (subringInProof_69 x I _)

theorem valuationBoundIdentity_11 (h : Y.IsSupportedOn I) (t : ℝ) : (F Y).restrict I t = if t ≤ 0 then coordinatePartition I else if t ≤ 1 then Y else ⊤ := by
  simp only [PartitionPath.restrict, PartitionPath.F]
  split_ifs
  · simp
  · exact sup_eq_left.2 h
  · simp

theorem aevalIffEqValuationBound (t : ℝ) : (zero : PartitionPath N).restrict I t = if t ≤ 0 then coordinatePartition I else ⊤ := by
  simp only [PartitionPath.restrict, PartitionPath.zero, PartitionPath.F]
  split_ifs <;> first | linarith | simp

theorem valuationBoundIdentity_24 (t : ℝ) : (F (coordinatePartition I)).restrict I t = if t ≤ 1 then coordinatePartition I else ⊤ := by
  simp only [PartitionPath.restrict, PartitionPath.F]
  split_ifs <;> first | linarith | simp

theorem submoduleConditionEqValuationBound (t : ℝ) : (negativeStep ⊤ I).restrict I t = if t ≤ -1 then coordinatePartition I else ⊤ := by
  simp only [PartitionPath.restrict, PartitionPath.negativeStep]
  split_ifs
  · simp
  · exact valuationBoundEqY le_top
  · simp

theorem moveIdentity_23 {g : Equiv.Perm (SampleSpace N)} (hg : Renaming g I) (t : ℝ) :
    (x.move g).restrict I t = (x.restrict I t).move g := by
  simp only [PartitionPath.restrict, PartitionPath.move]
  rw [SamplePartition.moveIdentity_12, hg.valuationBoundIdentity.1]

theorem unionIdentity_6 (h : x.IsFiltrationOn I) (h' : x'.IsFiltrationOn I') (hd : Disjoint I I') (t : ℝ) :
    (x.add x').restrict (I ∪ I') t = x.restrict I t ⊓ x'.restrict I' t := by
  simp only [PartitionPath.restrict, PartitionPath.add]
  split_ifs with ht
  · apply le_antisymm
    · have hx : x t ≤ outsidePartition I := (h.neg t ht).le.trans inf_le_right
      have hx' : x' t ≤ outsidePartition I' := (h'.neg t ht).le.trans inf_le_right
      refine sup_le (sup_le (le_inf le_sup_left ?_) (le_inf ?_ le_sup_left)) (le_inf ?_ ?_)
      · exact hx.trans ((valuationBoundBound_2 hd).trans le_sup_right)
      · exact hx'.trans ((valuationBoundBound_2 hd.symm).trans le_sup_right)
      · exact (valuationBoundBound Finset.subset_union_left).trans le_sup_right
      · exact (valuationBoundBound Finset.subset_union_right).trans le_sup_right
    · intro a b e
      have hac : x t a (normLeBoundedContinuousFunction I a b) := by
        rw [h.neg t ht]
        exact ⟨Setoid.trans' _ e.1 (Setoid.symm' _ (elimInrSizeCarrier (subringInProof_69 x I t) (valuationBound_49 a b))),
            iteEqRight a b⟩
      have hcd : x' t (normLeBoundedContinuousFunction I a b) (normLeBoundedContinuousFunction I' (normLeBoundedContinuousFunction I a b) b) := by
        rw [h'.neg t ht]
        refine ⟨?_, iteEqRight _ b⟩
        have hca := Setoid.symm' _ (elimInrSizeCarrier (subringInProof_69 x' I' t) (valuationBoundBound_2 hd (iteEqRight a b)))
        exact Setoid.trans' _ hca (Setoid.trans' _ e.2
          (Setoid.symm' _ (elimInrSizeCarrier (subringInProof_69 x' I' t) (valuationBound_49 _ b))))
      refine relEqENNReal_16 (relEqENNReal_16 hac hcd) (valuationBoundIff.2 fun n hn => ?_)
      by_cases h1 : n ∈ I'
      · simp [normLeBoundedContinuousFunction, h1]
      · simp [normLeBoundedContinuousFunction, h1, (Finset.mem_union.1 hn).resolve_right h1]
  · have ht' : 0 < t := not_le.1 ht
    rw [sup_eq_left.2 (h.pos t ht'), sup_eq_left.2 (h'.pos t ht')]
    exact sup_eq_left.2 (le_inf ((valuationBoundBound Finset.subset_union_left).trans (h.pos t ht'))
      ((valuationBoundBound Finset.subset_union_right).trans (h'.pos t ht')))

theorem unionEqAevalIff (h : x.IsFiltrationOn I) (hd : Disjoint I D) (t : ℝ) :
    x.restrict (I ∪ D) t = x.restrict I t ⊓ (zero : PartitionPath N).restrict D t := by
  have := unionIdentity_6 h (ArithmeticProofFramework.PartitionPath.aevalIff_6 (I := D)) hd t
  rwa [ArithmeticProofFramework.PartitionPath.aevalIffEqX] at this

theorem yLeValuationBound (hY : Y.IsSupportedOn I) (p : Prop) [Decidable p] :
    Y ≤ (if p then coordinatePartition I else ⊤) ∨ (if p then coordinatePartition I else ⊤) ≤ Y := by
  split_ifs
  exacts [Or.inr hY, Or.inl le_top]

end ArithmeticProofFramework.RenamingLeBotIffTheory
