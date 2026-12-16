module
public import P.Framework.GaussianModelRealization.PartitionPaths.RenamingGroup
public import P.Framework.GaussianModelRealization.PartitionPaths.ElimInr

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.DisjointUnusedSectionVarsTheory
open ElimCondition
set_option linter.unusedSectionVars false
variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {I I' : Finset N} {Y Y' Z : SamplePartition N}

def normLeBoundedContinuousFunction (I : Finset N) (a b : SampleSpace N) : SampleSpace N := fun n => if n ∈ I then b n else a n

theorem valuationBound_49 (a b : SampleSpace N) : coordinatePartition I (normLeBoundedContinuousFunction I a b) b := valuationBoundIff.2 fun _ hn => ite_eq_left hn
theorem iteEqRight (a b : SampleSpace N) : outsidePartition I a (normLeBoundedContinuousFunction I a b) := iffElimCondition.2 fun _ hn => (ite_eq_right
    hn).symm

theorem bIdentity_23 {a b : SampleSpace N} (h : outsidePartition I a b) : normLeBoundedContinuousFunction I a b = b :=
  funext fun n => by by_cases hn : n ∈ I <;> simp [normLeBoundedContinuousFunction, hn, iffElimCondition.1 h n]

theorem iteTrueIteFalseEq (c : SampleSpace N) {a b : SampleSpace N} (h : coordinatePartition I a b) : normLeBoundedContinuousFunction I c a = normLeBoundedContinuousFunction I c b :=
  funext fun n => by by_cases hn : n ∈ I <;> simp [normLeBoundedContinuousFunction, hn, valuationBoundIff.1 h n]

theorem interIdentity_7 (c a : SampleSpace N) : normLeBoundedContinuousFunction I' c (normLeBoundedContinuousFunction I c a) = normLeBoundedContinuousFunction (I ∩ I') c a :=
  funext fun n => by by_cases h₁ : n ∈ I <;> by_cases h₂ : n ∈ I' <;> simp [normLeBoundedContinuousFunction, h₁, h₂]

theorem valuationBoundBound_2 (hd : Disjoint I I') : outsidePartition I ≤ coordinatePartition I' :=
  fun _ _ e => valuationBoundIff.2 fun n hn => iffElimCondition.1 e n (Finset.disjoint_right.1 hd hn)

theorem valuationBoundEqBot : coordinatePartition I ⊓ outsidePartition I = ⊥ := le_bot_iff.1 fun _ _ e => funext fun n =>
  if hn : n ∈ I then valuationBoundIff.1 e.1 n hn else iffElimCondition.1 e.2 n hn

theorem botIdentity_16 (h : Y ≤ coordinatePartition I) : Y ⊓ outsidePartition I = ⊥ :=
  le_bot_iff.1 ((inf_le_inf_right _ h).trans valuationBoundEqBot.le)

theorem subringInProof_65 (h : Y.IsSupportedOn I) (le : I ⊆ I') : Y.IsSupportedOn I' := (valuationBoundBound le).trans h

theorem subringInProof_130 (h : Y.IsSupportedOn I) (h' : Y'.IsSupportedOn I') : (Y ⊓ Y').IsSupportedOn (I ∪ I') :=
  le_inf (subringInProof_65 h Finset.subset_union_left) (subringInProof_65 h' Finset.subset_union_right)

theorem subringInProof_146 (h : Y.IsSupportedOn I) (h' : Y.IsSupportedOn I') : Y.IsSupportedOn (I ∩ I') := fun a b e =>
  Y.trans (h' (valuationBoundIff.2 fun n hn => by by_cases hI : n ∈ I <;> simp [normLeBoundedContinuousFunction, hI, hn, valuationBoundIff.1 e
      n]))
    (h (valuationBound_49 a b))

theorem valuationBoundEqY (h : Y.IsSupportedOn I) : Y ⊓ outsidePartition I ⊔ coordinatePartition I = Y := by
  refine le_antisymm (sup_le inf_le_left h) fun a b e => ?_
  exact (Y ⊓ outsidePartition I ⊔ coordinatePartition I).trans
    (le_sup_left (a := Y ⊓ outsidePartition I) ⟨Y.trans e (Y.symm (h (valuationBound_49 a b))), iteEqRight a b⟩)
    (le_sup_right (b := coordinatePartition I) (valuationBound_49 a b))

theorem unionIdentity_8 (h : Y.IsSupportedOn I) (h' : Y'.IsSupportedOn I') (hd : Disjoint I I') :
    Y ⊓ outsidePartition I ⊔ Y' ⊓ outsidePartition I' = Y ⊓ Y' ⊓ outsidePartition (I ∪ I') := by
  refine le_antisymm (sup_le (le_inf (le_inf inf_le_left (inf_le_right.trans ((valuationBoundBound_2
      hd).trans h')))
    (inf_le_right.trans (hnLeInProof Finset.subset_union_left))) (le_inf (le_inf (inf_le_right.trans
    ((valuationBoundBound_2 hd.symm).trans
        h)) inf_le_left) (inf_le_right.trans (hnLeInProof Finset.subset_union_right))))
    fun a b e => ?_
  obtain ⟨⟨mvPolynomialInProof_12, eY'⟩, zMod_11⟩ := e
  have hValuationBoundEqIteEqRight : coordinatePartition I' (normLeBoundedContinuousFunction I a b) a := valuationBoundIff.2 fun n hn => ite_eq_right (Finset.disjoint_right.1
      hd hn)
  have hcb : outsidePartition I' (normLeBoundedContinuousFunction I a b) b :=
    iffElimCondition.2 fun n hn => by by_cases hI : n ∈ I <;> simp [normLeBoundedContinuousFunction, hI, hn, iffElimCondition.1 zMod_11 n]
  exact (Y ⊓ outsidePartition I ⊔ Y' ⊓ outsidePartition I').trans
    (le_sup_left (a := Y ⊓ outsidePartition I) ⟨Y.trans mvPolynomialInProof_12 (Y.symm (h (valuationBound_49 a b))), iteEqRight a b⟩)
    (le_sup_right (b := Y' ⊓ outsidePartition I') ⟨Y'.trans (h' hValuationBoundEqIteEqRight) eY', hcb⟩)

def ElimActCondition (I : Finset N) (Z : SamplePartition N) : Prop := ∀ c a b, Z a b → Z (normLeBoundedContinuousFunction I c a) (normLeBoundedContinuousFunction I c b)

theorem valuationBound_45 (h : Y.IsSupportedOn I) : ElimActCondition I (Y ⊓ outsidePartition I) := fun c a b e =>
  ⟨Y.trans (h (valuationBound_49 c a)) (Y.trans e.1 (Y.symm (h (valuationBound_49 c b)))),
    iffElimCondition.2 fun _ hn => (ite_eq_right hn).trans (ite_eq_right hn).symm⟩

theorem ElimActCondition.aevalIdentity_24 (h : ElimActCondition I Z) (h' : ElimActCondition I' Z) : ElimActCondition (I ∩ I') Z := fun c a b e => by
  rw [← interIdentity_7, ← interIdentity_7]
  exact h' c _ _ (h c a b e)

theorem ElimActCondition.zEqValuationBound (h : ElimActCondition I Z) (le : Z ≤ outsidePartition I) : Z = (Z ⊔ coordinatePartition I) ⊓ outsidePartition I := by
  refine le_antisymm (le_inf le_sup_left le) fun a b e => ?_
  have := sup_le (a := Z) (b := coordinatePartition I) (c := Setoid.comap (normLeBoundedContinuousFunction I a) Z) (fun x y e' => h a x y e')
    (fun x y e' => by change Z (normLeBoundedContinuousFunction I a x) (normLeBoundedContinuousFunction I a y); rw [iteTrueIteFalseEq a e']) e.1
  change Z (normLeBoundedContinuousFunction I a a) (normLeBoundedContinuousFunction I a b) at this
  rwa [bIdentity_23 ((outsidePartition I).refl' a), bIdentity_23 e.2] at this

theorem zLeInter (h : Z ≤ outsidePartition I) (h' : Z ≤ outsidePartition I') : Z ≤ outsidePartition (I ∩ I') := fun _ _ e =>
  iffElimCondition.2 fun n hn => by
    rcases not_and_or.1 (Finset.mem_inter.not.1 hn) with hn | hn
    exacts [iffElimCondition.1 (h e) n hn, iffElimCondition.1 (h' e) n hn]

theorem elimInrEqBot (g : Equiv.Perm (SampleSpace N)) : (⊥ : SamplePartition N).move g = ⊥ := (elimInr_8 g).map_bot
theorem elimInrEqTop (g : Equiv.Perm (SampleSpace N)) : (⊤ : SamplePartition N).move g = ⊤ := (elimInr_8 g).map_top

private theorem disjointLeft {g : Equiv.Perm (SampleSpace N)} (hg : Renaming g I) (hd : Disjoint I I')
    {x y : SampleSpace N} (e : outsidePartition I' x y) : outsidePartition I' (g x) (g y) := iffElimCondition.2 fun n hn => by
  by_cases hI : n ∈ I
  · exact valuationBoundIff.1 (hg.2 x y (valuationBoundIff.2 fun m hm => iffElimCondition.1 e m (Finset.disjoint_left.1 hd
      hm))) n hI
  · rw [iffElimCondition.1 (hg.1 x) n hI, iffElimCondition.1 (hg.1 y) n hI]
    exact iffElimCondition.1 e n hn

theorem moveIdentity_14 {g : Equiv.Perm (SampleSpace N)} (hg : Renaming g I) (hd : Disjoint I I') :
    (outsidePartition I').move g = outsidePartition I' :=
  Setoid.ext fun a b => ⟨fun e => by simpa only [Equiv.apply_symm_apply] using disjointLeft hg hd e,
    fun e => disjointLeft hg.fderivIdentity hd e⟩

theorem renamingI {g r : Equiv.Perm (SampleSpace N)} (hg : Renaming g I) (h₁ : (coordinatePartition I).move r = coordinatePartition
    I')
    (h₂ : (outsidePartition I).move r = outsidePartition I') : Renaming (r * g * r⁻¹) I' := by
  refine ⟨fun ω => ?_, fun ω ω' e => ?_⟩
  · rw [← h₂]; change outsidePartition I (r.symm (r _)) _; rw [Equiv.symm_apply_apply]; exact hg.1 _
  · rw [← h₁] at e ⊢; change coordinatePartition I (r.symm (r _)) (r.symm (r _))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; exact hg.2 _ _ e

end ArithmeticProofFramework.DisjointUnusedSectionVarsTheory
