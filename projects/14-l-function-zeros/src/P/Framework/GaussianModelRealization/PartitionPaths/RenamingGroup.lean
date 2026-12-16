module
public import P.Framework.GaussianModelRealization.PartitionPaths.PartitionPathsAndColumnAxioms
import P.Framework.GaussianModelRealization.PartitionPaths.Restrict
import P.Framework.GaussianModelRealization.PartitionPaths.EquivPerm

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
set_option warn.classDefReducibility false
universe u

set_option linter.unusedSectionVars false

section General
variable {N : Type} [CoordinateAlphabet N] [DecidableEq N]

theorem Renaming.mono {g : Equiv.Perm (SampleSpace N)} {I I' : Finset N} (h : Renaming g I) (le : I ⊆ I') :
    Renaming g I' := ElimCondition.renamingInProof h le
theorem Renaming.mul {g h : Equiv.Perm (SampleSpace N)} {I : Finset N} (hg : Renaming g I) (hh : Renaming h I) :
    Renaming (g * h) I :=
  ⟨fun ω => (outsidePartition I).trans (hg.1 (h ω)) (hh.1 ω), fun _ _ e => hg.2 _ _ (hh.2 _ _ e)⟩
theorem Renaming.fderivIdentity {g : Equiv.Perm (SampleSpace N)} {I : Finset N} (hg : Renaming g I) : Renaming g⁻¹ I :=
  RenamingMemFinsetImageTheory.renamingInProof_2 hg
theorem Renaming.ackMembership (I : Finset N) : Renaming (1 : Equiv.Perm (SampleSpace N)) I :=
  ⟨fun ω => (outsidePartition I).refl' ω, fun _ _ e => e⟩
theorem IsRenaming.mul {g h : Equiv.Perm (SampleSpace N)} (hg : IsRenaming g) (hh : IsRenaming h) :
    IsRenaming (g * h) := by
  obtain ⟨I, hI⟩ := hg
  obtain ⟨J, hJImpl⟩ := hh
  exact ⟨I ∪ J, (hI.mono Finset.subset_union_left).mul (hJImpl.mono Finset.subset_union_right)⟩

def subgroupEquiv_7 (I : Finset N) : Subgroup (Equiv.Perm (SampleSpace N)) where
  carrier := {g | Renaming g I}
  mul_mem' := Renaming.mul
  one_mem' := Renaming.ackMembership I
  inv_mem' := Renaming.fderivIdentity

def renamingGroup (N : Type) [CoordinateAlphabet N] [DecidableEq N] : Subgroup (Equiv.Perm (SampleSpace N)) where
  carrier := {g | IsRenaming g}
  mul_mem' := IsRenaming.mul
  one_mem' := ⟨∅, Renaming.ackMembership ∅⟩
  inv_mem' := fun ⟨I, h⟩ => ⟨I, h.fderivIdentity⟩

theorem subgroupEquiv_11 (I : Finset N) : Finite (subgroupEquiv_7 I) :=
  Finite.of_injective (fun g : subgroupEquiv_7 I => RenamingMemFinsetImageTheory.equivPerm_19 (g.2 : Renaming g.1 I))
    fun a b h => Subtype.ext (RenamingMemFinsetImageTheory.gIdentity_10 a.2 b.2 (congrArg DFunLike.coe h))
theorem renamingGroup.adjoinIntegralClosure_2 (s : Finset (renamingGroup N)) : Finite (Subgroup.closure (s : Set (renamingGroup N))) := by
  choose J hJImpl using fun g : renamingGroup N => (g.2 : ∃ I : Finset N, Renaming g.1 I)
  let H : Subgroup (renamingGroup N) := (subgroupEquiv_7 (s.biUnion J)).comap (renamingGroup N).subtype
  have hle : Subgroup.closure (s : Set (renamingGroup N)) ≤ H :=
    (Subgroup.closure_le H).2 fun g hg => (hJImpl g).mono (Finset.subset_biUnion_of_mem J hg)
  have : Finite H := @Finite.of_injective _ _ (subgroupEquiv_11 _) (fun g : H => (⟨g.1.1, g.2⟩ : subgroupEquiv_7 (s.biUnion J)))
    fun a b h => Subtype.ext (Subtype.ext (congrArg (fun x : subgroupEquiv_7 (s.biUnion J) => x.1) h))
  exact Finite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)
theorem moveIdentity_8 (I : Finset N) (e : Equiv.Perm ((n : I) → Fin (CoordinateAlphabet.size (n : N)))) :
    ∃ g, Renaming g I ∧ ∀ ω (n : I), g ω n = e (fun m => ω m) n :=
  ⟨RenamingMemFinsetImageTheory.equivPerm_17 I e, RenamingMemFinsetImageTheory.renamingEquivPerm_3 e, fun ω n => congrFun (RenamingMemFinsetImageTheory.restrictIdentity_3 e ω) n⟩

theorem SamplePartition.tagIdentity_3 (Y : SamplePartition N) : Y.move 1 = Y := Setoid.ext fun _ _ => Iff.rfl
theorem SamplePartition.move_mul (g h : Equiv.Perm (SampleSpace N)) (Y : SamplePartition N) : Y.move (g * h) = (Y.move h).move g :=
  Setoid.ext fun _ _ => Iff.rfl
theorem SamplePartition.moveIdentity_7 (g : Equiv.Perm (SampleSpace N)) (Y Y' : SamplePartition N) : (Y ⊓ Y').move g = Y.move g ⊓ Y'.move g :=
  (ElimCondition.elimInr_8 g).map_inf Y Y'
theorem SamplePartition.moveIdentity_12 (g : Equiv.Perm (SampleSpace N)) (Y Y' : SamplePartition N) : (Y ⊔ Y').move g = Y.move g ⊔ Y'.move g :=
  (ElimCondition.elimInr_8 g).map_sup Y Y'
theorem SamplePartition.moveIff (g : Equiv.Perm (SampleSpace N)) {Y Y' : SamplePartition N} : Y.move g ≤ Y'.move g ↔ Y ≤ Y' :=
  (ElimCondition.elimInr_8 g).le_iff_le
theorem Renaming.valuationBoundIdentity {g : Equiv.Perm (SampleSpace N)} {I : Finset N} (h : Renaming g I) :
    (coordinatePartition I).move g = coordinatePartition I ∧ (outsidePartition I).move g = outsidePartition I :=
  ⟨ElimCondition.elimInrIdentity_3 h (RenamingMemFinsetImageTheory.renamingInProof_2 h), ElimCondition.elimInrIdentity_4 (RenamingMemFinsetImageTheory.renamingInProof_2 h)⟩
theorem Renaming.moveEqX {g : Equiv.Perm (SampleSpace N)} {I I' : Finset N} (h : Renaming g I)
    (hd : Disjoint I I') {Y : SamplePartition N} (hY : Y.IsSupportedOn I') : Y.move g = Y := by
  have k : ∀ a, Y (g.symm a) a := fun a => hY (RenamingMemFinsetImageTheory.valuationBoundBound_2 hd ((RenamingMemFinsetImageTheory.renamingInProof_2 h).1 a))
  exact Setoid.ext fun a b => ⟨fun e => Y.trans (Y.symm (k a)) (Y.trans e (k b)),
    fun e => Y.trans (k a) (Y.trans e (Y.symm (k b)))⟩
theorem Renaming.moveIdentity_11 {g : Equiv.Perm (SampleSpace N)} {I : Finset N} (h : Renaming g I) {Y : SamplePartition N}
    (hY : Y.IsSupportedOn I) : (Y.move g).IsSupportedOn I ∧ partitionEntropy I (Y.move g) = partitionEntropy I Y :=
  ⟨fun a b e => hY ((RenamingMemFinsetImageTheory.renamingInProof_2 h).2 a b e), RenamingMemFinsetImageTheory.moveIdentity_11 h hY⟩
theorem PartitionPath.tagIdentity_3 (x : PartitionPath N) : x.move 1 = x := funext fun t => SamplePartition.tagIdentity_3 (x t)
theorem PartitionPath.move_mul (g h : Equiv.Perm (SampleSpace N)) (x : PartitionPath N) : x.move (g * h) = (x.move h).move g :=
  funext fun t => SamplePartition.move_mul g h (x t)

open Classical in
def univFilter_27 {α : Type} (I : Finset N) (f : SampleSpace N → α) (a : α) : ℕ :=
  (Finset.univ.filter fun b : (n : I) → Fin (CoordinateAlphabet.size (n : N)) => f (extendByZero I b) = a).card
theorem algebraicNumbersEqConj {α : Type} (I : Finset N) (f f' : SampleSpace N → α) (hf : SamplePartition.IsSupportedOn (Setoid.ker f) I)
    (hf' : SamplePartition.IsSupportedOn (Setoid.ker f') I) (h : ∀ a, univFilter_27 I f a = univFilter_27 I f' a) :
    ∃ g, Renaming g I ∧ ∀ ω, f' (g ω) = f ω := by
  classical
  unfold univFilter_27 at h
  obtain ⟨e, he⟩ := RenamingMemFinsetImageTheory.existsEquivPerm_4 (fun b => f (extendByZero I b)) (fun b => f' (extendByZero I b))
    fun a => by convert h a
  refine ⟨RenamingMemFinsetImageTheory.equivPerm_17 I e, RenamingMemFinsetImageTheory.renamingEquivPerm_3 e, fun ω => ?_⟩
  have h₁ : coordinatePartition I (RenamingMemFinsetImageTheory.equivPerm_17 I e ω) (extendByZero I (e (RenamingMemFinsetImageTheory.restrictImpl I ω))) :=
    RenamingMemFinsetImageTheory.valuationBoundIffRestrict.2 (by rw [RenamingMemFinsetImageTheory.restrictIdentity_3, RenamingMemFinsetImageTheory.restrictEqA])
  exact (hf' h₁).trans ((he _).trans (hf (RenamingMemFinsetImageTheory.valuationBoundRestrict ω)))
theorem renamingEqValuationBound (σ : Equiv.Perm N) (hσ : ∀ n, CoordinateAlphabet.size (σ n) = CoordinateAlphabet.size n)
    (S : Finset N) (hS : ∀ n ∉ S, σ n = n) : ∃ g, Renaming g S ∧ (∀ ω n, (g ω (σ n) : ℕ) = ω n) ∧
      ∀ I : Finset N, (coordinatePartition I).move g = coordinatePartition (I.image σ) ∧ (outsidePartition I).move g = outsidePartition (I.image σ) :=
  ⟨RenamingMemFinsetImageTheory.equivPerm_9 σ hσ, RenamingMemFinsetImageTheory.renamingEquivPerm hσ hS, RenamingMemFinsetImageTheory.equivPermIdentity_2 hσ,
    fun I => ⟨RenamingMemFinsetImageTheory.valuationBoundIdentity_7 hσ I, RenamingMemFinsetImageTheory.moveEqImage hσ I⟩⟩
end General

theorem transStab (Z : SamplePartition MixedAlphabetIndex) {g h : renamingGroup MixedAlphabetIndex} (hg : ∀ ω, Z (g.1 ω) ω) (hh : ∀ ω, Z (h.1 ω) ω) (ω) :
    Z ((g * h).1 ω) ω := Z.trans (hg (h.1 ω)) (hh ω)
theorem stabInProof_3 (Z : SamplePartition MixedAlphabetIndex) {g : renamingGroup MixedAlphabetIndex} (hg : ∀ ω, Z (g.1 ω) ω) (ω) : Z ((g⁻¹).1 ω) ω := by
  have k := hg (g.1.symm ω)
  rw [Equiv.apply_symm_apply] at k
  exact Z.symm k
def adjoinLeSubmodule (Z : SamplePartition MixedAlphabetIndex) : Subgroup (renamingGroup MixedAlphabetIndex) where
  carrier := {g | ∀ ω, Z (g.1 ω) ω}
  mul_mem' := fun hg hh => transStab Z hg hh
  one_mem' := fun _ => Z.refl' _
  inv_mem' := fun hg => stabInProof_3 Z hg

theorem nIdentity_4 (J A : Finset MixedAlphabetIndex) : ∃ σ : Equiv.Perm MixedAlphabetIndex, (∀ n, (σ n).1 = n.1) ∧ σ * σ = 1 ∧
    Disjoint (J.image σ) (A ∪ J) ∧ ∀ n, n ∉ J ∪ J.image σ → σ n = n := RenamingMemFinsetImageTheory.nIdentity_4 J A

def MixedAlphabetIndex.supIdentity (c : ℕ) (n : MixedAlphabetIndex) : MixedAlphabetIndex := (n.1, Nat.pair c n.2)
theorem MixedAlphabetIndex.supIdentityIff {c c' : ℕ} {n n' : MixedAlphabetIndex} (h : MixedAlphabetIndex.supIdentity c n = MixedAlphabetIndex.supIdentity c' n') : c = c' ∧ n = n' := by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  exact ⟨(Nat.pair_eq_pair.1 h₂).1, Prod.ext h₁ (Nat.pair_eq_pair.1 h₂).2⟩
def MixedAlphabetIndex.finrankBound (c : ℕ) (ω : SampleSpace MixedAlphabetIndex) : SampleSpace MixedAlphabetIndex := fun n => ω (MixedAlphabetIndex.supIdentity c n)
def MixedAlphabetIndex.elimInr_42 (c : ℕ) : SamplePartition MixedAlphabetIndex := Setoid.ker fun (ω : SampleSpace MixedAlphabetIndex) (n : {n // ∀ m, MixedAlphabetIndex.supIdentity c m ≠ n}) => ω n
def PartitionPath.mvPolynomialIffAeval_2 (c : ℕ) (x : PartitionPath MixedAlphabetIndex) : PartitionPath MixedAlphabetIndex := fun t =>
  if t ≤ 0 then Setoid.comap (MixedAlphabetIndex.finrankBound c) (x t) ⊓ MixedAlphabetIndex.elimInr_42 c else Setoid.comap (MixedAlphabetIndex.finrankBound c) (x t)

private theorem setoidEqImage (c : ℕ) (I : Finset MixedAlphabetIndex) :
    Setoid.comap (MixedAlphabetIndex.finrankBound c) (outsidePartition I) ⊓ MixedAlphabetIndex.elimInr_42 c = outsidePartition (I.image (MixedAlphabetIndex.supIdentity c)) := by
  ext a b
  refine ⟨fun ⟨h₁, h₂⟩ => ElimCondition.iffElimCondition.2 fun m hm => ?_, fun h => ⟨ElimCondition.iffElimCondition.2 fun n hn => ?_, ?_⟩⟩
  · rcases em (∃ n, MixedAlphabetIndex.supIdentity c n = m) with ⟨n, rfl⟩ | hc
    · exact ElimCondition.iffElimCondition.1 h₁ n fun hn => hm (Finset.mem_image_of_mem _ hn)
    · exact congrFun h₂ ⟨m, fun n e => hc ⟨n, e⟩⟩
  · refine ElimCondition.iffElimCondition.1 h _ fun hm => ?_
    obtain ⟨_, hn', e⟩ := Finset.mem_image.1 hm
    exact hn ((MixedAlphabetIndex.supIdentityIff e).2 ▸ hn')
  · exact funext fun m => ElimCondition.iffElimCondition.1 h m.1 fun hm => by
      obtain ⟨n, -, e⟩ := Finset.mem_image.1 hm
      exact m.2 n e

theorem moveIdentity_5 (c : ℕ) (I : Finset MixedAlphabetIndex) : ∃ g : renamingGroup MixedAlphabetIndex,
    (coordinatePartition I).move g.1 = coordinatePartition (I.image (MixedAlphabetIndex.supIdentity c)) ∧ (outsidePartition I).move g.1 = outsidePartition (I.image (MixedAlphabetIndex.supIdentity c)) ∧
      ∀ x : PartitionPath MixedAlphabetIndex, x.IsFiltrationOn I → x.mvPolynomialIffAeval_2 c = x.move g.1 := by
  obtain ⟨σ, S, hPowIdentity_12, hyyInProof, ballInProof_13⟩ := RenamingMemFinsetImageTheory.nIdentity_7 I (MixedAlphabetIndex.supIdentity c)
    (fun a _ b _ e => (MixedAlphabetIndex.supIdentityIff e).2) fun _ _ => rfl
  have hσ : ∀ n, CoordinateAlphabet.size (σ n) = CoordinateAlphabet.size n := fun n => by
    show (σ n).1 + 2 = n.1 + 2
    rw [hPowIdentity_12]
  obtain ⟨g, hg, finiteIndexInProof_21, hgIImpl⟩ := renamingEqValuationBound σ hσ S ballInProof_13
  have himImpl : I.image σ = I.image (MixedAlphabetIndex.supIdentity c) := Finset.image_congr fun n hn => hyyInProof n hn
  obtain ⟨sinInProof_4, hoff⟩ := hgIImpl I
  rw [himImpl] at sinInProof_4 hoff
  have key : ∀ a, coordinatePartition I (g.symm a) (MixedAlphabetIndex.finrankBound c a) := fun a => ElimCondition.valuationBoundIff.2 fun n hn => Fin.ext <| by
    have k := finiteIndexInProof_21 (g.symm a) n
    rw [Equiv.apply_symm_apply, hyyInProof n hn] at k
    exact k.symm
  have hSetoidEqMove : ∀ R : SamplePartition MixedAlphabetIndex, R.IsSupportedOn I → Setoid.comap (MixedAlphabetIndex.finrankBound c) R = R.move g := fun R hR =>
    Setoid.ext fun a b => (RenamingMemFinsetImageTheory.subringIff_2 hR (key a) (key b)).symm
  refine ⟨⟨g, S, hg⟩, sinInProof_4, hoff, fun x hx => funext fun t => ?_⟩
  show (if t ≤ 0 then _ else _) = SamplePartition.move g (x t)
  split_ifs with ht
  · have hR : (x.restrict I t).IsSupportedOn I := show coordinatePartition I ≤ x t ⊔ coordinatePartition I from le_sup_right
    have hc : ∀ A B : SamplePartition MixedAlphabetIndex, Setoid.comap (MixedAlphabetIndex.finrankBound c) (A ⊓ B) =
        Setoid.comap (MixedAlphabetIndex.finrankBound c) A ⊓ Setoid.comap (MixedAlphabetIndex.finrankBound c) B := fun _ _ => Setoid.ext fun _ _ => Iff.rfl
    rw [hx.neg t ht, SamplePartition.moveIdentity_7, hoff, hc, inf_assoc, setoidEqImage, hSetoidEqMove _ hR]
  · exact hSetoidEqMove _ (hx.pos t (lt_of_not_ge ht))
end ArithmeticProofFramework
