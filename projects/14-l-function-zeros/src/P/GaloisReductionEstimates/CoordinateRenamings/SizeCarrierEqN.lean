module
public import P.Framework.GaussianModelRealization.PartitionPaths.RenamingGroup
public import P.Framework.GaussianModelRealization.PartitionPaths.EquivPerm
public import P.Framework.GaussianModelRealization.PartitionPaths.Restrict
public import P.Framework.GaussianModelRealization.PartitionPaths.BlockCopies
public import P.Framework.SubmoduleSystems.MeasuredSystems.SystemsOfSubmodules

@[expose] public section

noncomputable section

namespace ArtinLSeries.PlaceApproximation.ComapRelInfIffAndTheory

open ArithmeticProofFramework

universe u

section RedData

theorem valuationBoundIff {I : Finset MixedAlphabetIndex} {a b : SampleSpace MixedAlphabetIndex} : coordinatePartition I a b ↔ ∀ n ∈ I, a n = b n := by
  unfold coordinatePartition
  rw [Setoid.ker_def]
  exact ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

theorem iffElimCondition {I : Finset MixedAlphabetIndex} {a b : SampleSpace MixedAlphabetIndex} : outsidePartition I a b ↔ ∀ n ∉ I, a n = b n := by
  unfold outsidePartition
  rw [Setoid.ker_def]
  exact ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

variable {σ : Equiv.Perm MixedAlphabetIndex} {s : Equiv.Perm (SampleSpace MixedAlphabetIndex)}

theorem equivApplySymmApplyEq (hs : ∀ (ω : SampleSpace MixedAlphabetIndex) (n : MixedAlphabetIndex), (s ω (σ n) : ℕ) = ω n) (ω : SampleSpace MixedAlphabetIndex) (n : MixedAlphabetIndex) :
    (s.symm ω n : ℕ) = ω (σ n) := by
  have := hs (s.symm ω) n
  rw [Equiv.apply_symm_apply] at this
  exact this.symm

theorem morGtIdentity_4 (hs : ∀ (ω : SampleSpace MixedAlphabetIndex) (n : MixedAlphabetIndex), (s ω (σ n) : ℕ) = ω n) (ω : SampleSpace MixedAlphabetIndex) (m : MixedAlphabetIndex) :
    (s ω m : ℕ) = ω (σ.symm m) :=
  (RenamingMemFinsetImageTheory.labelEq (s ω) (σ.apply_symm_apply m)).symm.trans (hs ω (σ.symm m))

theorem moveIdentity_27 {I : Finset MixedAlphabetIndex} {x : PartitionPath MixedAlphabetIndex} (hx : x.IsFiltrationOn I)
    (hs : ∀ (ω : SampleSpace MixedAlphabetIndex) (n : MixedAlphabetIndex), (s ω (σ n) : ℕ) = ω n) (hσ : ∀ n ∈ I, σ n = MixedAlphabetIndex.supIdentity 0 n) :
    x.mvPolynomialIffAeval_2 0 = x.move s := by
  have sinInProof_4 : ∀ ω : SampleSpace MixedAlphabetIndex, coordinatePartition I (s.symm ω) (MixedAlphabetIndex.finrankBound 0 ω) := fun ω =>
    valuationBoundIff.2 fun n hn => Fin.ext ((equivApplySymmApplyEq hs ω n).trans (RenamingMemFinsetImageTheory.labelEq ω (hσ n hn)))
  have hoff : ∀ ω ω' : SampleSpace MixedAlphabetIndex,
      outsidePartition I (s.symm ω) (s.symm ω') ↔ ∀ m ∉ I.image (MixedAlphabetIndex.supIdentity 0), ω m = ω' m := by
    intro ω ω'
    rw [iffElimCondition]
    constructor
    · intro h m hm
      have hn : σ.symm m ∉ I := fun hn =>
        hm (Finset.mem_image.2 ⟨_, hn, by rw [← hσ _ hn, σ.apply_symm_apply]⟩)
      have e := congrArg Fin.val (h _ hn)
      rw [equivApplySymmApplyEq hs, equivApplySymmApplyEq hs] at e
      exact Fin.ext ((RenamingMemFinsetImageTheory.labelEq ω (σ.apply_symm_apply m)).symm.trans
        (e.trans (RenamingMemFinsetImageTheory.labelEq ω' (σ.apply_symm_apply m))))
    · intro h n hn
      have hm : σ n ∉ I.image (MixedAlphabetIndex.supIdentity 0) := by
        intro hm
        obtain ⟨k, hk, castHomIdentity⟩ := Finset.mem_image.1 hm
        rw [← hσ k hk] at castHomIdentity
        obtain rfl := σ.injective castHomIdentity
        exact hn hk
      exact Fin.ext ((equivApplySymmApplyEq hs ω n).trans ((congrArg Fin.val (h _ hm)).trans (equivApplySymmApplyEq hs ω' n).symm))
  have hElimIdentity_3 : ∀ ω ω' : SampleSpace MixedAlphabetIndex, (outsidePartition I (MixedAlphabetIndex.finrankBound 0 ω) (MixedAlphabetIndex.finrankBound 0 ω') ∧ MixedAlphabetIndex.elimInr_42 0 ω ω') ↔
      ∀ m ∉ I.image (MixedAlphabetIndex.supIdentity 0), ω m = ω' m := by
    intro ω ω'
    rw [iffElimCondition]
    unfold MixedAlphabetIndex.elimInr_42
    rw [Setoid.ker_def]
    constructor
    · rintro ⟨h, h'⟩ m hm
      by_cases hc : ∃ k, MixedAlphabetIndex.supIdentity 0 k = m
      · obtain ⟨k, rfl⟩ := hc
        exact h k fun hk => hm (Finset.mem_image_of_mem _ hk)
      · push_neg at hc
        exact congrFun h' ⟨m, hc⟩
    · intro h
      refine ⟨fun n hn => h _ fun hm => hn ?_, funext fun m => h _ fun hm => ?_⟩
      · obtain ⟨k, hk, castHomIdentity⟩ := Finset.mem_image.1 hm
        rw [(MixedAlphabetIndex.supIdentityIff castHomIdentity).2] at hk
        exact hk
      · obtain ⟨k, -, castHomIdentity⟩ := Finset.mem_image.1 hm
        exact m.2 k castHomIdentity
  funext t
  by_cases ht : t ≤ 0
  · have hY : SamplePartition.IsSupportedOn (x.restrict I t) I := by
      show coordinatePartition I ≤ x t ⊔ coordinatePartition I
      exact le_sup_right
    simp only [PartitionPath.mvPolynomialIffAeval_2, PartitionPath.move, if_pos ht]
    rw [hx.neg t ht, show ∀ Y : SamplePartition MixedAlphabetIndex, SamplePartition.move s Y = Setoid.comap s.symm Y from fun _ => rfl]
    refine Setoid.ext fun ω ω' => ?_
    simp only [Setoid.inf_iff_and, Setoid.comap_rel]
    rw [← RenamingMemFinsetImageTheory.subringIff_2 hY (sinInProof_4 ω) (sinInProof_4 ω'), hoff, and_assoc, hElimIdentity_3]
  · have hY : SamplePartition.IsSupportedOn (x t) I := hx.pos t (not_le.1 ht)
    simp only [PartitionPath.mvPolynomialIffAeval_2, PartitionPath.move, if_neg ht]
    rw [show ∀ Y : SamplePartition MixedAlphabetIndex, SamplePartition.move s Y = Setoid.comap s.symm Y from fun _ => rfl]
    refine Setoid.ext fun ω ω' => ?_
    simp only [Setoid.comap_rel]
    exact (RenamingMemFinsetImageTheory.subringIff_2 hY (sinInProof_4 ω) (sinInProof_4 ω')).symm

theorem renamingInProof_4 {I S₀ S₁ : Finset MixedAlphabetIndex} {σ' : Equiv.Perm MixedAlphabetIndex} {s' : Equiv.Perm (SampleSpace MixedAlphabetIndex)}
    (hs : ∀ (ω : SampleSpace MixedAlphabetIndex) (n : MixedAlphabetIndex), (s ω (σ n) : ℕ) = ω n)
    (hs' : ∀ (ω : SampleSpace MixedAlphabetIndex) (n : MixedAlphabetIndex), (s' ω (σ' n) : ℕ) = ω n) (hI : ∀ n ∈ I, σ' n = σ n)
    (hCardIdentity_4 : ∀ n ∉ S₀, σ n = n) (hS₁ : ∀ n ∉ S₁, σ' n = n) : Renaming (s⁻¹ * s') ((S₀ ∪ S₁) \ I) := by
  have hvalImpl : ∀ (ω : SampleSpace MixedAlphabetIndex) (n : MixedAlphabetIndex), (((s⁻¹ * s') ω) n : ℕ) = ω (σ'.symm (σ n)) := fun ω n =>
    (equivApplySymmApplyEq hs (s' ω) n).trans (morGtIdentity_4 hs' ω (σ n))
  have hπ : ∀ n ∉ (S₀ ∪ S₁) \ I, σ'.symm (σ n) = n := by
    intro n hn
    by_cases hnI : n ∈ I
    · rw [← hI n hnI, Equiv.symm_apply_apply]
    · have hn' : n ∉ S₀ ∪ S₁ := fun h => hn (Finset.mem_sdiff.2 ⟨h, hnI⟩)
      rw [hCardIdentity_4 n (fun h => hn' (Finset.mem_union_left _ h)), Equiv.symm_apply_eq,
        hS₁ n (fun h => hn' (Finset.mem_union_right _ h))]
  have hinj : Function.Injective fun n => σ'.symm (σ n) := fun a b h => σ.injective (σ'.symm.injective h)
  refine ⟨fun ω => iffElimCondition.2 fun n hn => Fin.ext ((hvalImpl ω n).trans (RenamingMemFinsetImageTheory.labelEq ω (hπ n hn))),
    fun ω ω' h => valuationBoundIff.2 fun n hn => ?_⟩
  have hJImpl : σ'.symm (σ n) ∈ (S₀ ∪ S₁) \ I := by
    by_contra hc
    have e : σ'.symm (σ n) = n := hinj (hπ _ hc)
    rw [e] at hc
    exact hc hn
  exact Fin.ext ((hvalImpl ω n).trans ((congrArg Fin.val (valuationBoundIff.1 h _ hJImpl)).trans (hvalImpl ω' n).symm))

theorem renamingI {I' : Finset MixedAlphabetIndex} {g : Equiv.Perm (SampleSpace MixedAlphabetIndex)}
    (hs : ∀ (ω : SampleSpace MixedAlphabetIndex) (n : MixedAlphabetIndex), (s ω (σ n) : ℕ) = ω n) (hg : Renaming g I') :
    Renaming (s⁻¹ * g * s) (I'.image σ.symm) := by
  have hvalImpl : ∀ (ω : SampleSpace MixedAlphabetIndex) (n : MixedAlphabetIndex), (((s⁻¹ * g * s) ω) n : ℕ) = g (s ω) (σ n) := fun ω n =>
    equivApplySymmApplyEq hs (g (s ω)) n
  refine ⟨fun ω => iffElimCondition.2 fun n hn => Fin.ext ?_, fun ω ω' h => valuationBoundIff.2 fun n hn => Fin.ext ?_⟩
  · have hOrderOfIdentity : σ n ∉ I' := fun h => hn (Finset.mem_image.2 ⟨σ n, h, σ.symm_apply_apply n⟩)
    rw [hvalImpl, iffElimCondition.1 (hg.1 (s ω)) _ hOrderOfIdentity, hs]
  · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
    have hSDivisibility : coordinatePartition I' (s ω) (s ω') := valuationBoundIff.2 fun k hk => Fin.ext (by
      rw [morGtIdentity_4 hs, morGtIdentity_4 hs]
      exact congrArg Fin.val (valuationBoundIff.1 h _ (Finset.mem_image_of_mem _ hk)))
    rw [hvalImpl, hvalImpl, σ.apply_symm_apply, valuationBoundIff.1 (hg.2 _ _ hSDivisibility) m hm]

end RedData

theorem memRestrictTotalDegree {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {𝒰 𝒱 : Set (M.Sub Unit)} (h : 𝒰 ⊆ 𝒱)
    {ι : Type} [Fintype ι] {S : M.Sub ι} (hS : SubmoduleSystem.GeneratedBy 𝒰 ι S) : SubmoduleSystem.GeneratedBy 𝒱 ι S := by
  induction hS with
  | gen hU => exact SubmoduleSystem.GeneratedBy.gen (h hU)
  | bot ι => exact SubmoduleSystem.GeneratedBy.bot ι
  | inf _ _ hIhy ihBImpl => exact SubmoduleSystem.GeneratedBy.inf hIhy ihBImpl
  | sup _ _ hIhy ihBImpl => exact SubmoduleSystem.GeneratedBy.sup hIhy ihBImpl
  | map t _ ih => exact SubmoduleSystem.GeneratedBy.map t ih
  | comap t _ ih => exact SubmoduleSystem.GeneratedBy.comap t ih

theorem sizeCarrierEqN (I : Finset MixedAlphabetIndex) : ∃ (σ : Equiv.Perm MixedAlphabetIndex) (s : renamingGroup MixedAlphabetIndex) (S : Finset MixedAlphabetIndex),
    (∀ (ω : SampleSpace MixedAlphabetIndex) (n : MixedAlphabetIndex), (s.1 ω (σ n) : ℕ) = ω n) ∧ (∀ n ∈ I, σ n = MixedAlphabetIndex.supIdentity 0 n) ∧
      ∀ n ∉ S, σ n = n := by
  obtain ⟨σ, S, hl, hI, hS⟩ := RenamingMemFinsetImageTheory.nIdentity_7 I (MixedAlphabetIndex.supIdentity 0)
    (fun a _ b _ h => (MixedAlphabetIndex.supIdentityIff h).2) (fun n _ => rfl)
  have hσ : ∀ n, CoordinateAlphabet.size (σ n) = CoordinateAlphabet.size n := fun n => by
    show (σ n).1 + 2 = n.1 + 2
    rw [hl n]
  exact ⟨σ, ⟨RenamingMemFinsetImageTheory.equivPerm_9 σ hσ, (⟨S, RenamingMemFinsetImageTheory.renamingEquivPerm hσ hS⟩ : IsRenaming (RenamingMemFinsetImageTheory.equivPerm_9 σ hσ))⟩, S,
    RenamingMemFinsetImageTheory.equivPermIdentity_2 hσ, hI, hS⟩

end ArtinLSeries.PlaceApproximation.ComapRelInfIffAndTheory
