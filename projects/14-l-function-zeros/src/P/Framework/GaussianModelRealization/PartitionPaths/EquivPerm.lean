module
public import P.Framework.GaussianModelRealization.PartitionPaths.ElimInr

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.RenamingMemFinsetImageTheory
open ElimCondition
set_option linter.unusedSectionVars false

section Swap
variable {α : Type} [DecidableEq α] [Nonempty α] {J : Finset α} {f : α → α}

def imageInvFunOn (J : Finset α) (f : α → α) (n : α) : α :=
  if n ∈ J then f n else if n ∈ J.image f then Function.invFunOn f J n else n

theorem pairIdentity_6 {n : α} (hn : n ∈ J) : imageInvFunOn J f n = f n := by
  simp only [imageInvFunOn, hn, ↓reduceIte]

theorem nIdentity_30 {n : α} (hn : n ∉ J ∪ J.image f) : imageInvFunOn J f n = n := by
  simp_all [imageInvFunOn]

theorem nIdentity_36 (hf : Set.InjOn f J) (hd : Disjoint (J.image f) J) {n : α} (hn : n ∈ J) :
    imageInvFunOn J f (f n) = n := by
  have himImpl := Finset.mem_image_of_mem f hn
  simp only [imageInvFunOn, Finset.disjoint_left.1 hd himImpl, himImpl, ↓reduceIte]
  exact hf.leftInvOn_invFunOn hn

theorem involutiveInProof (hf : Set.InjOn f J) (hd : Disjoint (J.image f) J) :
    Function.Involutive (imageInvFunOn J f) := by
  intro n
  by_cases h₁ : n ∈ J
  · rw [pairIdentity_6 h₁, nIdentity_36 hf hd h₁]
  by_cases h₂ : n ∈ J.image f
  · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 h₂
    rw [nIdentity_36 hf hd hm, pairIdentity_6 hm]
  simp [nIdentity_30, h₁, h₂]

theorem labelEqImage {β : Type} (label : α → β) (hf : Set.InjOn f J) (hd : Disjoint (J.image f) J)
    (hl : ∀ n ∈ J, label (f n) = label n) : ∃ σ : Equiv.Perm α, (∀ n, label (σ n) = label n) ∧ σ * σ = 1 ∧
      (∀ n ∈ J, σ n = f n) ∧ ∀ n ∉ J ∪ J.image f, σ n = n := by
  have hi := involutiveInProof hf hd
  refine ⟨hi.toPerm _, fun n => ?_, Equiv.ext fun n => hi n, fun n hn => pairIdentity_6 hn,
    fun n hn => nIdentity_30 hn⟩
  show label (imageInvFunOn J f n) = label n
  by_cases h₁ : n ∈ J
  · rw [pairIdentity_6 h₁, hl n h₁]
  by_cases h₂ : n ∈ J.image f
  · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 h₂
    rw [nIdentity_36 hf hd hm, hl m hm]
  simp [nIdentity_30, h₁, h₂]

end Swap

section Action
variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {σ : Equiv.Perm N}

theorem sizeIdentity_7 (hσ : ∀ n, CoordinateAlphabet.size (σ n) = CoordinateAlphabet.size n) (n : N) :
    CoordinateAlphabet.size (σ.symm n) = CoordinateAlphabet.size n :=
  (hσ (σ.symm n)).symm.trans (congrArg CoordinateAlphabet.size (σ.apply_symm_apply n))

theorem labelEq (ω : SampleSpace N) {m n : N} (h : m = n) : (ω m : ℕ) = ω n := by subst h; rfl

def equivPerm_9 (σ : Equiv.Perm N) (hσ : ∀ n, CoordinateAlphabet.size (σ n) = CoordinateAlphabet.size n) : Equiv.Perm (SampleSpace N) where
  toFun ω n := (ω (σ.symm n)).cast (sizeIdentity_7 hσ n)
  invFun ω n := (ω (σ n)).cast (hσ n)
  left_inv ω := funext fun n => Fin.ext (labelEq ω (σ.symm_apply_apply n))
  right_inv ω := funext fun n => Fin.ext (labelEq ω (σ.apply_symm_apply n))

variable (hσ : ∀ n, CoordinateAlphabet.size (σ n) = CoordinateAlphabet.size n)

theorem equivPermIdentity_2 (ω : SampleSpace N) (n : N) : (equivPerm_9 σ hσ ω (σ n) : ℕ) = ω n :=
  labelEq ω (σ.symm_apply_apply n)

theorem equivPermIff_4 {a b : SampleSpace N} {n : N} :
    (equivPerm_9 σ hσ).symm a n = (equivPerm_9 σ hσ).symm b n ↔ a (σ n) = b (σ n) := by
  simp only [Fin.ext_iff]; rfl

theorem renamingEquivPerm {S : Finset N} (hS : ∀ n ∉ S, σ n = n) : Renaming (equivPerm_9 σ hσ) S := by
  refine ⟨fun ω => iffElimCondition.2 fun n hn => Fin.ext (show (ω (σ.symm n) : ℕ) = ω n from
    labelEq ω (σ.symm_apply_eq.2 (hS n hn).symm)), fun ω ω' e => valuationBoundIff.2 fun n hn => ?_⟩
  have hm : σ.symm n ∈ S := by_contra fun h => h ((by simpa using hS _ h : n = σ.symm n) ▸ hn)
  exact Fin.ext (show (ω (σ.symm n) : ℕ) = ω' (σ.symm n) by rw [valuationBoundIff.1 e _ hm])

theorem valuationBoundIdentity_7 (I : Finset N) : (coordinatePartition I).move (equivPerm_9 σ hσ) = coordinatePartition (I.image σ) := by
  ext a b
  rw [elimInrIff, valuationBoundIff, valuationBoundIff, Finset.forall_mem_image]
  simp only [equivPermIff_4 hσ]

theorem moveEqImage (I : Finset N) : (outsidePartition I).move (equivPerm_9 σ hσ) = outsidePartition (I.image σ) := by
  ext a b
  rw [elimInrIff, iffElimCondition, iffElimCondition]
  simp only [equivPermIff_4 hσ, ← σ.forall_congr_right (q := fun m => m ∉ I.image σ → a m = b m),
    σ.injective.mem_finset_image]

end Action

instance : Nonempty MixedAlphabetIndex := inferInstanceAs (Nonempty (ℕ × ℕ))

theorem nIdentity_4 (J A : Finset MixedAlphabetIndex) : ∃ σ : Equiv.Perm MixedAlphabetIndex, (∀ n, (σ n).1 = n.1) ∧ σ * σ = 1 ∧
    Disjoint (J.image σ) (A ∪ J) ∧ ∀ n, n ∉ J ∪ J.image σ → σ n = n := by
  obtain ⟨S, hS⟩ : ∃ S : ℕ, ∀ y ∈ A ∪ J, (y : ℕ × ℕ).2 ≤ S :=
    ⟨_, fun y hy => Finset.le_sup (f := fun n : MixedAlphabetIndex => (n : ℕ × ℕ).2) hy⟩
  let f : MixedAlphabetIndex → MixedAlphabetIndex := fun n => ((n : ℕ × ℕ).1, (n : ℕ × ℕ).2 + S + 1)
  have hd : Disjoint (J.image f) (A ∪ J) := Finset.disjoint_left.2 fun z hz hBBound_8 => by
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hz
    simpa [f] using hS _ hBBound_8
  obtain ⟨σ, hl, rangeConsConsEmpty, hJImpl, hout⟩ := labelEqImage (fun n : MixedAlphabetIndex => (n : ℕ × ℕ).1)
    fun x _ y _ h => by
      have := Prod.ext_iff.1 h
      exact Prod.ext this.1 (by simp only [f] at this; omega)
    (hd.mono_right Finset.subset_union_right) fun _ _ => rfl
  have himgImpl : J.image σ = J.image f := Finset.image_congr fun n hn => hJImpl n hn
  exact ⟨σ, hl, rangeConsConsEmpty, himgImpl ▸ hd, himgImpl ▸ hout⟩

theorem nIdentity_7 (I : Finset MixedAlphabetIndex) (f : MixedAlphabetIndex → MixedAlphabetIndex) (hf : Set.InjOn f I)
    (hl : ∀ n ∈ I, (f n).1 = n.1) : ∃ (σ : Equiv.Perm MixedAlphabetIndex) (S : Finset MixedAlphabetIndex), (∀ n, (σ n).1 = n.1) ∧
      (∀ n ∈ I, σ n = f n) ∧ ∀ n ∉ S, σ n = n := by
  obtain ⟨τ, inlInProof_60, hdiagInProof, valuationInProof_91, hMapOneIdentity⟩ := nIdentity_4 I (I ∪ I.image f)
  have hτ : ∀ n, τ (τ n) = n := DFunLike.congr_fun hdiagInProof
  have hg : Set.InjOn (fun n => f (τ n)) (I.image τ) := by
    simp only [Finset.coe_image, Set.InjOn, Set.forall_mem_image, hτ]
    exact fun a ha b hb h => congrArg τ (hf ha hb h)
  have himImpl : (I.image τ).image (fun n => f (τ n)) = I.image f := by
    simp [Finset.image_image, Function.comp_def, hτ]
  have hgd := himImpl ▸ (valuationInProof_91.mono_right (Finset.subset_union_right.trans Finset.subset_union_left)).symm
  have hgl : ∀ n ∈ I.image τ, (f (τ n)).1 = n.1 := by
    simpa [Finset.forall_mem_image, hτ, inlInProof_60] using hl
  obtain ⟨ρ, hPowEqPowLePowOfLeOne, -, hAckBoundEqMulLeOfLeOneLeft, hSubIdentity_8⟩ := labelEqImage (fun n : MixedAlphabetIndex => (n : ℕ × ℕ).1) hg hgd hgl
  refine ⟨ρ * τ, I ∪ I.image τ ∪ I.image f, fun n => (hPowEqPowLePowOfLeOne (τ n)).trans (inlInProof_60 n), fun n hn => ?_,
    fun n hn => ?_⟩
  · simp [hAckBoundEqMulLeOfLeOneLeft _ (Finset.mem_image_of_mem τ hn), hτ]
  simp only [Finset.mem_union, not_or] at hn
  rw [Equiv.Perm.mul_apply, hMapOneIdentity n (by simp [hn]), hSubIdentity_8 n (by simp [himImpl, hn])]

end ArithmeticProofFramework.RenamingMemFinsetImageTheory
