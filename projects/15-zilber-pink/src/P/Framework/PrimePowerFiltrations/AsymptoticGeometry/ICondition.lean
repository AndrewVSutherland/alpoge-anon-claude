module

public import P.GaloisReductionEstimates.UniformModularVariables.FoundationsLemmas
@[expose] public section
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.ILeSqrtOfSqLeTheory
variable {Γ Δ : Type}
theorem valuationBoundIff {I : Finset MixedAlphabetIndex} {ω ω' : MixedSampleSpace} : coordinatePartition I ω ω' ↔ ∀ n ∈ I, ω n = ω' n := by
  rw [coordinatePartition, Setoid.ker_def, funext_iff, Subtype.forall]
theorem iffElimCondition {I : Finset MixedAlphabetIndex} {ω ω' : MixedSampleSpace} : outsidePartition I ω ω' ↔ ∀ n ∉ I, ω n = ω' n := by
  rw [outsidePartition, Setoid.ker_def, funext_iff, Subtype.forall]
theorem iffRenaming {g : Equiv.Perm MixedSampleSpace} {I : Finset MixedAlphabetIndex} : Renaming g I ↔
    (∀ ω, ∀ n ∉ I, g ω n = ω n) ∧ ∀ ω ω', (∀ n ∈ I, ω n = ω' n) → ∀ n ∈ I, g ω n = g ω' n := by
  simp only [Renaming, iffElimCondition, valuationBoundIff]
theorem locIdentity_4 (g h : mixedRenamingGroup) (Z : MixedSampleSpace → Γ) : moveVar (g * h) Z = moveVar g (moveVar h Z) := rfl
theorem locEqZ_2 (Z : MixedSampleSpace → Γ) : moveVar 1 Z = Z := rfl
theorem eIdentity (g : mixedRenamingGroup) (Z : MixedSampleSpace → Γ) : moveVar g⁻¹ (moveVar g Z) = Z :=
  funext fun _ => by simp [moveVar, Equiv.Perm.inv_def]
theorem locIdentity_12 (g : mixedRenamingGroup) (Z : MixedSampleSpace → Γ) (Z' : MixedSampleSpace → Δ) :
    moveVar g (pairVariables Z Z') = pairVariables (moveVar g Z) (moveVar g Z') := rfl
theorem locEqZ {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (hZImpl : IsDeterminedBy Z Z') {g : mixedRenamingGroup}
    (hg : moveVar g Z' = Z') : moveVar g Z = Z := funext fun _ => hZImpl _ _ (congrFun hg _)
theorem submoduleSize_2 {Z : MixedSampleSpace → Γ} {I : Finset MixedAlphabetIndex} (hZImpl : DependsOn Z (I : Set MixedAlphabetIndex)) :
    IsDeterminedBy Z (submoduleSize I) := fun _ _ hω => hZImpl fun n hn => congrFun hω ⟨n, hn⟩
theorem dependsOnSubmoduleSize (I : Finset MixedAlphabetIndex) : DependsOn (submoduleSize I) (I : Set MixedAlphabetIndex) :=
  fun _ _ h => funext fun n => h n n.2
theorem dependsOnInProof_6 {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (hZImpl : IsDeterminedBy Z Z') {I : Set MixedAlphabetIndex}
    (h : DependsOn Z' I) : DependsOn Z I := fun _ _ hω => hZImpl _ _ (h hω)
theorem dependsOnInProof {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} {I I' : Finset MixedAlphabetIndex}
    (h : DependsOn Z (I : Set MixedAlphabetIndex)) (h' : DependsOn Z' (I' : Set MixedAlphabetIndex)) :
    DependsOn (pairVariables Z Z') ((I ∪ I' : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) :=
  fun _ _ hω => Prod.ext (h fun n hn => hω n (by simp [hn])) (h' fun n hn => hω n (by simp [hn]))
theorem mulIdentity_242 {g h : mixedRenamingGroup} {I I' : Finset MixedAlphabetIndex} (hg : Renaming g.1 I)
    (hh : Renaming h.1 I') (hd : Disjoint I I') : g * h = h * g := by
  rw [iffRenaming] at hg hh
  refine Subtype.ext (Equiv.ext fun ω => funext fun n => ?_)
  simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply]
  by_cases hn : n ∈ I
  · rw [hh.1 _ n (Finset.disjoint_left.1 hd hn)]
    exact hg.2 _ _ (fun m hm => hh.1 ω m (Finset.disjoint_left.1 hd hm)) n hn
  by_cases hn' : n ∈ I'
  · rw [hg.1 _ n hn]
    exact hh.2 _ _ (fun m hm => (hg.1 ω m (Finset.disjoint_right.1 hd hm)).symm) n hn'
  rw [hg.1 _ n hn, hh.1 _ n hn', hh.1 _ n hn', hg.1 _ n hn]
def ICondition (Y Y' : SamplePartition MixedAlphabetIndex) (g : mixedRenamingGroup) : Prop :=
  (∀ ω, Y (g.1 ω) ω) ∧ ∀ ω ω', Y' ω ω' → Y' (g.1 ω) (g.1 ω')
theorem valuationBoundIffRenaming {I : Finset MixedAlphabetIndex} {g : mixedRenamingGroup} :
    ICondition (coordinatePartition I) (outsidePartition I) g ↔ ∃ I', Renaming g.1 I' ∧ Disjoint I I' := by
  simp only [ICondition, valuationBoundIff, iffElimCondition]
  refine ⟨fun ⟨hfix, hoff⟩ => ?_, fun ⟨I', hg, hI⟩ => ?_⟩
  · obtain ⟨J, hJImpl⟩ := g.2; rw [iffRenaming] at hJImpl
    refine ⟨J \ I, iffRenaming.2 ⟨fun ω n hn => ?_, fun ω ω' h n hn => ?_⟩, Finset.disjoint_sdiff⟩
    · by_cases hnI : n ∈ I
      exacts [hfix ω n hnI, hJImpl.1 ω n fun realInProof_56 => hn (Finset.mem_sdiff.2 ⟨realInProof_56, hnI⟩)]
    obtain ⟨realInProof_56, hnI⟩ := Finset.mem_sdiff.1 hn
    let ν : MixedSampleSpace := fun m => if m ∈ I then ω m else ω' m
    rw [← hJImpl.2 ν ω (fun m hm => ?_) n realInProof_56]
    · exact hoff ν ω' (fun m hm => by simp [ν, hm]) n hnI
    simp only [ν]; split_ifs with hmI
    exacts [rfl, (h m (Finset.mem_sdiff.2 ⟨hm, hmI⟩)).symm]
  rw [iffRenaming] at hg
  refine ⟨fun ω n hn => hg.1 ω n (Finset.disjoint_left.1 hI hn), fun ω ω' h n hn => ?_⟩
  by_cases hn' : n ∈ I'
  · exact hg.2 ω ω' (fun m hm => h m (Finset.disjoint_right.1 hI hm)) n hn'
  simpa [hg.1 ω n hn', hg.1 ω' n hn'] using h n hn
private theorem moveIff_2 {Y : SamplePartition MixedAlphabetIndex} {k : Equiv.Perm MixedSampleSpace} {a b : MixedSampleSpace} :
    Y.move k a b ↔ Y (k.symm a) (k.symm b) := Iff.rfl
theorem moveIffMul {Y Y' : SamplePartition MixedAlphabetIndex} (k g : mixedRenamingGroup) :
    ICondition (Y.move k.1) (Y'.move k.1) g ↔ ICondition Y Y' (k⁻¹ * g * k) := by
  simp only [ICondition, moveIff_2, Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.mul_apply]
  exact ⟨fun ⟨h1, h2⟩ => ⟨fun ω => by simpa using h1 (k.1 ω), fun ω ω' h => by
      simpa using h2 (k.1 ω) (k.1 ω') (by simpa using h)⟩,
    fun ⟨h1, h2⟩ => ⟨fun ω => by simpa using h1 (k.1⁻¹ ω), fun ω ω' h => by simpa using h2 _ _ h⟩⟩
theorem renamingI {σ g : mixedRenamingGroup} {τ : ℕ → Equiv.Perm ℕ} (hσ : σ.1 = equivPerm_7 τ) {I' I'' : Finset MixedAlphabetIndex}
    (hI : ∀ n, n ∈ I'' ↔ equivPerm_4 τ n ∈ I') (hg : Renaming g.1 I') :
    Renaming (σ⁻¹ * g * σ).1 I'' := by
  rw [iffRenaming] at hg ⊢
  have hc : ∀ (ω : MixedSampleSpace) n, (σ⁻¹ * g * σ).1 ω n = g.1 (equivPerm_7 τ ω) (equivPerm_4 τ n) := fun ω n => by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.mul_apply, hσ]; rfl
  have hb : ∀ (ω : MixedSampleSpace) n, equivPerm_7 τ ω (equivPerm_4 τ n) = ω n := fun ω n =>
    show ω (n.1, (τ n.1).symm (τ n.1 n.2)) = ω n by rw [Equiv.symm_apply_apply]; rfl
  refine ⟨fun ω n hn => by rw [hc, hg.1 _ _ fun h' => hn ((hI n).2 h'), hb], fun ω ω' h n hn => ?_⟩
  rw [hc, hc]; refine hg.2 _ _ (fun m hm => ?_) _ ((hI n).1 hn)
  obtain ⟨m₀, rfl⟩ : ∃ m₀, equivPerm_4 τ m₀ = m :=
    ⟨(m.1, (τ m.1).symm m.2), Prod.ext rfl (Equiv.apply_symm_apply _ _)⟩
  rw [hb, hb]; exact h m₀ ((hI m₀).2 hm)
theorem existsIRenaming {σ g : mixedRenamingGroup} {J J' : Finset MixedAlphabetIndex} (hσ : EquivPermCondition σ J J') {I' : Finset MixedAlphabetIndex}
    (hg : Renaming g.1 I') :
    ∃ I'', Renaming (σ⁻¹ * g * σ).1 I'' ∧ (Disjoint I' J' → Disjoint I'' J) ∧
      ∀ A, Disjoint A (J ∪ J') → Disjoint A I' → Disjoint A I'' := by
  obtain ⟨τ, hστ, hinv, hJImpl, hfix⟩ := hσ
  have hI : ∀ n, n ∈ I'.image (equivPerm_4 τ) ↔ equivPerm_4 τ n ∈ I' := fun n =>
    ⟨fun hn => by obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn; rwa [hinv],
      fun hn => Finset.mem_image.2 ⟨_, hn, hinv n⟩⟩
  refine ⟨_, renamingI hστ hI hg, fun hd => Finset.disjoint_left.2 fun n hn realInProof_56 =>
      Finset.disjoint_left.1 hd ((hI n).1 hn) (hJImpl ▸ Finset.mem_image_of_mem _ realInProof_56),
    fun A hA hAI => Finset.disjoint_left.2 fun n hnA hn => ?_⟩
  obtain ⟨h1, h2⟩ := Finset.notMem_union.1 (Finset.disjoint_left.1 hA hnA)
  exact Finset.disjoint_left.1 hAI hnA (by simpa [hfix n h1 h2] using (hI n).1 hn)
end ArithmeticProofFramework.ResidueGeometry.ILeSqrtOfSqLeTheory
