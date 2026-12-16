module

public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

import P.Framework.GaussianModelRealization.PartitionPaths.ElimInr
import P.Framework.GaussianModelRealization.PartitionPaths.HIDependsOn

@[expose] public section

open MeasureTheory

open scoped BigOperators

noncomputable section

namespace ArithmeticProofFramework.ResidueGeometry

variable {Γ Δ Θ : Type}

theorem conj {Z Z' : MixedSampleSpace → Γ} {I : Finset MixedAlphabetIndex} (h : DependsOn Z (I : Set MixedAlphabetIndex))
    (h' : DependsOn Z' (I : Set MixedAlphabetIndex))
    (hl : SameLaw Z Z') : ∃ g : mixedRenamingGroup, Renaming g.1 I ∧ moveVar g Z = Z' := by
  classical
  obtain ⟨g, hg, hValueEqZero_21⟩ :=
    algebraicNumbersEqConj I Z Z' (dependsOnIffElimInr.1 h) (dependsOnIffElimInr.1 h') fun c => by
    have h := (ExportDependsOnTheory.sizeCarrierIdentity_2 h (· = c)).symm.trans
      ((hl c).trans (ExportDependsOnTheory.sizeCarrierIdentity_2 h' (· = c)))
    rw [ContinuousDifferentiableCondition.degreeOfEqMinpoly, ContinuousDifferentiableCondition.degreeOfEqMinpoly, div_left_inj' (Nat.cast_ne_zero.2 Fintype.card_ne_zero),
      Nat.cast_inj] at h
    exact h
  exact ⟨⟨g, I, hg⟩, hg, funext fun ω => (hValueEqZero_21 _).symm.trans (congrArg Z' (g.apply_symm_apply ω))⟩

theorem conj' {Z Z' : MixedSampleSpace → Γ} (h : Loc Z) (h' : Loc Z') (hl : SameLaw Z Z') :
    ∃ g : mixedRenamingGroup, moveVar g Z = Z' :=
  (ExportDependsOnTheory.existsDependsOn h h').elim fun _ ⟨hI, hI'⟩ =>
    (conj hI hI' hl).imp fun _ => And.right

namespace ExportDependsOnTheory

theorem residualByPowEqDecayLog {Z Y : MixedSampleSpace → Γ} {Z' Y' : MixedSampleSpace → Δ} (h : Loc (pairVariables Z Z')) (h' : Loc (pairVariables Y Y'))
    (hl : SameLaw (pairVariables Z Z') (pairVariables Y Y')) : ∃ g : mixedRenamingGroup, moveVar g Z = Y ∧ moveVar g Z' = Y' :=
  (conj' h h' hl).imp fun _ hg => ⟨funext fun ω => congrArg Prod.fst (congrFun hg ω),
    funext fun ω => congrArg Prod.snd (congrFun hg ω)⟩

open Classical in
theorem subIdentity_182 {X : Type} [Fintype X] (f f' : X → Γ) : ∃ (e : Equiv.Perm X) (A : Set Γ),
    ContinuousDifferentiableCondition.degreeOfEqMinpoly (fun x => f x ≠ f' (e x)) = ContinuousDifferentiableCondition.degreeOfEqMinpoly (fun x => f x ∈ A) - ContinuousDifferentiableCondition.degreeOfEqMinpoly fun x => f' x ∈ A := by
  classical
  obtain ⟨e, -, he⟩ := Finset.exists_min_image (Finset.univ : Finset (Equiv.Perm X))
    (fun e => (Finset.univ.filter fun x => f x ≠ f' (e x)).card) Finset.univ_nonempty
  have key : ∀ x y, f x ≠ f' (e x) → f y ≠ f' (e y) → f' (e x) ≠ f y := by
    intro x y hx hy hxy
    refine (he _ (Finset.mem_univ (e * Equiv.swap x y))).not_gt ((Finset.card_le_card
      (t := (Finset.univ.filter fun x => f x ≠ f' (e x)).erase y) fun z hz => ?_).trans_lt
      (Finset.card_erase_lt_of_mem (by simpa using hy)))
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    rw [Equiv.Perm.mul_apply] at hz
    rcases eq_or_ne z y with rfl | hzy
    · simp [hxy] at hz
    by_cases hzx : z = x
    · exact ⟨hzy, hzx ▸ hx⟩
    · exact ⟨hzy, by rwa [Equiv.swap_apply_of_ne_of_ne hzx hzy] at hz⟩
  refine ⟨e, f '' {x | f x ≠ f' (e x)}, ?_⟩
  rw [← unfoldCardCongrGt e (fun x => f' x ∈ f '' _)]
  simp only [ContinuousDifferentiableCondition.degreeOfEqMinpoly, ← sub_div, Finset.card_filter, Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine congrArg (· / _) (Finset.sum_congr rfl fun x _ => ?_)
  by_cases hx : f x = f' (e x)
  · simp [hx]
  · have hA : f' (e x) ∉ f '' {x | f x ≠ f' (e x)} := fun ⟨y, hy, hyx⟩ => key x y hx hy hyx.symm
    simp [hx, hA]
    exact ⟨x, hx, rfl⟩

end ExportDependsOnTheory

theorem renamingBound {Z Z' : MixedSampleSpace → Γ} {I : Finset MixedAlphabetIndex} (h : DependsOn Z (I : Set MixedAlphabetIndex))
    (h' : DependsOn Z' (I : Set MixedAlphabetIndex)) {ε : ℝ}
    (hl : ∀ A : Set Γ, eventProbability (fun ω => Z ω ∈ A) - eventProbability (fun ω => Z' ω ∈ A) ≤ ε) :
    ∃ g : mixedRenamingGroup, Renaming g.1 I ∧ eventProbability (fun ω => moveVar g Z ω ≠ Z' ω) ≤ ε := by
  obtain ⟨e, A, he⟩ := ExportDependsOnTheory.subIdentity_182
    (fun b : ExportDependsOnTheory.SizeCarrier_2 I => Z (extendByZero I b)) (fun b => Z' (extendByZero I b))
  obtain ⟨g, hg, hgeImpl⟩ := moveIdentity_8 I e
  refine ⟨⟨g, I, hg⟩, hg, ?_⟩
  have adicAbvInProof : ∀ ω, submoduleSize I (g.symm ω) = e.symm (submoduleSize I ω) := fun ω => e.eq_symm_apply.2 <|
    funext fun n => (hgeImpl _ n).symm.trans (congrFun (g.apply_symm_apply ω) ↑n)
  have hpr : (eventProbability fun ω => moveVar ⟨g, I, hg⟩ Z ω ≠ Z' ω) =
      eventProbability fun ω => Z (extendByZero I (e.symm (submoduleSize I ω))) ≠ Z' (extendByZero I (submoduleSize I ω)) :=
    ExportDependsOnTheory.propextSubmoduleEq fun ω => by
      rw [← adicAbvInProof, ExportDependsOnTheory.submoduleSizeIdentity h, ExportDependsOnTheory.submoduleSizeIdentity h']
      exact Iff.rfl
  have hA := hl A
  rw [ExportDependsOnTheory.sizeCarrierIdentity_2 h (· ∈ A), ExportDependsOnTheory.sizeCarrierIdentity_2 h' (· ∈ A), ← he,
    ← ExportDependsOnTheory.unfoldCardCongrGt e.symm] at hA
  simp only [Equiv.apply_symm_apply] at hA
  rwa [hpr, ExportDependsOnTheory.filterIdentityUnivGt (submoduleSize_4 I)
    (fun b => Z (extendByZero I (e.symm b)) ≠ Z' (extendByZero I b))]

theorem locIdentity_5 [Fintype Γ] {E : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (hE : IsUniformLocal E) (h : Indep E Z)
    (e : Δ → Γ ≃ Γ) : ∃ g : mixedRenamingGroup, moveVar g E = (fun ω => e (Z ω) (E ω)) ∧ moveVar g Z = Z :=
  let ⟨hEImpl, hHEZMod⟩ := Indep.mvPolynomialDvdAeval hE h e
  ExportDependsOnTheory.residualByPowEqDecayLog (Loc.evalEqZero h.1 h.2.1) (Loc.evalEqZero hHEZMod.1 hHEZMod.2.1)
    (ExportDependsOnTheory.extIffHE h hHEZMod (ExportDependsOnTheory.bothInProof hE hEImpl) fun _ => rfl)

theorem Renaming.zIdentity_2 {g : mixedRenamingGroup} {I J : Finset MixedAlphabetIndex} (h : Renaming g.1 I) (hd : Disjoint I J)
    {Z : MixedSampleSpace → Γ} (hZImpl : DependsOn Z (J : Set MixedAlphabetIndex)) : moveVar g Z = Z :=
  funext fun ω => hZImpl fun n hn =>
    congrFun (show _ = _ from h.fderivIdentity.1 ω) ⟨n, Finset.disjoint_right.1 hd hn⟩

namespace ExportDependsOnTheory

theorem equivPermIdentity (τ : ℕ → Equiv.Perm ℕ) (ω : MixedSampleSpace) (n : MixedAlphabetIndex) :
    (equivPerm_7 τ).symm ω n = ω (equivPerm_4 τ n) := rfl

theorem symmApplyEqEquivEq {τ : ℕ → Equiv.Perm ℕ} (inv : ∀ n, equivPerm_4 τ (equivPerm_4 τ n) = n) :
    (equivPerm_7 τ).symm = equivPerm_7 τ := by
  refine Equiv.ext fun ω => funext fun n => ?_
  rw [equivPermIdentity]
  exact congrArg (fun m : ℕ => (show Fin (n.1 + 2) from ω (n.1, m)))
    ((Equiv.symm_apply_eq _).2 (congrArg Prod.snd (inv ((n.1, n.2) : MixedAlphabetIndex))).symm).symm

theorem renamingInProof_3 {τ : ℕ → Equiv.Perm ℕ} (inv : ∀ n, equivPerm_4 τ (equivPerm_4 τ n) = n)
    {S : Finset MixedAlphabetIndex} (fix : ∀ n ∉ S, equivPerm_4 τ n = n) : Renaming (equivPerm_7 τ) S := by
  rw [← symmApplyEqEquivEq inv]
  refine ⟨fun ω => ?_, fun ω ω' h => ?_⟩
  · unfold ArithmeticProofFramework.outsidePartition
    rw [Setoid.ker_def]
    funext n
    rw [equivPermIdentity]
    exact eq_of_heq (congr_arg_heq ω (fix n n.2))
  · unfold ArithmeticProofFramework.coordinatePartition at h ⊢
    rw [Setoid.ker_def] at h ⊢
    funext n
    have hmem : equivPerm_4 τ n ∈ S := by_contra fun hm => hm ((inv n).symm.trans (fix _ hm) ▸ n.2)
    rw [equivPermIdentity, equivPermIdentity]
    exact congrFun h ⟨_, hmem⟩

end ExportDependsOnTheory

private theorem ptsLeEval (I : Finset MixedAlphabetIndex) : ∃ N, 0 < N ∧ ∀ n ∈ I, n.2 < N :=
  ⟨I.sup (fun n : MixedAlphabetIndex => n.2) + 1, Nat.succ_pos _,
    fun _ hn => Nat.lt_succ_of_le (Finset.le_sup (f := fun n : MixedAlphabetIndex => n.2) hn)⟩

private noncomputable def notMemUnion (I : Finset MixedAlphabetIndex) (d k m : ℕ) : ℕ :=
  open Classical in if (k, m) ∈ I then m + d else if d ≤ m ∧ (k, m - d) ∈ I then m - d else m

private theorem imageGtAdd (I : Finset MixedAlphabetIndex) {d : ℕ} (hI : ∀ n ∈ I, n.2 < d) :
    ∃ g : mixedRenamingGroup, EquivPermCondition g I (I.image (fun n : MixedAlphabetIndex => (n.1, n.2 + d))) := by
  have inv : ∀ k, Function.Involutive (notMemUnion I d k) := fun k m => by
    by_cases h1 : (k, m) ∈ I
    · have h2 : (k, m + d) ∉ I := fun h => absurd (hI _ h) (Nat.not_lt.2 (Nat.le_add_left d m))
      simp [notMemUnion, h1, h2]
    · by_cases h2 : d ≤ m ∧ (k, m - d) ∈ I <;> simp [notMemUnion, h1, h2]
  let τ : ℕ → Equiv.Perm ℕ := fun k => (inv k).toPerm _
  have hτ : ∀ n : MixedAlphabetIndex, equivPerm_4 τ (equivPerm_4 τ n) = n := fun n => Prod.ext rfl (inv n.1 n.2)
  have hoff : ∀ n, n ∉ I → n ∉ I.image (fun n : MixedAlphabetIndex => (n.1, n.2 + d)) → equivPerm_4 τ n = n :=
    fun n h1 h2 => Prod.ext rfl <| show notMemUnion I d n.1 n.2 = n.2 by
    have h3 : ¬ (d ≤ n.2 ∧ (n.1, n.2 - d) ∈ I) := fun ⟨hle, hmem⟩ =>
      h2 (Finset.mem_image.2 ⟨_, hmem, Prod.ext rfl (Nat.sub_add_cancel hle)⟩)
    simp only [notMemUnion, show ((n.1, n.2) : MixedAlphabetIndex) ∉ I from h1, h3, ite_false]
  refine ⟨⟨equivPerm_7 τ, ⟨_, ExportDependsOnTheory.renamingInProof_3 hτ fun n hn =>
    (Finset.notMem_union.1 hn).elim (hoff n)⟩⟩, τ, rfl, hτ,
    Finset.image_congr fun n hn => Prod.ext rfl ?_, hoff⟩
  show notMemUnion I d n.1 n.2 = n.2 + d
  simp only [notMemUnion, show ((n.1, n.2) : MixedAlphabetIndex) ∈ I from hn, ite_true]

theorem EquivPermCondition.renaming {g : mixedRenamingGroup} {I I' : Finset MixedAlphabetIndex} (h : EquivPermCondition g I I') :
    Renaming g.1 (I ∪ I') ∧ g * g = 1 := by
  obtain ⟨τ, hg, hτ, -, hoff⟩ := h
  refine ⟨hg ▸ ExportDependsOnTheory.renamingInProof_3 hτ fun n hn =>
    (Finset.notMem_union.1 hn).elim (hoff n), Subtype.ext ?_⟩
  rw [Subgroup.coe_mul, hg, OneMemClass.coe_one, mul_eq_one_iff_eq_inv, Equiv.Perm.inv_def,
    ExportDependsOnTheory.symmApplyEqEquivEq hτ]

theorem existsDisjoint (I J : Finset MixedAlphabetIndex) :
    ∃ (g : mixedRenamingGroup) (I' : Finset MixedAlphabetIndex), Disjoint I' (I ∪ J) ∧ EquivPermCondition g I I' := by
  obtain ⟨N, -, hlt⟩ := ptsLeEval (I ∪ J)
  obtain ⟨g, hg⟩ := imageGtAdd I (d := N) fun n hn => hlt n (Finset.mem_union_left _ hn)
  refine ⟨g, _, Finset.disjoint_left.2 fun n hn hn' => ?_, hg⟩
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
  exact Nat.not_lt.2 (Nat.le_add_left N m.2) (hlt _ hn')

theorem EquivPermCondition.dependsOnInProof_4 {g : mixedRenamingGroup} {I I' J : Finset MixedAlphabetIndex} (h : EquivPermCondition g I I') (hJImpl : Disjoint J (I ∪ I'))
    {Z : MixedSampleSpace → Γ} (hZImpl : DependsOn Z ((J ∪ I : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex)) :
    DependsOn (moveVar g Z) ((J ∪ I' : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) := by
  obtain ⟨τ, hg, -, himgImpl, hoff⟩ := h
  intro ω ω' hω
  show Z (g.1.symm ω) = Z (g.1.symm ω')
  rw [hg]
  refine hZImpl fun n hn => ?_
  rw [ExportDependsOnTheory.equivPermIdentity, ExportDependsOnTheory.equivPermIdentity]
  refine hω _ ?_
  rcases Finset.mem_union.1 hn with hn | hn
  · rw [(Finset.notMem_union.1 (Finset.disjoint_left.1 hJImpl hn)).elim (hoff n)]
    exact Finset.mem_union_left _ hn
  · exact Finset.mem_union_right _ (himgImpl ▸ Finset.mem_image_of_mem _ hn)

private theorem dependsOnLoc {g : mixedRenamingGroup} {I I' : Finset MixedAlphabetIndex} (h : EquivPermCondition g I I')
    {Z : MixedSampleSpace → Γ} (hZImpl : DependsOn Z ↑I) : DependsOn (moveVar g Z) ↑I' := by
  simpa using EquivPermCondition.dependsOnInProof_4 h (J := ∅) (by simp) (by simpa using hZImpl)

theorem ExportDependsOnTheory.existsDisjointDependsOn {Z : MixedSampleSpace → Γ} (h : Loc Z) (J : Finset MixedAlphabetIndex) :
    ∃ (g : mixedRenamingGroup) (I' : Finset MixedAlphabetIndex), Disjoint J I' ∧ DependsOn (moveVar g Z) (I' : Set MixedAlphabetIndex) := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨g, I', hd, hg⟩ := existsDisjoint I J
  exact ⟨g, I', (Disjoint.mono_right Finset.subset_union_right hd).symm,
    dependsOnLoc hg hI⟩

theorem MutuallyIndependent.pairwiseGtDisjoint {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, MixedSampleSpace → Γ α}
    (h : MutuallyIndependent Z) : ∃ (g : mixedRenamingGroup) (I : σ → Finset MixedAlphabetIndex), Pairwise (fun α β => Disjoint (I α) (I β)) ∧
      ∀ α, DependsOn (moveVar g (Z α)) (I α : Set MixedAlphabetIndex) := by
  classical
  choose K hK using h.1
  obtain ⟨N, hN, hlt⟩ := ptsLeEval (Finset.univ.biUnion K)
  let idx := Fintype.equivFin σ
  let I : σ → Finset MixedAlphabetIndex := fun α =>
    (Finset.univ.biUnion K).image fun n : MixedAlphabetIndex => (n.1, n.2 + ((idx α : ℕ) + 1) * N)
  choose g' hg' using fun α => imageGtAdd (Finset.univ.biUnion K)
    (d := ((idx α : ℕ) + 1) * N) fun n hn =>
      (hlt n hn).trans_le (Nat.le_mul_of_pos_left N (by omega))
  have hDepPos_3 : ∀ α, DependsOn (moveVar (g' α) (Z α)) ↑(I α) := fun α => dependsOnLoc (hg' α)
    ((hK α).mono (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem K (Finset.mem_univ α))))
  have hdisj : Pairwise fun α β => Disjoint (I α) (I β) := fun α β hNeInProof =>
    Finset.disjoint_left.2 fun x hα hβ => hNeInProof (idx.injective (Fin.ext (by
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hα
      obtain ⟨m, hm, he⟩ := Finset.mem_image.1 hβ
      have h2 := congrArg (· / N) (congrArg Prod.snd he)
      simp only [Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt (hlt n hn),
        Nat.div_eq_of_lt (hlt m hm)] at h2
      omega)))
  have hindep := ExportDependsOnTheory.keyInductionOn hDepPos_3 hdisj
  have hValuationIff : SameLaw (fun ω α => Z α ω) (fun ω α => moveVar (g' α) (Z α) ω) := fun c => by
    simp only [funext_iff, h.2 c, hindep.2 c,
      fun α => ExportDependsOnTheory.locInProof_6 (h.1 α) (g' α) (c α)]
  obtain ⟨g, hg⟩ := conj' (Loc.productSubmodules h.1) (Loc.productSubmodules hindep.1) hValuationIff
  exact ⟨g, I, hdisj, fun α =>
    (funext fun ω => congrFun (congrFun hg ω) α : moveVar g (Z α) = moveVar (g' α) (Z α)) ▸ hDepPos_3 α⟩

end ArithmeticProofFramework.ResidueGeometry
