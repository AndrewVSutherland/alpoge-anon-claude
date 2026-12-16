module

public import P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ResidueGeometry

open RadialMetricAction IsCompleteCAT0

namespace SupportSingleSubsetIsDenseTheory

section Flat

variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {σ τ : Type} {s t : Finset σ}
  {u v : σ → X}

def FixCondition (s : Finset σ) (u : σ → X) : Prop := ∃ 𝒦 : Set X, SmulBoxMatrixInfixlData 𝒦 ∧ ∀ i ∈ s, u i ∈ 𝒦

theorem spanEqZero (u : σ → X) : boxSum ∅ u = 0 := by
  simp [boxSum]

theorem spanIdentity_8 (a : σ) (u : σ → X) : boxSum {a} u = u a := by
  simp [boxSum, boxEqTop]

theorem spanIdentity (h : ∀ i ∈ s, u i = v i) : boxSum s u = boxSum s v := by
  exact congrArg (List.foldr box 0) (List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi))

theorem FixCondition.mono (h : FixCondition s u) (ht : t ⊆ s) : FixCondition t u := by
  obtain ⟨K, hK, hu⟩ := h; exact ⟨K, hK, fun i hi => hu i (ht hi)⟩

theorem FixCondition.insertUpdate [DecidableEq σ] {a : σ} (h : FixCondition (insert a s) u) (ha : a ∉ s) :
    boxSum (insert a s) u = u a ⊞₂ boxSum s u := by
  obtain ⟨_, hK, hu⟩ := h; exact spanIdentity_4 hK ha hu

theorem FixCondition.erase [DecidableEq σ] {a : σ} (h : FixCondition s u) (ha : a ∈ s) :
    boxSum s u = u a ⊞₂ boxSum (s.erase a) u := by
  have hs := Finset.insert_erase ha
  rw [← FixCondition.insertUpdate (hs.symm ▸ h) (Finset.notMem_erase a s), hs]

theorem FixCondition.spanIdentity_39 [DecidableEq σ] {a b : σ} (h : FixCondition s u) (ha : a ∈ s) (hb : b ∈ s)
    (hab : a ≠ b) : boxSum s u = (u a ⊞₂ u b) ⊞₂ boxSum ((s.erase a).erase b) u := by
  rw [h.erase ha, (h.mono (s.erase_subset a)).erase (Finset.mem_erase.2 ⟨hab.symm, hb⟩)]
  obtain ⟨K, hK, hu⟩ := h
  exact (hK.elimInProof (hu a ha) (hu b hb) (SmulBoxSpanDisjointUnionRightData.spanInProof ⟨hK.zero, hK.smul, hK.box⟩ fun i hi =>
    hu i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)))).symm

theorem FixCondition.map {s : Finset τ} (e : τ ↪ σ) (h : FixCondition (s.map e) u) :
    boxSum (s.map e) u = boxSum s (u ∘ e) := by
  classical
  obtain ⟨K, hK, hu⟩ := h
  induction s using Finset.induction_on with
  | empty => simp [boxSum]
  | insert a s ha ih =>
    simp only [Finset.map_insert, Finset.mem_insert, forall_eq_or_imp] at hu ⊢
    rw [spanIdentity_4 hK (by simpa using ha) (by simpa using hu), ih hu.2,
      spanIdentity_4 hK ha (by simpa using hu)]; rfl

theorem FixCondition.coe (h : FixCondition s u) : boxSum s u = boxSum Finset.univ fun i : s => u i := by
  have e : (Finset.univ : Finset s).map (.subtype (· ∈ s)) = s := by ext; simp
  have := FixCondition.map (.subtype (· ∈ s)) (s := Finset.univ) (u := u) (by rwa [e])
  rwa [e] at this

theorem spanIdentity_9 [DecidableEq σ] {a : σ} (ha : a ∈ s) (y : X) :
    boxSum s (fun i => if i = a then y else 0) = y := by
  suffices ∀ l : List σ, l.Nodup →
      (l.map fun i => if i = a then y else 0).foldr (· ⊞₂ ·) 0 = if a ∈ l then y else 0 by
    simp [boxSum, this _ s.nodup_toList, ha]
  intro l hl
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.foldr_cons, ih (List.nodup_cons.mp hl).2]
    by_cases hi : i = a <;> simp_all [boxEqTop, xIdentity, eq_comm]

end Flat

variable {K : Type} [Field K] {W : GaussianGeometry K} {σ Γ : Type} {Z : σ → MixedSampleSpace → Γ} {s : Finset σ}
  {x x' : σ → W.M.F}

theorem matrixCondition_3 : IsPolarToInvariants (0 : W.M.F) := fun p _ => by rw [matrixEqZero_2]

structure SubmoduleTopMatrixConditionFixData (E : MixedSampleSpace → Γ) (x x' : W.M.F) : Prop where
  topInProof_2 : IsPolarToInvariants x
  matrixCondition_13 : IsPolarToInvariants x'
  box : IsPolarToInvariants (x ⊞₂ x')
  fix : IsFixedByStabilizer E x
  fix' : IsFixedByStabilizer E x'

theorem SubmoduleTopMatrixConditionFixData.symm {E : MixedSampleSpace → Γ} {x x' : W.M.F} (h : SubmoduleTopMatrixConditionFixData E x x') : SubmoduleTopMatrixConditionFixData E x' x :=
  ⟨h.matrixCondition_13, h.topInProof_2, boxMidIdentityEq x x' ▸ h.box, h.fix', h.fix⟩

theorem matrixConditionSubmodule {E : MixedSampleSpace → Γ} {x : W.M.F} (h : IsPolarToInvariants x) (hx : IsFixedByStabilizer E x) : SubmoduleTopMatrixConditionFixData E x 0 :=
  ⟨h, matrixCondition_3, by rwa [boxEqTop], hx, fun g _ => valueEqZero_4 g⟩

theorem addIdentitySmul {E : MixedSampleSpace → Γ} {x : W.M.F} (h : IsPolarToInvariants x) (hx : IsFixedByStabilizer E x) : SubmoduleTopMatrixConditionFixData E x x := by
  refine ⟨h, h, fun p hp => ?_, hx, hx⟩
  rw [← one_smul NNReal x, addIdentity_5, one_add_one_eq_two, matrixIdentity_4]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (h p hp)

variable [W.IsDense]

theorem flatMem (hZImpl : MutuallyIndependent fun i : s => Z i)
    (hx : ∀ i ∈ s, IsPolarToInvariants (x i) ∧ IsFixedByStabilizer (Z i) (x i)) : FixCondition s x := by
  obtain ⟨C, hC, hmem, -⟩ := matrixConditionMembership hZImpl (x := fun i : s => x i) fun i => hx i i.2
  exact ⟨C, hC, fun i hi => hmem ⟨i, hi⟩⟩

private theorem indepGt_22 [DecidableEq σ] {Z : σ → MixedSampleSpace → Γ} {s t : Finset σ} {a : σ}
    (hZImpl : MutuallyIndependent fun i : s => Z i) (htsImpl : t ⊆ s) (ha : a ∈ s) (hat : a ∉ t) :
    Indep (Z a) (fun ω (i : t) => Z i ω) := by
  obtain ⟨g, I, hI, hDepPos_3⟩ := hZImpl.pairwiseGtDisjoint
  have e : ∀ {Δ : Type} (Y : MixedSampleSpace → Δ), moveVar g⁻¹ (moveVar g Y) = Y := fun Y => by
    simpa using ExportDependsOnTheory.zIdentity_4 g⁻¹ Y
  have h := (indepInProof (hDepPos_3 ⟨a, ha⟩) (Z' := moveVar g fun ω (i : t) => Z i ω)
    (I' := t.attach.biUnion fun i => I ⟨i, htsImpl i.2⟩) (fun x y hxy => funext fun i =>
      hDepPos_3 ⟨i, htsImpl i.2⟩ fun n hn => hxy n (by
        simp only [Finset.coe_biUnion, Set.mem_iUnion]; exact ⟨i, by simp, hn⟩))
    ((Finset.disjoint_biUnion_right _ _ _).2 fun i _ => hI fun h => hat (by
      have := congrArg Subtype.val h; simp only at this; exact this ▸ i.2))).locInProof g⁻¹
  rwa [e, e] at h

omit [W.IsDense] in
private theorem submoduleMatrixGtSpan {t : Finset σ} {x : σ → W.M.F} (hx : ∀ i ∈ t, IsFixedByStabilizer (Z i) (x i)) :
    IsFixedByStabilizer (fun ω (i : t) => Z i ω) (boxSum t x) := fun g hg => by
  rw [spanIdentity_2]
  exact spanIdentity fun i hi => hx i hi g (funext fun ω => congrFun (congrFun hg ω) ⟨i, hi⟩)

theorem matrixConditionEqMatrix_2 (hZImpl : MutuallyIndependent fun i : s => Z i) (hx : ∀ i ∈ s, SubmoduleTopMatrixConditionFixData (Z i) (x i) (x' i)) :
    IsPolarToInvariants (boxSum s x) ∧ conePairing (boxSum s x) (boxSum s x') = ∑ i ∈ s, conePairing (x i) (x' i) ∧
      boxSum s x ⊞₂ boxSum s x' = boxSum s fun i => x i ⊞₂ x' i := by
  classical
  have F := fun (y : σ → W.M.F) (hy : ∀ i ∈ s, IsPolarToInvariants (y i) ∧ IsFixedByStabilizer (Z i) (y i)) =>
    flatMem hZImpl hy
  have F₁ := F x fun i hi => ⟨(hx i hi).topInProof_2, (hx i hi).fix⟩
  have F₂ := F x' fun i hi => ⟨(hx i hi).matrixCondition_13, (hx i hi).fix'⟩
  have F₃ := F (fun i => x i ⊞₂ x' i) fun i hi => ⟨(hx i hi).box, fun g hg => by
    rw [isometrySmulLipschitzWithEq, (hx i hi).fix g hg, (hx i hi).fix' g hg]⟩
  suffices h : ∀ t ⊆ s, IsPolarToInvariants (boxSum t x) ∧ conePairing (boxSum t x) (boxSum t x') = ∑ i ∈ t, conePairing (x i) (x' i) ∧
      boxSum t x ⊞₂ boxSum t x' = boxSum t fun i => x i ⊞₂ x' i from h s subset_rfl
  intro t
  induction t using Finset.induction_on with
  | empty => simpa [spanEqZero, matrixEqZero, boxEqTop] using matrixCondition_3 (W := W)
  | insert a t hat ih =>
    intro hsub
    have htsImpl := (Finset.subset_insert a t).trans hsub
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hx a (hsub (Finset.mem_insert_self a t))
    obtain ⟨hinImpl, hip, prodMulDistribHprod⟩ := ih htsImpl
    have hind := indepGt_22 hZImpl htsImpl (hsub (Finset.mem_insert_self a t)) hat
    have hfix := submoduleMatrixGtSpan (Z := Z) fun i hi => (hx i (htsImpl hi)).fix
    obtain ⟨-, hDist_9, hDistIdentity_35⟩ := distIdentity_2 hind h₁ h₂ h₃ h₄ h₅ hfix
      (submoduleMatrixGtSpan (Z := Z) fun i hi => (hx i (htsImpl hi)).fix')
    rw [(F₁.mono hsub).insertUpdate hat, (F₂.mono hsub).insertUpdate hat, (F₃.mono hsub).insertUpdate hat,
      Finset.sum_insert hat, hDist_9, hDistIdentity_35, hip, prodMulDistribHprod]
    exact ⟨(polynomialIffMatrixCondition hind h₁ h₄ hfix).2 hinImpl, rfl, rfl⟩

theorem matrixIdentity_102 [DecidableEq σ] (hZImpl : MutuallyIndependent fun i : s => Z i)
    (hx : ∀ i ∈ s, IsPolarToInvariants (x i) ∧ IsFixedByStabilizer (Z i) (x i)) {a : σ} (ha : a ∈ s) {y : W.M.F}
    (hy : SubmoduleTopMatrixConditionFixData (Z a) (x a) y) : conePairing (boxSum s x) y = conePairing (x a) y ∧
      boxSum s x ⊞₂ y = boxSum s fun i => if i = a then x a ⊞₂ y else x i := by
  obtain ⟨-, hip, prodMulDistribHprod⟩ := matrixConditionEqMatrix_2 hZImpl (x' := fun i => if i = a then y else 0) fun i hi => by
    by_cases h : i = a
    · subst h; simpa using hy
    · simpa [h] using matrixConditionSubmodule (E := Z i) (hx i hi).1 (hx i hi).2
  rw [spanIdentity_9 ha y] at hip prodMulDistribHprod
  refine ⟨hip.trans ?_, prodMulDistribHprod.trans ?_⟩
  · simp [apply_ite, matrixEqZero, ha]
  · congr 1
    funext i
    by_cases h : i = a <;> simp [h, boxEqTop]

end SupportSingleSubsetIsDenseTheory

end ArithmeticProofFramework.ResidueGeometry
