import Mathlib
import P.SiegelModularVarieties.NoetherianClosedSets.BinaryPolynomial
set_option autoImplicit false

namespace SiegelModularVarieties.F

open Set

variable {A G : Type} [Group G] {a : G → A → A} {Γ : Subgroup G} {X : Set A} {𝓕 𝓕' : Set (A → ℂ)}

private def HWCondition (a : G → A → A) (Γ : Subgroup G) (X : Set A) : Prop :=
  ∀ τ ∈ X, a 1 τ = τ ∧ ∀ γ ∈ Γ, a γ τ ∈ X ∧ ∀ δ ∈ Γ, a (δ * γ) τ = a δ (a γ τ)

private def ClosedCondition_2 (a : G → A → A) (Γ : Subgroup G) (X : Set A) (𝓕 : Set (A → ℂ)) : Prop :=
  ∀ W, ClosedImpl X 𝓕 W → {Y | ∃ γ ∈ Γ, Y = a γ '' W}.Finite ∧ ∀ γ ∈ Γ, ClosedImpl X 𝓕 (a γ '' W)

private lemma arithmeticActionMembership (h : HWCondition a Γ X) {γ : G} (hγ : γ ∈ Γ) {τ : A} (hτ : τ ∈ X) : a γ τ ∈ X :=
  ((h τ hτ).2 γ hγ).1

private lemma invMemInvMulCancelEq (h : HWCondition a Γ X) {γ : G} (hγ : γ ∈ Γ) {τ : A} (hτ : τ ∈ X) :
    a γ⁻¹ (a γ τ) = τ := by
  have := ((h τ hτ).2 γ hγ).2 γ⁻¹ (inv_mem hγ)
  rw [inv_mul_cancel, (h τ hτ).1] at this
  exact this.symm

private lemma xInclusion_2 (h : HWCondition a Γ X) {γ : G} (hγ : γ ∈ Γ) {W : Set A}
    (hW : W ⊆ X) :
    a γ '' W ⊆ X := by
  rintro _ ⟨τ, hτ, rfl⟩
  exact arithmeticActionMembership h hγ (hW hτ)

private lemma wIdentity_9 (h : HWCondition a Γ X) {γ : G} (hγ : γ ∈ Γ) {W : Set A} (hW : W ⊆ X) :
    a γ⁻¹ '' (a γ '' W) = W := by
  rw [image_image]
  conv_rhs => rw [← image_id W]
  exact image_congr fun τ hτ => invMemInvMulCancelEq h hγ (hW hτ)

private lemma wIdentity_7 (h : HWCondition a Γ X) {γ : G} (hγ : γ ∈ Γ) {W : Set A} (hW : W ⊆ X) :
    a γ '' (a γ⁻¹ '' W) = W := by
  have := wIdentity_9 h (inv_mem hγ) hW
  rwa [inv_inv] at this

private lemma wInclusion (h : HWCondition a Γ X) {W : Set A} (hW : W ⊆ X) : W ⊆ inrBound a Γ W :=
  fun τ hτ => ⟨1, Γ.one_mem, τ, hτ, (h τ (hW hτ)).1.symm⟩

private lemma inrBoundInclusion {W W' : Set A} (hW : W ⊆ W') : inrBound a Γ W ⊆ inrBound a Γ W' := by
  rintro _ ⟨γ, hγ, τ, hτ, rfl⟩
  exact ⟨γ, hγ, τ, hW hτ, rfl⟩

private lemma inrBoundSubsetX (h : HWCondition a Γ X) {W : Set A} (hW : W ⊆ X) : inrBound a Γ W ⊆ X := by
  rintro _ ⟨γ, hγ, τ, hτ, rfl⟩
  exact arithmeticActionMembership h hγ (hW hτ)

private lemma subsetAntisymmWInclusionEq (h : HWCondition a Γ X) {W : Set A} (hW : W ⊆ X) :
    inrBound a Γ (inrBound a Γ W) = inrBound a Γ W := by
  refine subset_antisymm ?_ (wInclusion h (inrBoundSubsetX h hW))
  rintro _ ⟨δ, hδ, _, ⟨γ, hγ, τ, hτ, rfl⟩, rfl⟩
  exact ⟨δ * γ, mul_mem hδ hγ, τ, hτ, (((h τ (hW hτ)).2 γ hγ).2 δ hδ).symm⟩

private lemma subsetAntisymmMulMemEq (h : HWCondition a Γ X) {γ : G} (hγ : γ ∈ Γ) {W : Set A} (hW : W ⊆ X) :
    inrBound a Γ (a γ '' W) = inrBound a Γ W := by
  apply subset_antisymm
  · rintro _ ⟨δ, hδ, _, ⟨τ, hτ, rfl⟩, rfl⟩
    exact ⟨δ * γ, mul_mem hδ hγ, τ, hτ, (((h τ (hW hτ)).2 γ hγ).2 δ hδ).symm⟩
  · rintro _ ⟨δ, hδ, τ, hτ, rfl⟩
    refine ⟨δ * γ⁻¹, mul_mem hδ (inv_mem hγ), a γ τ, ⟨τ, hτ, rfl⟩, ?_⟩
    rw [((h (a γ τ) (arithmeticActionMembership h hγ (hW hτ))).2 γ⁻¹ (inv_mem hγ)).2 δ hδ, invMemInvMulCancelEq h hγ (hW hτ)]

private lemma inrBoundIdentity_6 (W : Set A) : inrBound a Γ W = ⋃₀ {Y | ∃ γ ∈ Γ, Y = a γ '' W} := by
  ext τ
  constructor
  · rintro ⟨γ, hγ, τ', hτ', rfl⟩
    exact ⟨a γ '' W, ⟨γ, hγ, rfl⟩, τ', hτ', rfl⟩
  · rintro ⟨_, ⟨γ, hγ, rfl⟩, τ', hτ', rfl⟩
    exact ⟨γ, hγ, τ', hτ', rfl⟩

private lemma unionIdentity_4 (Y Z : Set A) : inrBound a Γ (Y ∪ Z) = inrBound a Γ Y ∪ inrBound a Γ Z := by
  ext τ
  constructor
  · rintro ⟨γ, hγ, τ', hτ' | hτ', rfl⟩
    exacts [Or.inl ⟨γ, hγ, τ', hτ', rfl⟩, Or.inr ⟨γ, hγ, τ', hτ', rfl⟩]
  · rintro (⟨γ, hγ, τ', hτ', rfl⟩ | ⟨γ, hγ, τ', hτ', rfl⟩)
    exacts [⟨γ, hγ, τ', Or.inl hτ', rfl⟩, ⟨γ, hγ, τ', Or.inr hτ', rfl⟩]

private lemma emptyIdentity_2 : inrBound a Γ (∅ : Set A) = ∅ := by
  ext τ
  constructor
  · rintro ⟨_, _, _, hτ, _⟩
    exact hτ.elim
  · intro hτ
    exact hτ.elim

private lemma wSubsetX {W : Set A} (hW : ClosedImpl X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := hW
  exact fun τ hτ => hτ.1

private lemma wSubsetY (hempty : ClosedImpl X 𝓕 ∅)
    (hunion : ∀ Y Z, ClosedImpl X 𝓕 Y → ClosedImpl X 𝓕 Z → ClosedImpl X 𝓕 (Y ∪ Z)) {W : Set A}
    (hW : Subvariety X 𝓕 W) {𝒞 : Set (Set A)} (h𝒞 : 𝒞.Finite) (hclImpl : ∀ Y ∈ 𝒞, ClosedImpl X 𝓕 Y)
    (hsub : W ⊆ ⋃₀ 𝒞) : ∃ Y ∈ 𝒞, W ⊆ Y := by
  suffices H : (∀ Y ∈ 𝒞, ClosedImpl X 𝓕 Y) → ClosedImpl X 𝓕 (⋃₀ 𝒞) ∧ (W ⊆ ⋃₀ 𝒞 → ∃ Y ∈ 𝒞, W ⊆ Y) from
    (H hclImpl).2 hsub
  clear hclImpl hsub
  induction 𝒞, h𝒞 using Set.Finite.induction_on with
  | empty =>
    intro _
    refine ⟨by rw [sUnion_empty]; exact hempty, fun hW' => ?_⟩
    obtain ⟨τ, hτ⟩ := hW.2.1
    exact absurd (hW' hτ) (by simp)
  | @insert Y 𝒞 _ _ ih =>
    intro hclImpl
    obtain ⟨h1, h2⟩ := ih fun Z hZImpl => hclImpl Z (mem_insert_of_mem _ hZImpl)
    have hY := hclImpl Y (mem_insert _ _)
    rw [sUnion_insert]
    refine ⟨hunion _ _ hY h1, fun hsub => ?_⟩
    rcases hW.2.2 _ _ hY h1 hsub with hWY | hWY
    · exact ⟨Y, mem_insert _ _, hWY⟩
    · obtain ⟨Z, hZImpl, conjInProof_6⟩ := h2 hWY
      exact ⟨Z, mem_insert_of_mem _ hZImpl, conjInProof_6⟩

private lemma monotoneInclusion {W W' : Set A} (hW : W ⊆ W') : chains X 𝓕 W ⊆ chains X 𝓕 W' := by
  rintro n ⟨c, hc, hc'⟩
  exact ⟨c, hc, fun i => ⟨(hc' i).1, (hc' i).2.trans hW⟩⟩

private lemma mMemMonotone {W : Set A} {m n : ℕ} (hmn : m ≤ n) (hn : n ∈ chains X 𝓕 W) :
    m ∈ chains X 𝓕 W := by
  obtain ⟨c, hc, hc'⟩ := hn
  exact ⟨c ∘ Fin.castLE (by omega), hc.comp (Fin.strictMono_castLE _), fun i => hc' _⟩

private lemma closedCondition_2 (h : HWCondition a Γ X) (hfin : ClosedCondition_2 a Γ X 𝓕) {γ : G}
    (hγ : γ ∈ Γ) {W : Set A} (hW : Subvariety X 𝓕 W) : Subvariety X 𝓕 (a γ '' W) := by
  have indepInProof_42 := wSubsetX hW.1
  have hγ' : γ⁻¹ ∈ Γ := Γ.inv_mem hγ
  refine ⟨(hfin W hW.1).2 γ hγ, hW.2.1.image _, fun Y Z hY hZImpl hsub => ?_⟩
  have hUnionEqBy : W ⊆ a γ⁻¹ '' Y ∪ a γ⁻¹ '' Z := by
    intro w hw
    have hw' := invMemInvMulCancelEq h hγ (indepInProof_42 hw)
    rcases hsub (mem_image_of_mem _ hw) with hy | hy
    · exact Or.inl ⟨_, hy, hw'⟩
    · exact Or.inr ⟨_, hy, hw'⟩
  rcases hW.2.2 _ _ ((hfin Y hY).2 _ hγ') ((hfin Z hZImpl).2 _ hγ') hUnionEqBy with hWY | conjInProof_6
  · exact Or.inl ((image_mono hWY).trans (wIdentity_7 h hγ (wSubsetX hY)).subset)
  · exact Or.inr ((image_mono conjInProof_6).trans (wIdentity_7 h hγ (wSubsetX hZImpl)).subset)

private lemma monotoneInclusion_2 (h : HWCondition a Γ X) (hfin : ClosedCondition_2 a Γ X 𝓕) {γ : G}
    (hγ : γ ∈ Γ) {W : Set A} (hW : W ⊆ X) : chains X 𝓕 (a γ '' W) ⊆ chains X 𝓕 W := by
  rintro n ⟨c, hc, hcWImpl⟩
  have hγ' : γ⁻¹ ∈ Γ := Γ.inv_mem hγ
  have hcXImpl : ∀ i, c i ⊆ X := fun i => (hcWImpl i).2.trans (xInclusion_2 h hγ hW)
  refine ⟨fun i => a γ⁻¹ '' c i, fun i j hij => ?_,
    fun i => ⟨closedCondition_2 h hfin hγ' (hcWImpl i).1, ?_⟩⟩
  · refine lt_of_le_of_ne (image_mono (hc hij).le) fun heq => (hc hij).ne ?_
    have heq' : a γ⁻¹ '' c i = a γ⁻¹ '' c j := heq
    calc c i = a γ '' (a γ⁻¹ '' c i) := (wIdentity_7 h hγ (hcXImpl i)).symm
      _ = a γ '' (a γ⁻¹ '' c j) := by rw [heq']
      _ = c j := wIdentity_7 h hγ (hcXImpl j)
  · exact (image_mono (hcWImpl i).2).trans (wIdentity_9 h hγ hW).subset

private lemma closedInProof_6 (n1 : submoduleMatrix) (hno : EmptyClosedUnionDimData X 𝓕) (hfin : ClosedCondition_2 a Γ X 𝓕) {W : Set A}
    (hW : ClosedImpl X 𝓕 W) : ClosedImpl X 𝓕 (inrBound a Γ W) := by
  rw [inrBoundIdentity_6]
  refine ((n1 A X 𝓕 hno).2.2.1 _ (hfin W hW).1 ?_).1
  rintro Y ⟨γ, hγ, rfl⟩
  exact (hfin W hW).2 γ hγ

private lemma zInclusion (n1 : submoduleMatrix) (hno : EmptyClosedUnionDimData X 𝓕) (hfin : ClosedCondition_2 a Γ X 𝓕)
    {Z W : Set A} (hZImpl : Subvariety X 𝓕 Z) (hW : ClosedImpl X 𝓕 W) (hZW : Z ⊆ inrBound a Γ W) :
    ∃ γ ∈ Γ, Z ⊆ a γ '' W := by
  have hclImpl : ∀ Y ∈ {Y | ∃ γ ∈ Γ, Y = a γ '' W}, ClosedImpl X 𝓕 Y := by
    rintro Y ⟨γ, hγ, rfl⟩
    exact (hfin W hW).2 γ hγ
  obtain ⟨Y, ⟨γ, hγ, rfl⟩, hY⟩ :=
    ((n1 A X 𝓕 hno).2.2.1 _ (hfin W hW).1 hclImpl).2 Z hZImpl (by rwa [← inrBoundIdentity_6])
  exact ⟨γ, hγ, hY⟩

private lemma monotoneIdentity_2 (n1 : submoduleMatrix) (hno : EmptyClosedUnionDimData X 𝓕) (h : HWCondition a Γ X)
    (hfin : ClosedCondition_2 a Γ X 𝓕) {Z : Set A} (hZImpl : Subvariety X 𝓕 Z) :
    chains X 𝓕 (inrBound a Γ Z) = chains X 𝓕 Z := by
  refine Subset.antisymm ?_ (monotoneInclusion (wInclusion h (wSubsetX hZImpl.1)))
  rintro n ⟨c, hc, submoduleMatrix_215⟩
  obtain ⟨γ, hγ, hlast⟩ :=
    zInclusion n1 hno hfin (submoduleMatrix_215 (Fin.last n)).1 hZImpl.1 (submoduleMatrix_215 (Fin.last n)).2
  exact monotoneInclusion_2 h hfin hγ (wSubsetX hZImpl.1)
    ⟨c, hc, fun i => ⟨(submoduleMatrix_215 i).1, (hc.monotone (Fin.le_last i)).trans hlast⟩⟩

private lemma ltOfLeOfNeMonotone (n1 : submoduleMatrix) (hno : EmptyClosedUnionDimData X 𝓕) (h : HWCondition a Γ X)
    (hfin : ClosedCondition_2 a Γ X 𝓕) {Y Z : Set A} (hY : Subvariety X 𝓕 Y) (hZImpl : Subvariety X 𝓕 Z)
    (algebraMapInProof_154 : Y ⊂ Z) : inrBound a Γ Y ⊂ inrBound a Γ Z := by
  refine lt_of_le_of_ne (inrBoundInclusion algebraMapInProof_154.le) fun heq => ?_
  have hlt := ((n1 A X 𝓕 hno).2.2.2.2 Y hY).2 Z hZImpl algebraMapInProof_154
  have hc : chains X 𝓕 Y = chains X 𝓕 Z := by
    rw [← monotoneIdentity_2 n1 hno h hfin hY, ← monotoneIdentity_2 n1 hno h hfin hZImpl, heq]
  have hd : dim X 𝓕 Y = dim X 𝓕 Z := by simp only [dim, hc]
  omega

private lemma closedCondition_11 (hcl' : ∀ W, ClosedImpl X 𝓕' W ↔ ClosedImpl X 𝓕 W ∧ inrBound a Γ W = W)
    (n1 : submoduleMatrix) (hno : EmptyClosedUnionDimData X 𝓕) (h : HWCondition a Γ X) (hfin : ClosedCondition_2 a Γ X 𝓕) {W : Set A}
    (hW : Subvariety X 𝓕 W) :
    Subvariety X 𝓕' (inrBound a Γ W) := by
  have indepInProof_42 := wSubsetX hW.1
  refine ⟨(hcl' _).2 ⟨closedInProof_6 n1 hno hfin hW.1, subsetAntisymmWInclusionEq h indepInProof_42⟩,
    hW.2.1.mono (wInclusion h indepInProof_42), ?_⟩
  intro Y Z hY hZImpl hsub
  rw [hcl'] at hY hZImpl
  rcases hW.2.2 Y Z hY.1 hZImpl.1 ((wInclusion h indepInProof_42).trans hsub) with hWY | conjInProof_6
  · left
    rw [← hY.2]
    exact inrBoundInclusion hWY
  · right
    rw [← hZImpl.2]
    exact inrBoundInclusion conjInProof_6

private lemma closedConditionIdentity (hcl' : ∀ W, ClosedImpl X 𝓕' W ↔ ClosedImpl X 𝓕 W ∧ inrBound a Γ W = W)
    (n1 : submoduleMatrix) (hno : EmptyClosedUnionDimData X 𝓕) (h : HWCondition a Γ X) (hfin : ClosedCondition_2 a Γ X 𝓕) {W' : Set A}
    (hW' : Subvariety X 𝓕' W') :
    ∃ Y, Subvariety X 𝓕 Y ∧ inrBound a Γ Y = W' := by
  obtain ⟨hclImpl, hst⟩ := (hcl' W').1 hW'.1
  have hempty' : ClosedImpl X 𝓕' ∅ := (hcl' ∅).2 ⟨hno.empty, emptyIdentity_2⟩
  have hClosedIdentity : ∀ Y Z, ClosedImpl X 𝓕' Y → ClosedImpl X 𝓕' Z → ClosedImpl X 𝓕' (Y ∪ Z) := fun Y Z hY hZImpl => by
    rw [hcl'] at hY hZImpl ⊢
    exact ⟨hno.union _ _ hY.1 hZImpl.1, by rw [unionIdentity_4, hY.2, hZImpl.2]⟩
  obtain ⟨hTrivSqZeroExtEqAlgHom, hcover⟩ := (n1 A X 𝓕 hno).2.1 W' hclImpl
  set isReducedCompleteOrthogonal := {Y | Maximal (fun Y => Subvariety X 𝓕 Y ∧ Y ⊆ W') Y}
  have hprop : ∀ Y ∈ isReducedCompleteOrthogonal, Subvariety X 𝓕 Y ∧ Y ⊆ W' := fun Y hY =>
    Maximal.prop (P := fun Y => Subvariety X 𝓕 Y ∧ Y ⊆ W') hY
  have hsub : W' ⊆ ⋃₀ (inrBound a Γ '' isReducedCompleteOrthogonal) := by
    intro x hx
    rw [hcover] at hx
    obtain ⟨Y, hY, hExpEqTransLe⟩ := hx
    exact ⟨inrBound a Γ Y, mem_image_of_mem _ hY, wInclusion h (wSubsetX (hprop Y hY).1.1) hExpEqTransLe⟩
  have hAevalIdentity_7 : ∀ Y' ∈ inrBound a Γ '' isReducedCompleteOrthogonal, ClosedImpl X 𝓕' Y' := by
    rintro _ ⟨Y, hY, rfl⟩
    exact (hcl' _).2 ⟨closedInProof_6 n1 hno hfin (hprop Y hY).1.1,
      subsetAntisymmWInclusionEq h (wSubsetX (hprop Y hY).1.1)⟩
  obtain ⟨_, ⟨Y, hY, rfl⟩, hHW_5⟩ :=
    wSubsetY hempty' hClosedIdentity hW' (hTrivSqZeroExtEqAlgHom.image _) hAevalIdentity_7 hsub
  refine ⟨Y, (hprop Y hY).1, Subset.antisymm ?_ hHW_5⟩
  calc inrBound a Γ Y ⊆ inrBound a Γ W' := inrBoundInclusion (hprop Y hY).2
    _ = W' := hst

private lemma closedConditionIdentity_2 (hcl' : ∀ W, ClosedImpl X 𝓕' W ↔ ClosedImpl X 𝓕 W ∧ inrBound a Γ W = W)
    (n1 : submoduleMatrix) (hno : EmptyClosedUnionDimData X 𝓕) (h : HWCondition a Γ X) (hfin : ClosedCondition_2 a Γ X 𝓕) {W' V : Set A}
    (hW' : Subvariety X 𝓕' W') (hV : ClosedImpl X 𝓕 V)
    (hsub : W' ⊆ inrBound a Γ V) : ∃ W, Subvariety X 𝓕 W ∧ W ⊆ V ∧ inrBound a Γ W = W' := by
  obtain ⟨Z, hZImpl, rfl⟩ := closedConditionIdentity hcl' n1 hno h hfin hW'
  have setoidInProof_19 := wSubsetX hZImpl.1
  obtain ⟨γ, hγ, hZV⟩ := zInclusion n1 hno hfin hZImpl hV ((wInclusion h setoidInProof_19).trans hsub)
  have hγ' : γ⁻¹ ∈ Γ := Γ.inv_mem hγ
  refine ⟨a γ⁻¹ '' Z, closedCondition_2 h hfin hγ' hZImpl, ?_, subsetAntisymmMulMemEq h hγ' setoidInProof_19⟩
  calc a γ⁻¹ '' Z ⊆ a γ⁻¹ '' (a γ '' V) := image_mono hZV
    _ = V := wIdentity_9 h hγ (wSubsetX hV)

private lemma dimStrictBound (hcl' : ∀ W, ClosedImpl X 𝓕' W ↔ ClosedImpl X 𝓕 W ∧ inrBound a Γ W = W)
    (n1 : submoduleMatrix) (hno : EmptyClosedUnionDimData X 𝓕) (h : HWCondition a Γ X) (hfin : ClosedCondition_2 a Γ X 𝓕) {W' V' : Set A}
    (hW' : Subvariety X 𝓕' W')
    (hV' : Subvariety X 𝓕' V') (hWV : W' ⊂ V') : dim X 𝓕 W' < dim X 𝓕 V' := by
  obtain ⟨Y, hY, rfl⟩ := closedConditionIdentity hcl' n1 hno h hfin hV'
  obtain ⟨W, hW, hWY, rfl⟩ := closedConditionIdentity_2 hcl' n1 hno h hfin hW' hY.1 hWV.subset
  have hNeInProof : W ≠ Y := by
    rintro rfl
    exact hWV.ne rfl
  have hlt := ((n1 A X 𝓕 hno).2.2.2.2 W hW).2 Y hY (ssubset_iff_subset_ne.2 ⟨hWY, hNeInProof⟩)
  unfold dim at hlt ⊢
  rwa [monotoneIdentity_2 n1 hno h hfin hW, monotoneIdentity_2 n1 hno h hfin hY]

private lemma monotoneIdentity (hcl' : ∀ W, ClosedImpl X 𝓕' W ↔ ClosedImpl X 𝓕 W ∧ inrBound a Γ W = W)
    (n1 : submoduleMatrix) (hno : EmptyClosedUnionDimData X 𝓕) (h : HWCondition a Γ X) (hfin : ClosedCondition_2 a Γ X 𝓕) {W : Set A}
    (hW : inrBound a Γ W ⊆ W) :
    chains X 𝓕' W = chains X 𝓕 W := by
  apply Subset.antisymm
  · rintro n ⟨c, hc, hcWImpl⟩
    have hd : StrictMono fun i => dim X 𝓕 (c i) := fun i j hij =>
      dimStrictBound hcl' n1 hno h hfin (hcWImpl i).1 (hcWImpl j).1 (hc hij)
    have key : ∀ k (hk : k < n + 1), k ≤ dim X 𝓕 (c ⟨k, hk⟩) := by
      intro k
      induction k with
      | zero => exact fun _ => Nat.zero_le _
      | succ k ih =>
        intro hk
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega))
          (hd (Fin.mk_lt_mk.2 (Nat.lt_succ_self k))))
    obtain ⟨Y, hY, hLocGt⟩ := closedConditionIdentity hcl' n1 hno h hfin (hcWImpl (Fin.last n)).1
    have hdim : dim X 𝓕 (c (Fin.last n)) = dim X 𝓕 Y := by
      unfold dim
      rw [← hLocGt, monotoneIdentity_2 n1 hno h hfin hY]
    have hYW : Y ⊆ W := (wInclusion h (wSubsetX hY.1)).trans (hLocGt ▸ (hcWImpl _).2)
    refine mMemMonotone (key n (Nat.lt_succ_self n)) ?_
    rw [show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n from rfl, hdim]
    exact monotoneInclusion hYW ((n1 A X 𝓕 hno).2.2.2.2 Y hY).1.1
  · rintro n ⟨c, hc, hcWImpl⟩
    exact ⟨fun i => inrBound a Γ (c i),
      fun i j hij => ltOfLeOfNeMonotone n1 hno h hfin (hcWImpl i).1 (hcWImpl j).1 (hc hij),
      fun i => ⟨closedCondition_11 hcl' n1 hno h hfin (hcWImpl i).1, (inrBoundInclusion (hcWImpl i).2).trans hW⟩⟩

private lemma dimIdentity_2 (hcl' : ∀ W, ClosedImpl X 𝓕' W ↔ ClosedImpl X 𝓕 W ∧ inrBound a Γ W = W)
    (n1 : submoduleMatrix) (hno : EmptyClosedUnionDimData X 𝓕) (h : HWCondition a Γ X) (hfin : ClosedCondition_2 a Γ X 𝓕) {W : Set A}
    (hW : Subvariety X 𝓕 W) : dim X 𝓕' (inrBound a Γ W) = dim X 𝓕 W := by
  have indepInProof_42 := wSubsetX hW.1
  unfold dim
  rw [monotoneIdentity hcl' n1 hno h hfin (subsetAntisymmWInclusionEq h indepInProof_42).subset,
    monotoneIdentity_2 n1 hno h hfin hW]

private lemma dimIdentity_8 (h : HWCondition a Γ X) (hfin : ClosedCondition_2 a Γ X 𝓕) {γ : G} (hγ : γ ∈ Γ)
    {W : Set A} (hW : W ⊆ X) : dim X 𝓕 (a γ '' W) = dim X 𝓕 W := by
  unfold dim
  congr 1
  refine Subset.antisymm (monotoneInclusion_2 h hfin hγ hW) ?_
  have := monotoneInclusion_2 (𝓕 := 𝓕) h hfin (Γ.inv_mem hγ) (xInclusion_2 h hγ hW)
  rwa [wIdentity_9 h hγ hW] at this

private lemma dimHSEq (hcl' : ∀ W, ClosedImpl X 𝓕' W ↔ ClosedImpl X 𝓕 W ∧ inrBound a Γ W = W)
    (n1 : submoduleMatrix) (hno : EmptyClosedUnionDimData X 𝓕) (h : HWCondition a Γ X) (hfin : ClosedCondition_2 a Γ X 𝓕)
    {subMembershipSubalgebra setInProof_3 : Set A → Prop}
    (hMem_43 : ∀ S, subMembershipSubalgebra S → ∀ γ ∈ Γ, subMembershipSubalgebra (a γ '' S))
    (hInrBoundIff : ∀ S', setInProof_3 S' ↔ ∃ S, subMembershipSubalgebra S ∧ S' = inrBound a Γ S) (hs : ClosedConditionIsLeastCondition X 𝓕 subMembershipSubalgebra) {W : Set A}
    (hW : Subvariety X 𝓕 W) : defect X 𝓕' setInProof_3 (inrBound a Γ W) = defect X 𝓕 subMembershipSubalgebra W := by
  have indepInProof_42 := wSubsetX hW.1
  have hsetImpl : {n | ∃ S', setInProof_3 S' ∧ inrBound a Γ W ⊆ S' ∧ dim X 𝓕' S' = n} =
      {n | ∃ S, subMembershipSubalgebra S ∧ W ⊆ S ∧ dim X 𝓕 S = n} := by
    ext n
    constructor
    · rintro ⟨S', hS', hSInProof_2, rfl⟩
      obtain ⟨S, hS, rfl⟩ := (hInrBoundIff S').1 hS'
      have hCNeAdd := hs.1 S hS
      obtain ⟨γ, hγ, hBallMembership_2⟩ :=
        zInclusion n1 hno hfin hW hCNeAdd.1 ((wInclusion h indepInProof_42).trans hSInProof_2)
      exact ⟨a γ '' S, hMem_43 S hS γ hγ, hBallMembership_2, by
        rw [dimIdentity_8 h hfin hγ (wSubsetX hCNeAdd.1), dimIdentity_2 hcl' n1 hno h hfin hCNeAdd]⟩
    · rintro ⟨S, hS, hBallMembership_2, rfl⟩
      exact ⟨inrBound a Γ S, (hInrBoundIff _).2 ⟨S, hS, rfl⟩, inrBoundInclusion hBallMembership_2,
        dimIdentity_2 hcl' n1 hno h hfin (hs.1 S hS)⟩
  unfold defect
  rw [hsetImpl, dimIdentity_2 hcl' n1 hno h hfin hW]

end SiegelModularVarieties.F

theorem SiegelModularVarieties.F.submoduleMatrix_54 : SiegelModularVarieties.F.submoduleMatrix → SiegelModularVarieties.F.SubgroupClosedCondition := by
  intro n1 A G _ a Γ X 𝓕 𝓕' subMembershipSubalgebra setInProof_3 hno h hfin hcl' hMem_43 hInrBoundIff hs
  have hempty' : ClosedImpl X 𝓕' ∅ := (hcl' ∅).2 ⟨hno.empty, emptyIdentity_2⟩
  have hClosedIdentity : ∀ Y Z, ClosedImpl X 𝓕' Y → ClosedImpl X 𝓕' Z → ClosedImpl X 𝓕' (Y ∪ Z) := fun Y Z hY hZImpl => by
    rw [hcl'] at hY hZImpl ⊢
    exact ⟨hno.union _ _ hY.1 hZImpl.1, by rw [unionIdentity_4, hY.2, hZImpl.2]⟩
  have hX : chains X 𝓕' X = chains X 𝓕 X :=
    monotoneIdentity hcl' n1 hno h hfin (inrBoundSubsetX h subset_rfl)
  refine ⟨⟨hempty', hClosedIdentity, fun 𝒞 hNeInProof h𝒞 => hno.wf 𝒞 hNeInProof fun Y hY => ((hcl' Y).1 (h𝒞 Y hY)).1,
    hX ▸ hno.bdd⟩, fun W hW => closedCondition_11 hcl' n1 hno h hfin hW, hX, ?_, ?_⟩
  · refine ⟨fun S' hS' => ?_, fun W' hW' => ?_⟩
    · obtain ⟨S, hS, rfl⟩ := (hInrBoundIff S').1 hS'
      exact closedCondition_11 hcl' n1 hno h hfin (hs.1 S hS)
    · obtain ⟨Y, hY, rfl⟩ := closedConditionIdentity hcl' n1 hno h hfin hW'
      obtain ⟨S, ⟨hS, hRangeIffAeval⟩, hIsLeastSubsetS⟩ := hs.2 Y hY
      refine ⟨inrBound a Γ S, ⟨(hInrBoundIff _).2 ⟨S, hS, rfl⟩, inrBoundInclusion hRangeIffAeval⟩, ?_⟩
      rintro S' ⟨hS', hSInProof_5⟩
      obtain ⟨T, hT, rfl⟩ := (hInrBoundIff S').1 hS'
      have isometryInProof_8 : T ⊆ X := wSubsetX (hs.1 T hT).1
      obtain ⟨γ, hγ, logInProof_158⟩ := zInclusion n1 hno hfin hY (hs.1 T hT).1
        ((wInclusion h (wSubsetX hY.1)).trans hSInProof_5)
      calc inrBound a Γ S ⊆ inrBound a Γ (a γ '' T) := inrBoundInclusion (hIsLeastSubsetS ⟨hMem_43 T hT γ hγ, logInProof_158⟩)
        _ = inrBound a Γ T := subsetAntisymmMulMemEq h hγ isometryInProof_8
  · intro hopt V' hV'
    obtain ⟨V, hV, rfl⟩ := closedConditionIdentity hcl' n1 hno h hfin hV'
    refine ((hopt V hV).image (inrBound a Γ)).subset ?_
    rintro W' ⟨hW', hWInProof_6, hmax⟩
    obtain ⟨W, hW, hWV, rfl⟩ := closedConditionIdentity_2 hcl' n1 hno h hfin hW' hV.1 hWInProof_6
    refine ⟨W, ⟨hW, hWV, fun U hU hWU hUV => ?_⟩, rfl⟩
    have := hmax (inrBound a Γ U) (closedCondition_11 hcl' n1 hno h hfin hU)
      (ltOfLeOfNeMonotone n1 hno h hfin hW hU hWU) (inrBoundInclusion hUV)
    rwa [dimHSEq hcl' n1 hno h hfin hMem_43 hInrBoundIff hs hW,
      dimHSEq hcl' n1 hno h hfin hMem_43 hInrBoundIff hs hU] at this
