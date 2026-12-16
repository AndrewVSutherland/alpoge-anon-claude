import Mathlib
import P.SiegelModularVarieties.SiegelComplexStructures.SliceLie
import P.SiegelModularVarieties.SiegelComplexStructures.ContainsSpecialLinearCardCondition
set_option autoImplicit false

open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace SiegelModularVarieties.QuotientGroupMkOutEqMulTheory

variable {g : ℕ}

private theorem mulIdentity_12 (A B : matrixSymplecticGroup g ℤ) : derivationInProof (A * B) = derivationInProof A * derivationInProof B := by
  simpa [derivationInProof] using Matrix.map_mul (L := A) (M := B) (f := Int.castRingHom ℚ)

private theorem arithmeticActionEqLinearMap (hL2 : TendstoFilterCondition) (τ : Pt g) : arithmeticActionImpl (1 : submoduleAddSubmonoid g).1 τ = τ := by
  rw [(hL2 g).1, show derivationInProof ((1 : submoduleAddSubmonoid g) : matrixSymplecticGroup g ℤ) = 1 by simp [derivationInProof]]
  exact ((hL2 g).2.2.1 τ).1

private theorem arithmeticActionMembership (hL2 : TendstoFilterCondition) (γ : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) :
    arithmeticActionImpl γ.1 τ ∈ pNeEval g := by
  obtain ⟨hq, hspImpl, -, hα⟩ := hL2 g
  rw [hq]
  exact ((hα _ (hspImpl γ).1).2 τ hτ).1

private theorem arithmeticActionIdentity_12 (hL2 : TendstoFilterCondition) (δ γ : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) :
    arithmeticActionImpl (δ * γ).1 τ = arithmeticActionImpl δ.1 (arithmeticActionImpl γ.1 τ) := by
  obtain ⟨hq, hspImpl, -, hα⟩ := hL2 g
  simp only [hq]
  rw [show (δ * γ).1 = δ.1 * γ.1 from rfl, mulIdentity_12]
  exact ((hα _ (hspImpl γ).1).2 τ hτ).2.2 _ (hspImpl δ).1

private theorem arithmeticActionIdentity_28 (hL2 : TendstoFilterCondition) (γ : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) :
    arithmeticActionImpl (-γ.1) τ = arithmeticActionImpl γ.1 τ := by
  obtain ⟨hq, hspImpl, h1, hα⟩ := hL2 g
  have hm : (-1 : matrixSymplecticGroup g ℚ) ∈ symplecticGroup (Fin g) ℚ :=
    SymplecticGroup.neg_mem (one_mem _)
  have e : derivationInProof (-γ.1) = -1 * derivationInProof γ.1 := by
    rw [neg_one_mul]
    exact Matrix.map_neg _ Int.cast_neg _
  rw [hq, hq, e, ((hα _ (hspImpl γ).1).2 τ hτ).2.2 _ hm]
  exact (h1 _).2

private theorem idealIdentityMulMemEq (hL2 : TendstoFilterCondition) {M : ℕ} {𝒯 : Finset (Finset (toLexInProof g M))} (hl : MatrixZModCondition g M 𝒯)
    {Γ : Subgroup (submoduleAddSubmonoid g)} (hΓ : Over Γ M) {D : Set (Pt g)} (hD : D ⊆ pNeEval g) :
    fixedFieldMemIcc Γ (fixedFieldMemIcc (adjoinLeSubmodule g M) D) = fixedFieldMemIcc Γ D := by
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hl
  have h2 : (M : ℤ) ∣ ((2 * M : ℕ) : ℤ) := ⟨2, by push_cast; ring⟩
  ext τ
  constructor
  · rintro ⟨γ, hγ, τ₁, ⟨s, hs, τ', hτ', rfl⟩, rfl⟩
    rcases hB.idealIdentity_2 s hs with h | h
    · refine ⟨γ * s, Γ.mul_mem hγ (hΓ s fun i j => h2.trans (h i j)), τ', hτ', ?_⟩
      exact (arithmeticActionIdentity_12 hL2 γ s (hD hτ')).symm
    · let t : submoduleAddSubmonoid g := ⟨-s.1, SymplecticGroup.neg_mem s.2⟩
      have ht : t ∈ Γ := hΓ t fun i j => by
        have e : (t.1 - 1) i j = -((s.1 - -1) i j) := by
          show (-s.1 - 1) i j = -((s.1 - -1) i j)
          simp only [Matrix.sub_apply, Matrix.neg_apply]
          ring
        rw [e]
        exact dvd_neg.2 (h2.trans (h i j))
      refine ⟨γ * t, Γ.mul_mem hγ ht, τ', hτ', ?_⟩
      rw [arithmeticActionIdentity_12 hL2 γ t (hD hτ')]
      exact congrArg (arithmeticActionImpl γ.1) (arithmeticActionIdentity_28 hL2 s (hD hτ')).symm
  · rintro ⟨γ, hγ, τ', hτ', rfl⟩
    exact ⟨γ, hγ, τ', ⟨1, (adjoinLeSubmodule g M).one_mem, τ', hτ', (arithmeticActionEqLinearMap hL2 τ').symm⟩, rfl⟩

private theorem arithmeticActionIdentity_39 (hL2 : TendstoFilterCondition) {M : ℕ} (hst : (adjoinLeSubmodule g M).FiniteIndex)
    (hinv : ∀ W, ClosedImpl (univSubgroup M) W → fixedFieldMemIcc (adjoinLeSubmodule g M) W = W) (Γ : Subgroup (submoduleAddSubmonoid g))
    {W : Set (Pt g)} (hW : ClosedImpl (univSubgroup M) W) :
    {Y | ∃ γ ∈ Γ, Y = (fun τ => arithmeticActionImpl γ.1 τ) '' W}.Finite := by
  have hWs : W ⊆ pNeEval g := by
    obtain ⟨T, -, rfl⟩ := hW
    exact fun τ h => h.1
  have sub : ∀ s ∈ adjoinLeSubmodule g M, (fun τ => arithmeticActionImpl s.1 τ) '' W ⊆ W := by
    rintro s hs _ ⟨τ, hτ, rfl⟩
    rw [← hinv W hW]
    exact ⟨s, hs, τ, hτ, rfl⟩
  have eq : ∀ s ∈ adjoinLeSubmodule g M, (fun τ => arithmeticActionImpl s.1 τ) '' W = W := by
    intro s hs
    refine subset_antisymm (sub s hs) fun τ hτ =>
      ⟨arithmeticActionImpl (s⁻¹).1 τ, sub _ (inv_mem hs) ⟨τ, hτ, rfl⟩, ?_⟩
    show arithmeticActionImpl s.1 (arithmeticActionImpl (s⁻¹).1 τ) = τ
    rw [← arithmeticActionIdentity_12 hL2 s s⁻¹ (hWs hτ), mul_inv_cancel, arithmeticActionEqLinearMap hL2]
  have := hst
  refine (Set.finite_range fun q : submoduleAddSubmonoid g ⧸ adjoinLeSubmodule g M => (fun τ => arithmeticActionImpl q.out.1 τ) '' W).subset ?_
  rintro _ ⟨γ, -, rfl⟩
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul (adjoinLeSubmodule g M) γ
  refine ⟨(γ : submoduleAddSubmonoid g ⧸ adjoinLeSubmodule g M), ?_⟩
  simp only [hs]
  conv_rhs => rw [← eq s s.2]
  rw [Set.image_image]
  exact Set.image_congr fun τ hτ => arithmeticActionIdentity_12 hL2 γ s (hWs hτ)

private theorem inrBoundIff (hL2 : TendstoFilterCondition) {M : ℕ} {𝒯 : Finset (Finset (toLexInProof g M))}
    (hl : MatrixZModCondition g M 𝒯) {Γ : Subgroup (submoduleAddSubmonoid g)} (hΓ : Over Γ M) (S' : Set (Pt g)) :
    ArithmeticActionCondition Γ S' ↔ ∃ S, ArithmeticActionCondition (adjoinLeSubmodule g M) S ∧ S' = F.inrBound (fun (γ : submoduleAddSubmonoid g) τ => arithmeticActionImpl γ.1 τ) Γ S := by
  have hdom : ∀ 𝔥 : Lie g, existsSurjectiveMapRingHom 𝔥 ⊆ pNeEval g := fun _ _ h => h.1
  constructor
  · rintro ⟨𝔥, hNeInProof, rfl⟩
    exact ⟨fixedFieldMemIcc (adjoinLeSubmodule g M) (existsSurjectiveMapRingHom 𝔥), ⟨𝔥, hNeInProof, rfl⟩, (idealIdentityMulMemEq hL2 hl hΓ (hdom 𝔥)).symm⟩
  · rintro ⟨_, ⟨𝔥, hNeInProof, rfl⟩, rfl⟩
    exact ⟨𝔥, hNeInProof, idealIdentityMulMemEq hL2 hl hΓ (hdom 𝔥)⟩

end SiegelModularVarieties.QuotientGroupMkOutEqMulTheory

theorem SiegelModularVarieties.QuotientGroupMkOutEqMulTheory.coefficientNormSubmoduleMatrix_6 : SiegelModularVarieties.coefficientNormImpl → SiegelModularVarieties.TendstoFilterCondition → SiegelModularVarieties.LieSubmoduleSubmoduleCondition_3 → SiegelModularVarieties.submoduleMatrix_4 → SiegelModularVarieties.CharZeroCardCondition → SiegelModularVarieties.LieSubmoduleSubmoduleCondition_6 → SiegelModularVarieties.F.ModelClosedConditionCondition → SiegelModularVarieties.F.submoduleMatrix → SiegelModularVarieties.F.submoduleMatrix_16 → SiegelModularVarieties.F.SubgroupClosedCondition → SiegelModularVarieties.LieArithmeticActionCondition → SiegelModularVarieties.SubgroupOverCondition_2 → SiegelModularVarieties.SubgroupOverCondition_3 := by
  intro hL1Impl hL2 frameInProof_16 hA2 conjInProof_5 hLie hMulDistinct_2 hN1 hN2 hQ hCls hConj_3 g M 𝒯 hl Γ hΓ hS0 hadmissible_2
  obtain ⟨-, -, hfin, -, hclImpl, hinv, -, -⟩ := hA2 g M 𝒯 hl
  have hNoethImpl : F.EmptyClosedUnionDimData (pNeEval g) (univSubgroup M : Set (Pt g → ℂ)) :=
    (hMulDistinct_2 _ _ _ _ _ (conjInProof_5 g M 𝒯 hl)).1
  obtain ⟨hSymplecticGroup_10, hsub, hLeast_5, hRangeIdentity_6, hSymplecticGroup_9⟩ :=
    hQ (Pt g) (submoduleAddSubmonoid g) (fun γ τ => arithmeticActionImpl γ.1 τ) Γ (pNeEval g) (univSubgroup M) (formsImpl Γ)
      (ArithmeticActionCondition (adjoinLeSubmodule g M)) (ArithmeticActionCondition Γ) hNoethImpl
      (fun τ hτ => ⟨arithmeticActionEqLinearMap hL2 τ, fun γ _ => ⟨arithmeticActionMembership hL2 γ hτ, fun δ _ => arithmeticActionIdentity_12 hL2 δ γ hτ⟩⟩)
      (fun W hW => ⟨arithmeticActionIdentity_39 hL2 hfin hinv Γ hW, fun γ _ => hclImpl γ W hW⟩)
      (fun W => hConj_3 g M 𝒯 hl Γ hΓ W)
      (fun S hS γ _ => (hCls g M 𝒯 hl).2.1 S hS γ)
      (inrBoundIff hL2 hl hΓ) hS0
  have hSymplecticGroup_4 := (hLie g M 𝒯 hl).1
  refine ⟨⟨?_, hRangeIdentity_6.1, ?_, hRangeIdentity_6.2⟩, hSymplecticGroup_9 hadmissible_2,
    hN2 (Pt g) (pNeEval g) (formsImpl Γ) (ArithmeticActionCondition Γ) hSymplecticGroup_10 hRangeIdentity_6 (hSymplecticGroup_9 hadmissible_2)⟩
  · intro τ hτ
    obtain ⟨hNormalIdentity, hws, -⟩ := (frameInProof_16 g τ).2.2.2 hτ
    have h := hsub _ (hSymplecticGroup_4 ⊥ τ hNormalIdentity).1
    rw [hws] at h
    have e : {τ' | ∃ γ ∈ Γ, τ' = arithmeticActionImpl γ.1 τ} = fixedFieldMemIcc Γ (fixedFieldMemIcc (adjoinLeSubmodule g M) {τ}) := by
      rw [idealIdentityMulMemEq hL2 hl hΓ (Set.singleton_subset_iff.2 hτ)]
      ext x
      simp [fixedFieldMemIcc]
    rw [e]
    exact h
  · obtain ⟨τ₀, isSymmInProof_32⟩ := (hL1Impl g).2.2.2
    obtain ⟨-, -, 𝔰, hadm, hdom, hmdImpl⟩ := (frameInProof_16 g τ₀).2.2.2 isSymmInProof_32
    obtain ⟨hNormalIdentity, hFrame_113, -⟩ := (frameInProof_16 g τ₀).2.1 𝔰 hadm
    obtain ⟨hsvImpl, hdim⟩ := hSymplecticGroup_4 𝔰 τ₀ hNormalIdentity
    have hallImpl : fixedFieldMemIcc (adjoinLeSubmodule g M) (submoduleSubmodule 𝔰 τ₀) = pNeEval g := by
      rw [← hFrame_113, hdom]
      ext τ
      constructor
      · rintro ⟨γ, -, τ', hτ', rfl⟩
        exact arithmeticActionMembership hL2 γ hτ'
      · intro hτ
        exact ⟨1, (adjoinLeSubmodule g M).one_mem, τ, hτ, (arithmeticActionEqLinearMap hL2 τ).symm⟩
    rw [hallImpl] at hsvImpl hdim
    have hdim' : F.dim (pNeEval g) (univSubgroup M) (pNeEval g) = g * (g + 1) / 2 := hdim.trans hmdImpl
    have hg := ((hN1 _ _ _ hNoethImpl).2.2.2.2 _ hsvImpl).1
    rw [hdim'] at hg
    show IsGreatest (F.chains (pNeEval g) (formsImpl Γ) (pNeEval g)) _
    rw [hLeast_5]
    exact hg
