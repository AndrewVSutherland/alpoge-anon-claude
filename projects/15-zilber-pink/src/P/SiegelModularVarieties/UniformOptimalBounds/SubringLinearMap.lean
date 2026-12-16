import Mathlib
import P.SiegelModularVarieties.UniformOptimalBounds.HImageDisjoint
import P.SiegelModularVarieties.SiegelComplexStructures.ClosedIff
import P.SiegelModularVarieties.UniformOptimalBounds.ClosedConditionEqDim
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
    {Γ : Subgroup (submoduleAddSubmonoid g)} (hΓ : adjoinLeSubmodule g M ≤ Γ) {D : Set (Pt g)} (hD : D ⊆ pNeEval g) :
    fixedFieldMemIcc Γ (fixedFieldMemIcc (adjoinLeSubmodule g M) D) = fixedFieldMemIcc Γ D := by
  ext
  constructor
  · rintro ⟨γ, hγ, _, ⟨δ, hδ, τ, hτ, rfl⟩, rfl⟩
    exact ⟨γ * δ, mul_mem hγ (hΓ hδ), τ, hτ, (arithmeticActionIdentity_12 hL2 γ δ (hD hτ)).symm⟩
  · rintro ⟨γ, hγ, τ, hτ, rfl⟩
    exact ⟨γ, hγ, τ, ⟨1, one_mem _, τ, hτ, (arithmeticActionEqLinearMap hL2 τ).symm⟩, rfl⟩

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
    (hl : MatrixZModCondition g M 𝒯) {Γ : Subgroup (submoduleAddSubmonoid g)} (hΓ : adjoinLeSubmodule g M ≤ Γ) (S' : Set (Pt g)) :
    ArithmeticActionCondition Γ S' ↔ ∃ S, ArithmeticActionCondition (adjoinLeSubmodule g M) S ∧ S' = F.inrBound (fun (γ : submoduleAddSubmonoid g) τ => arithmeticActionImpl γ.1 τ) Γ S := by
  have hdom : ∀ 𝔥 : Lie g, existsSurjectiveMapRingHom 𝔥 ⊆ pNeEval g := fun _ _ h => h.1
  constructor
  · rintro ⟨𝔥, hNeInProof, rfl⟩
    exact ⟨fixedFieldMemIcc (adjoinLeSubmodule g M) (existsSurjectiveMapRingHom 𝔥), ⟨𝔥, hNeInProof, rfl⟩, (idealIdentityMulMemEq hL2 hl hΓ (hdom 𝔥)).symm⟩
  · rintro ⟨_, ⟨𝔥, hNeInProof, rfl⟩, rfl⟩
    exact ⟨𝔥, hNeInProof, idealIdentityMulMemEq hL2 hl hΓ (hdom 𝔥)⟩

open SiegelOptimalBounds SiegelOptimalBounds.U in
theorem subIdentity_179 (x : SiegelOptimalBounds.subgroupRingAut) (valuationSubringMembership : SubmoduleCondition_9) (polynomialMvPolynomial : MatrixPosSemidefCondition) (leSupLeftLeRflMem : ClosedSubgroupCondition) (nm : SubgroupFiniteIndexCondition) (int : MvPolynomialTopCondition) {M M' : ℕ} (l : subringInProof g M)
    (l' : subringInProof g M') (d : M ∣ M') {W V' : Set (Pt g)} (hW : Sub M W) (hV : ClosedImpl (univSubgroup M') V' ∨ V' = W)
    (h : W ⊆ fixedFieldMemIcc (adjoinLeSubmodule g M) V') : ∃ W', Sub M' W' ∧ W' ⊆ V' ∧ fixedFieldMemIcc (adjoinLeSubmodule g M) W' = W ∧ zilberPinkConjectureEqToL M' W' = zilberPinkConjectureEqToL M W ∧
      differentiableOnGtEval M' W' = differentiableOnGtEval M W := by
  obtain ⟨a1, -, -, -, -, a2, -⟩ := x.submoduleMatrix_17 g M _ l.1
  obtain ⟨b1Impl, -, b2Impl, -, b3Impl, b4Impl, -⟩ := x.submoduleMatrix_17 g M' _ l'.1
  choose ι hι using (int g M M' l'.1.1 (dvd_trans (by norm_num) l.1.2.1) d).1
  have le : adjoinLeSubmodule g M' ≤ adjoinLeSubmodule g M := fun γ hγ => (a1 γ).2 fun τ hτ => ((b1Impl γ).1 hγ τ hτ).imp fun s hs =>
    ⟨hs.1, funext fun c => by rw [hι, hs.2, Pi.smul_apply, Pi.smul_apply, hι]⟩
  have st := SiegelModularVarieties.QuotientGroupMkOutEqMulTheory.closedIff x.coeffX x.submoduleMatrix_17 x.subgroupInProof_21 valuationSubringMembership polynomialMvPolynomial leSupLeftLeRflMem nm g
  have m := x.coeffX_7 g M' _ l'.1
  exact F.closedConditionEqDim_3 (a := fun (γ : submoduleAddSubmonoid g) τ => arithmeticActionImpl γ.1 τ) x.submoduleMatrix_13 (x.coeffX_2 _ _ _ _ _ m).1
    (fun τ hτ => ⟨arithmeticActionEqLinearMap x.coeffX τ, fun γ _ => ⟨arithmeticActionMembership x.coeffX γ hτ, fun δ _ => arithmeticActionIdentity_12 x.coeffX δ γ hτ⟩⟩)
    (fun W hW => ⟨arithmeticActionIdentity_39 x.coeffX b2Impl b4Impl _ hW, fun γ _ => b3Impl γ W hW⟩)
    (fun W => ((and_iff_left_of_imp (a2 W)).symm.trans (st M _ l.1 _ le_rfl W).symm).trans (st M' _ l'.1 _ le W))
    (fun S hS γ _ => (x.coeffX_9 g M' _ l'.1).2.1 S hS γ) (inrBoundIff x.coeffX l'.1 le)
    (x.subIff_5 _ _ _ _ _ _ _ _ _ m (x.coeffX_12 g M' _ l'.1 l'.2)).1 hW hV h

open SiegelOptimalBounds SiegelOptimalBounds.U in
theorem _root_.SiegelOptimalBounds.U.SubringSubCondition.subringLinearMap (x : SiegelOptimalBounds.subgroupRingAut) (valuationSubringMembership : SubmoduleCondition_9) (polynomialMvPolynomial : MatrixPosSemidefCondition) (leSupLeftLeRflMem : ClosedSubgroupCondition) (nm : SubgroupFiniteIndexCondition) : SubringCondition_7 :=
  fun int g M _ V l l' d hV => (subIdentity_179 x valuationSubringMembership polynomialMvPolynomial leSupLeftLeRflMem nm int l l' d hV (.inr rfl)
    ((x.submoduleMatrix_17 g M _ l.1).2.2.2.2.2.1 V hV.1).ge).imp fun _ h => ⟨h.1, h.2.2⟩

end SiegelModularVarieties.QuotientGroupMkOutEqMulTheory
