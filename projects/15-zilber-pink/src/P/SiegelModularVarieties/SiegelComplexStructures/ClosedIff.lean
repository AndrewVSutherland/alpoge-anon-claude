import Mathlib
import P.SiegelModularVarieties.SiegelComplexStructures.SliceLie
import P.SiegelModularVarieties.SiegelComplexStructures.MulGtMvPolynomial
set_option autoImplicit false

open Matrix Complex MvPolynomial

namespace SiegelModularVarieties
variable {g : ℕ}

private lemma arithmeticActionMembership_4 (hL : TendstoFilterCondition) (γ : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) :
    arithmeticActionImpl γ.1 τ ∈ pNeEval g := by
  obtain ⟨h1, h2, -, h4⟩ := hL g
  rw [h1]
  exact ((h4 _ (h2 γ).1).2 τ hτ).1

private lemma arithmeticActionIdentity_40 (hL : TendstoFilterCondition) (τ : Pt g) : arithmeticActionImpl (1 : submoduleAddSubmonoid g).1 τ = τ := by
  obtain ⟨h1, -, h3, -⟩ := hL g
  rw [h1]
  have h : derivationInProof (1 : submoduleAddSubmonoid g).1 = 1 := by simp [derivationInProof]
  rw [h]
  exact (h3 τ).1

private lemma arithmeticActionIdentity_43 (hL : TendstoFilterCondition) (a b : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) :
    arithmeticActionImpl (a * b).1 τ = arithmeticActionImpl a.1 (arithmeticActionImpl b.1 τ) := by
  obtain ⟨h1, h2, -, h4⟩ := hL g
  rw [h1, h1, h1]
  have hm : derivationInProof (a * b).1 = derivationInProof a.1 * derivationInProof b.1 := Matrix.map_mul (f := Int.castRingHom ℚ)
  rw [hm]
  exact ((h4 _ (h2 b).1).2 τ hτ).2.2 _ (h2 a).1

private lemma closedMembership_3 {ι : Type*} {𝓕 : Set (Pt g → ℂ)} (T : Set ι)
    (Z : ι → Set (Pt g)) (h : ∀ i ∈ T, ClosedImpl 𝓕 (Z i)) :
    ClosedImpl 𝓕 {τ ∈ pNeEval g | ∀ i ∈ T, τ ∈ Z i} := by
  choose S hS hZImpl using h
  refine ⟨⋃ i, ⋃ hi : i ∈ T, S i hi, ?_, ?_⟩
  · simp only [Set.iUnion_subset_iff]
    exact hS
  · ext τ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨hτ, hMulEqMvPowerSeries⟩
      refine ⟨hτ, ?_⟩
      rintro f ⟨i, hi, hf⟩
      have h' := hMulEqMvPowerSeries i hi
      rw [hZImpl i hi] at h'
      exact h'.2 f hf
    · rintro ⟨hτ, hf⟩
      refine ⟨hτ, fun i hi => ?_⟩
      rw [hZImpl i hi]
      exact ⟨hτ, fun f hf' => hf f ⟨i, hi, hf'⟩⟩

private lemma existsToFinsetImage {α β : Type*} [Nonempty α] (f : α → β)
    (h : (Set.range f).Finite) : ∃ s : Finset α, ∀ a, ∃ b ∈ s, f b = f a := by
  classical
  exact ⟨h.toFinset.image (Function.invFun f),
    fun a => ⟨Function.invFun f (f a), by simp, Function.invFun_eq ⟨a, rfl⟩⟩⟩

end SiegelModularVarieties

theorem SiegelModularVarieties.QuotientGroupMkOutEqMulTheory.closedIff : SiegelModularVarieties.TendstoFilterCondition → SiegelModularVarieties.submoduleMatrix_4 → SiegelModularVarieties.F.subgroupInProof_7 → SiegelModularVarieties.SubmoduleCondition_9 → SiegelModularVarieties.MatrixPosSemidefCondition → SiegelModularVarieties.ClosedSubgroupCondition → SiegelModularVarieties.SubgroupFiniteIndexCondition → ∀ g M 𝒯, MatrixZModCondition g M 𝒯 →
    ∀ Γ : Subgroup (submoduleAddSubmonoid g), adjoinLeSubmodule g M ≤ Γ → ∀ W, ClosedImpl (formsImpl Γ) W ↔ ClosedImpl (univSubgroup M) W ∧ fixedFieldMemIcc Γ W = W := by
  intro hL2 hA2 subgroupInProof_124 hsnInProof hTsubH hST2 hConj_2 g M 𝒯 hstabInProof Γ hΓ W
  obtain ⟨e, he, hfaImpl, hfb⟩ := mulGtMvPolynomial hL2 hsnInProof hA2 hTsubH g M 𝒯 hstabInProof
  obtain ⟨hstab, -, hfin, -, -, -, -, hHstab_4⟩ := hA2 g M 𝒯 hstabInProof
  constructor
  · rintro ⟨T, hT, rfl⟩
    refine ⟨?_, ?_⟩
    · have hsetImpl : {τ ∈ SiegelModularVarieties.pNeEval g | ∀ f ∈ T, f τ = 0} =
          {τ ∈ SiegelModularVarieties.pNeEval g | ∀ f ∈ T, τ ∈ {τ ∈ SiegelModularVarieties.pNeEval g | f τ ^ e = 0}} := by
        ext τ
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hτ, h⟩
          exact ⟨hτ, fun f hf => ⟨hτ, by rw [h f hf]; exact zero_pow he.ne'⟩⟩
        · rintro ⟨hτ, h⟩
          exact ⟨hτ, fun f hf => (pow_eq_zero_iff he.ne').mp (h f hf).2⟩
      rw [hsetImpl]
      refine SiegelModularVarieties.closedMembership_3 T _ fun f hf => ?_
      obtain ⟨k, hk⟩ := hT hf
      exact hST2 g M 𝒯 hstabInProof (2 * e * k) (fun τ => f τ ^ e) (hfaImpl Γ k f hΓ hk)
    · ext τ
      constructor
      · rintro ⟨γ, hγ, τ', ⟨hτ', h0⟩, rfl⟩
        refine ⟨SiegelModularVarieties.arithmeticActionMembership_4 hL2 γ hτ', fun f hf => ?_⟩
        obtain ⟨k, hk⟩ := hT hf
        rw [hk.inv γ hγ τ' hτ', h0 f hf, mul_zero]
      · intro hτ
        exact ⟨1, Γ.one_mem, τ, hτ, (SiegelModularVarieties.arithmeticActionIdentity_40 hL2 τ).symm⟩
  · rintro ⟨hW, hstabInProof_2⟩
    have hWs : W ⊆ SiegelModularVarieties.pNeEval g := by
      obtain ⟨T, -, rfl⟩ := hW
      exact fun τ hτ => hτ.1
    have := hfin
    obtain ⟨s, hs⟩ := SiegelModularVarieties.existsToFinsetImage
      (fun γ : Γ => (QuotientGroup.mk ((γ : SiegelModularVarieties.submoduleAddSubmonoid g)⁻¹) : SiegelModularVarieties.submoduleAddSubmonoid g ⧸ SiegelModularVarieties.adjoinLeSubmodule g M)) (Set.toFinite _)
    refine ⟨{f ∈ SiegelModularVarieties.formsImpl Γ | ∀ τ ∈ W, f τ = 0}, fun f hf => hf.1, ?_⟩
    ext τ₀
    refine ⟨fun h => ⟨hWs h, fun f hf => hf.2 τ₀ h⟩, ?_⟩
    rintro ⟨isSymmInProof_32, hallImpl⟩
    by_contra hLe_10
    obtain ⟨-, -, hav⟩ := (subgroupInProof_124 (SiegelModularVarieties.Pt g) (SiegelModularVarieties.toLexInProof g M) (SiegelModularVarieties.pNeEval g) (SiegelModularVarieties.spanBound M)).1 W hW
    obtain ⟨f, ⟨k, P, hP, -, rfl⟩, hfW, hfE⟩ :=
      hav (s.image fun γ : Γ => SiegelModularVarieties.arithmeticActionImpl (γ : SiegelModularVarieties.submoduleAddSubmonoid g).1 τ₀) (by
        intro τ hτ
        obtain ⟨γ, -, rfl⟩ := Finset.mem_image.mp hτ
        refine ⟨SiegelModularVarieties.arithmeticActionMembership_4 hL2 _ isSymmInProof_32, fun hAddEqEventually => hLe_10 ?_⟩
        rw [← hstabInProof_2]
        exact ⟨(γ : SiegelModularVarieties.submoduleAddSubmonoid g)⁻¹, Γ.inv_mem γ.2, _, hAddEqEventually, by
          rw [← SiegelModularVarieties.arithmeticActionIdentity_43 hL2 _ _ isSymmInProof_32, inv_mul_cancel, SiegelModularVarieties.arithmeticActionIdentity_40 hL2]⟩)
    obtain ⟨F, hF, hFMemDep⟩ := hConj_2 g Γ (SiegelModularVarieties.adjoinLeSubmodule g M) (e * k) _ hfin (hfb k P hP)
    have hFW : ∀ τ ∈ W, F τ = 0 := fun τ hτ => (hFMemDep τ (hWs hτ)).mpr ⟨1, Γ.one_mem, by
      rw [SiegelModularVarieties.arithmeticActionIdentity_40 hL2]
      exact (pow_eq_zero_iff (by omega)).mpr (hfW τ hτ)⟩
    obtain ⟨γ, hγ, h0⟩ := (hFMemDep τ₀ isSymmInProof_32).mp (hallImpl F ⟨hF, hFW⟩)
    have h0Impl := (pow_eq_zero_iff (by omega)).mp h0
    obtain ⟨γ', hHstab_5, hq⟩ := hs ⟨γ, hγ⟩
    have ht : γ * (γ' : SiegelModularVarieties.submoduleAddSubmonoid g)⁻¹ ∈ SiegelModularVarieties.adjoinLeSubmodule g M := by
      have h' := QuotientGroup.eq.mp hq
      simpa using (SiegelModularVarieties.adjoinLeSubmodule g M).inv_mem h'
    have hx := SiegelModularVarieties.arithmeticActionMembership_4 hL2 γ' isSymmInProof_32
    have aevalInProof_90 : SiegelModularVarieties.arithmeticActionImpl γ.1 τ₀ = SiegelModularVarieties.arithmeticActionImpl (γ * (γ' : SiegelModularVarieties.submoduleAddSubmonoid g)⁻¹).1 (SiegelModularVarieties.arithmeticActionImpl (γ' : SiegelModularVarieties.submoduleAddSubmonoid g).1 τ₀) := by
      rw [← SiegelModularVarieties.arithmeticActionIdentity_43 hL2 _ _ isSymmInProof_32, inv_mul_cancel_right]
    obtain ⟨c, hc0, hc⟩ := (hstab _).mp ht _ hx
    have hinv := (hHstab_4 k P hP).inv _ hx _ (SiegelModularVarieties.arithmeticActionMembership_4 hL2 _ hx) c hc
    have hNeInProof := hfE _ (Finset.mem_image_of_mem _ hHstab_5)
    beta_reduce at hinv hNeInProof
    rw [aevalInProof_90, hinv] at h0Impl
    exact hNeInProof ((mul_eq_zero.mp h0Impl).resolve_left (pow_ne_zero k hc0))

