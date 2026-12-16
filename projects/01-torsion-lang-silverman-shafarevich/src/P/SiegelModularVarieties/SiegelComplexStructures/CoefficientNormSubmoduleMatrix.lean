import Mathlib
import P.SiegelModularVarieties.SiegelComplexStructures.SliceLie
import P.SiegelModularVarieties.SiegelComplexStructures.ContainsSpecialLinearCardCondition
set_option autoImplicit false

noncomputable section
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace SiegelModularVarieties.QuotientGroupMkOutEqMulTheory
variable {g : ℕ}

private theorem arithmeticActionMembership_4 (hL2 : TendstoFilterCondition) (γ : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) :
    arithmeticActionImpl γ.1 τ ∈ pNeEval g := by
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  rw [h1]
  exact ((h4 _ (h2 γ).1).2 τ hτ).1

private theorem arithmeticActionIdentity_43 (hL2 : TendstoFilterCondition) (a b : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) :
    arithmeticActionImpl (a * b).1 τ = arithmeticActionImpl a.1 (arithmeticActionImpl b.1 τ) := by
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  have hq : derivationInProof (a * b).1 = derivationInProof a.1 * derivationInProof b.1 := by
    show (a.1 * b.1).map (Int.castRingHom ℚ) = a.1.map (Int.castRingHom ℚ) * b.1.map (Int.castRingHom ℚ)
    exact Matrix.map_mul
  rw [h1, h1, h1, hq, ((h4 _ (h2 b).1).2 τ hτ).2.2 _ (h2 a).1]

private theorem arithmeticActionIdentity_40 (hL2 : TendstoFilterCondition) (τ : Pt g) : arithmeticActionImpl (1 : submoduleAddSubmonoid g).1 τ = τ := by
  obtain ⟨h1, -, h3, -⟩ := hL2 g
  have hq : derivationInProof (1 : submoduleAddSubmonoid g).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [h1, hq, (h3 τ).1]

private theorem arithmeticActionIdentity_180 (hL2 : TendstoFilterCondition) {Γ : Subgroup (submoduleAddSubmonoid g)} {δ : submoduleAddSubmonoid g} (hδ : δ ∈ Γ)
    {D : Set (Pt g)} (hD : D ⊆ pNeEval g) : arithmeticActionImpl δ.1 '' fixedFieldMemIcc Γ D = fixedFieldMemIcc Γ D := by
  ext x
  constructor
  · rintro ⟨_, ⟨η, hη, y, hy, rfl⟩, rfl⟩
    exact ⟨δ * η, Γ.mul_mem hδ hη, y, hy, (arithmeticActionIdentity_43 hL2 δ η (hD hy)).symm⟩
  · rintro ⟨η, hη, y, hy, rfl⟩
    refine ⟨arithmeticActionImpl (δ⁻¹ * η).1 y, ⟨δ⁻¹ * η, Γ.mul_mem (Γ.inv_mem hδ) hη, y, hy, rfl⟩, ?_⟩
    rw [← arithmeticActionIdentity_43 hL2 _ _ (hD hy), mul_inv_cancel_left]

private theorem arithmeticActionIdentity_175 (hL2 : TendstoFilterCondition) {Γ : Subgroup (submoduleAddSubmonoid g)} (hΓ : Γ.Normal) (γ : submoduleAddSubmonoid g)
    {D : Set (Pt g)} (hD : D ⊆ pNeEval g) : fixedFieldMemIcc Γ D = arithmeticActionImpl γ⁻¹.1 '' fixedFieldMemIcc Γ (arithmeticActionImpl γ.1 '' D) := by
  ext x
  constructor
  · rintro ⟨η, hη, y, hy, rfl⟩
    refine ⟨arithmeticActionImpl (γ * η * γ⁻¹).1 (arithmeticActionImpl γ.1 y),
      ⟨γ * η * γ⁻¹, hΓ.conj_mem η hη γ, arithmeticActionImpl γ.1 y, ⟨y, hy, rfl⟩, rfl⟩, ?_⟩
    rw [← arithmeticActionIdentity_43 hL2 _ _ (hD hy), ← arithmeticActionIdentity_43 hL2 _ _ (hD hy)]
    congr 2
    group
  · rintro ⟨_, ⟨η, hη, _, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    refine ⟨γ⁻¹ * η * γ, by simpa using hΓ.conj_mem η hη γ⁻¹, y, hy, ?_⟩
    rw [← arithmeticActionIdentity_43 hL2 _ _ (hD hy), ← arithmeticActionIdentity_43 hL2 _ _ (hD hy), mul_assoc]

private theorem arithmeticActionIdentity_164 (hL2 : TendstoFilterCondition) {Γ : Subgroup (submoduleAddSubmonoid g)} {ρ ρ' : submoduleAddSubmonoid g}
    (h : (QuotientGroup.mk ρ : submoduleAddSubmonoid g ⧸ Γ) = QuotientGroup.mk ρ') {D : Set (Pt g)} (hD : D ⊆ pNeEval g) :
    arithmeticActionImpl ρ.1 '' fixedFieldMemIcc Γ D = arithmeticActionImpl ρ'.1 '' fixedFieldMemIcc Γ D := by
  have hδ : ρ⁻¹ * ρ' ∈ Γ := QuotientGroup.eq.1 h
  have hO : fixedFieldMemIcc Γ D ⊆ pNeEval g := by
    rintro _ ⟨η, -, y, hy, rfl⟩
    exact arithmeticActionMembership_4 hL2 η (hD hy)
  calc arithmeticActionImpl ρ.1 '' fixedFieldMemIcc Γ D = arithmeticActionImpl ρ.1 '' (arithmeticActionImpl (ρ⁻¹ * ρ').1 '' fixedFieldMemIcc Γ D) := by
        rw [arithmeticActionIdentity_180 hL2 hδ hD]
    _ = arithmeticActionImpl (ρ * (ρ⁻¹ * ρ')).1 '' fixedFieldMemIcc Γ D := by
        rw [Set.image_image]
        exact Set.image_congr fun x hx => (arithmeticActionIdentity_43 hL2 _ _ (hO hx)).symm
    _ = arithmeticActionImpl ρ'.1 '' fixedFieldMemIcc Γ D := by rw [mul_inv_cancel_left]

private theorem continuousOnGtEval {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (toLexInProof g M))}
    (hB : Base g M c 𝒯) (P : MvPolynomial (toLexInProof g M) ℂ) :
    ContinuousOn (fun τ : Pt g => eval (spanBound M τ) P) (pNeEval g) := by
  have h : ContinuousOn (fun τ : Pt g => spanBound M τ) (pNeEval g) :=
    continuousOn_pi.2 fun i => (hB.differentiableAtGtTop i).continuousOn
  exact (MvPolynomial.continuous_eval P).comp_continuousOn h

end SiegelModularVarieties.QuotientGroupMkOutEqMulTheory

open SiegelModularVarieties SiegelModularVarieties.QuotientGroupMkOutEqMulTheory

theorem SiegelModularVarieties.QuotientGroupMkOutEqMulTheory.coefficientNormSubmoduleMatrix_4 : SiegelModularVarieties.coefficientNormImpl → SiegelModularVarieties.TendstoFilterCondition → SiegelModularVarieties.LieSubmoduleSubmoduleCondition → SiegelModularVarieties.LieSubmoduleSubmoduleCondition_3 → SiegelModularVarieties.SymplecticGroupSubDepCondition → SiegelModularVarieties.LieClosureCondition → SiegelModularVarieties.RelBoundSubmoduleSubmoduleCondition_2 → SiegelModularVarieties.submoduleMatrix_4 → SiegelModularVarieties.LieSubmoduleSubmoduleCondition_6 → SiegelModularVarieties.F.subgroupInProof_7 → SiegelModularVarieties.LieValuationPrimesCondition_2 → SiegelModularVarieties.powerSeries → SiegelModularVarieties.LieArithmeticActionCondition → SiegelModularVarieties.subalgebraPowerSeries := by
  intro hL1Impl hL2 _ frameInProof_16 frameInProof_20 hCoefficientNormIdentity_2 frameInProof_113 hA2 hLie subgroupInProof_124 frameInProof_35 hT0Impl hCls g M 𝒯 hl hMem_20
  obtain ⟨hM, -, c, c', -, hc', hcc, -, hred, -, hB⟩ := id hl
  obtain ⟨hstab, hnormal, injectiveIndex_3, hNeInProof, -, hColMembership, -, -⟩ := hA2 g M 𝒯 hl
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  have hLie_3 : ∀ 𝔥 : Lie g, existsSurjectiveMapRingHom 𝔥 ⊆ pNeEval g := fun _ _ hx => hx.1
  have hdefImpl : ∀ 𝔥 : Lie g, F.MvPolynomialIsHomogeneousCondition_9 (spanBound M) F.AlgebraicNumbersImpl (fixedFieldMemIcc (adjoinLeSubmodule g M) (existsSurjectiveMapRingHom 𝔥)) := by
    intro 𝔥
    refine (subgroupInProof_124 (Pt g) (toLexInProof g M) (pNeEval g) (spanBound M)).2 F.AlgebraicNumbersImpl _ {x ∈ fixedFieldMemIcc (adjoinLeSubmodule g M) (existsSurjectiveMapRingHom 𝔥) | FiniteDimensionalStarCondition x}
      (fun x hx => hx.1) (fun x hx => ⟨hNeInProof x hx.2.1, fun c₀ c => (hT0Impl g M hM hMem_20).2 x hx.2 c₀ c⟩) ?_
    rintro f ⟨k, P, -, -, rfl⟩ hf _ ⟨γ, hγ, τ', hτ', rfl⟩
    obtain ⟨hFrame_107, hAdm, hdom⟩ := (frameInProof_16 g τ').1 𝔥 hτ'
    have hclos := hCoefficientNormIdentity_2 g hFrame_107 τ' hAdm
    rw [hdom] at hclos
    have hact : arithmeticActionImpl γ.1 = castToBlocks (derivationInProof γ.1) := funext (h1 γ.1)
    have hcont : ContinuousOn (fun x => eval (spanBound M (arithmeticActionImpl γ.1 x)) P) (pNeEval g) := by
      rw [hact]
      exact (SiegelModularVarieties.QuotientGroupMkOutEqMulTheory.continuousOnGtEval hB P).comp ((h4 _ (h2 γ).1).1)
        fun x hx => ((h4 _ (h2 γ).1).2 x hx).1
    have hZImpl : {x ∈ existsSurjectiveMapRingHom 𝔥 | FiniteDimensionalStarCondition x} ⊆ pNeEval g := fun x hx => hx.1.1
    have hmem := ContinuousWithinAt.mem_closure_image ((hcont τ' (hLie_3 𝔥 hτ')).mono hZImpl) hclos
    have hsub : (fun x => eval (spanBound M (arithmeticActionImpl γ.1 x)) P) '' {x ∈ existsSurjectiveMapRingHom 𝔥 | FiniteDimensionalStarCondition x} ⊆ {0} := by
      rintro _ ⟨x, ⟨hx, hnormalInProof⟩, rfl⟩
      refine hf (arithmeticActionImpl γ.1 x) ⟨⟨γ, hγ, x, hx, rfl⟩, ?_⟩
      rw [hact]
      exact ((frameInProof_20 g _ (h2 γ).1).2.1 x hx.1).2.2 hnormalInProof
    have h0 := closure_mono hsub hmem
    rw [closure_singleton] at h0
    exact h0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  ·
    obtain ⟨τ₀, isSymmInProof_32⟩ := ((hL1Impl g).2.2.2 : (pNeEval g).Nonempty)
    obtain ⟨𝔰, -, hdom, -⟩ := ((frameInProof_16 g τ₀).2.2.2 isSymmInProof_32).2.2
    refine ⟨𝔰, hdom ▸ ⟨τ₀, isSymmInProof_32⟩, ?_⟩
    rw [hdom]
    exact (hColMembership _ ⟨∅, Set.empty_subset _, by ext τ; simp⟩).symm
  · rintro _ ⟨𝔥, ⟨τ₀, isSymmInProof_32⟩, rfl⟩
    refine ⟨?_, hdefImpl 𝔥⟩
    obtain ⟨lieInProof_140, hAdm, hdom⟩ := (frameInProof_16 g τ₀).1 𝔥 isSymmInProof_32
    obtain ⟨ofPowerSeriesInProof_2, hws, -⟩ := (frameInProof_16 g τ₀).2.1 lieInProof_140 hAdm
    have h := ((hLie g M 𝒯 hl).1 lieInProof_140 τ₀ ofPowerSeriesInProof_2).1
    rw [← hws, hdom] at h
    exact h
  · exact fun p hp => ((hCls g M 𝒯 hl).2.2 p hp).1
  · intro σ hσ p hp
    obtain ⟨p', u, hmarkImpl, hconj⟩ := (hT0Impl g M hM hMem_20).1 σ hσ p hp
    refine ⟨p', hconj, ?_⟩
    show dim (univSubgroup M) (lieMvPolynomial M p') = dim (univSubgroup M) (lieMvPolynomial M p)
    rw [((hCls g M 𝒯 hl).2.2 p' hmarkImpl.tgt).2.1, ((hCls g M 𝒯 hl).2.2 p hp).2.1]
    exact (frameInProof_35 g σ p p' u hmarkImpl).1
  · intro N
    have hc : 0 < c := lt_of_lt_of_le hc' hcc
    have := injectiveIndex_3
    let T : Lie g → submoduleAddSubmonoid g ⧸ adjoinLeSubmodule g M → Set (Set (Pt g)) := fun 𝔩 q =>
      {S | ∃ ρ : submoduleAddSubmonoid g, (QuotientGroup.mk ρ : submoduleAddSubmonoid g ⧸ adjoinLeSubmodule g M) = q ∧ S = arithmeticActionImpl ρ.1 '' fixedFieldMemIcc (adjoinLeSubmodule g M) (existsSurjectiveMapRingHom 𝔩)}
    have hT : ∀ 𝔩 q, (T 𝔩 q).Finite := by
      refine fun 𝔩 q => Set.Subsingleton.finite ?_
      rintro _ ⟨ρ, hρ, rfl⟩ _ ⟨ρ', hLamBound_4, rfl⟩
      exact SiegelModularVarieties.QuotientGroupMkOutEqMulTheory.arithmeticActionIdentity_164 hL2 (hρ.trans hLamBound_4.symm) (hLie_3 𝔩)
    refine ((frameInProof_113 g c N hc).biUnion fun 𝔩 _ => Set.finite_iUnion fun q => hT 𝔩 q).subset ?_
    rintro _ ⟨-, 𝔥, τ, hAdm, existsMemOfMeasureNeZeroOfAe, rfl⟩
    obtain ⟨γ, hγ⟩ := hred τ hAdm.1
    have hα := (h2 γ).1
    obtain ⟨lieInProof_140, hSubsetAdjoinIdentity⟩ := (frameInProof_20 g _ hα).1 𝔥
    obtain ⟨-, hFrame_84, hτ⟩ := (frameInProof_20 g _ hα).2.2 𝔥 lieInProof_140 hSubsetAdjoinIdentity
    obtain ⟨-, -, hHnormal, argumentInProof_27, -⟩ := hτ τ hAdm.1
    have hHnormal := hHnormal hAdm
    obtain ⟨hFrame_110, hIsAdmissibleEqMemConsOfMem, -⟩ := (frameInProof_16 g _).2.1 lieInProof_140 hHnormal
    have hws := ((frameInProof_16 g τ).2.1 𝔥 hAdm).2.1
    have hact : arithmeticActionImpl γ.1 = castToBlocks (derivationInProof γ.1) := funext (h1 γ.1)
    have hArithmeticActionIdentity_3 : existsSurjectiveMapRingHom lieInProof_140 = arithmeticActionImpl γ.1 '' existsSurjectiveMapRingHom 𝔥 := by rw [hIsAdmissibleEqMemConsOfMem, ← argumentInProof_27, hws, hact]
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨lieInProof_140, ⟨hFrame_84 γ rfl N existsMemOfMeasureNeZeroOfAe, _, by rw [← h1]; exact hγ, hFrame_110⟩, _, γ⁻¹, rfl, ?_⟩
    rw [hArithmeticActionIdentity_3]
    exact SiegelModularVarieties.QuotientGroupMkOutEqMulTheory.arithmeticActionIdentity_175 hL2 hnormal γ (hLie_3 𝔥)
