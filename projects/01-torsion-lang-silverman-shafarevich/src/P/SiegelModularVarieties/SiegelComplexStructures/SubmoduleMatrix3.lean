import Mathlib
import P.SiegelModularVarieties.SiegelComplexStructures.SliceLie
import P.SiegelModularVarieties.SiegelComplexStructures.ContainsSpecialLinearCardCondition
set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private theorem mulIdentity_12 (A B : matrixSymplecticGroup g ℤ) : derivationInProof (A * B) = derivationInProof A * derivationInProof B :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

private theorem oneIdentity_5 : derivationInProof (1 : matrixSymplecticGroup g ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

private theorem arithmeticActionIdentity_185 (hL2 : TendstoFilterCondition) (γ δ : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) :
    arithmeticActionImpl (γ * δ).1 τ = arithmeticActionImpl γ.1 (arithmeticActionImpl δ.1 τ) := by
  obtain ⟨hact, hspImpl, -, hQ⟩ := hL2 g
  simp only [hact]
  rw [show (γ * δ).1 = γ.1 * δ.1 from rfl, mulIdentity_12]
  exact ((hQ _ (hspImpl δ).1).2 τ hτ).2.2 _ (hspImpl γ).1

private theorem arithmeticActionEqLinearMap (hL2 : TendstoFilterCondition) (τ : Pt g) : arithmeticActionImpl (1 : submoduleAddSubmonoid g).1 τ = τ := by
  obtain ⟨hact, -, honeImpl, -⟩ := hL2 g
  rw [hact, show (1 : submoduleAddSubmonoid g).1 = 1 from rfl, oneIdentity_5]
  exact (honeImpl τ).1

private theorem lieSubset {Γ : Subgroup (submoduleAddSubmonoid g)} {X Y : Set (Pt g)} (h : X ⊆ Y) : fixedFieldMemIcc Γ X ⊆ fixedFieldMemIcc Γ Y :=
  fun _ ⟨s, hs, x, hx, e⟩ => ⟨s, hs, x, h hx, e⟩

private theorem arithmeticActionIdentity_152 (hL2 : TendstoFilterCondition) {Γ : Subgroup (submoduleAddSubmonoid g)} (hΓ : Γ.Normal) (γ : submoduleAddSubmonoid g)
    {X : Set (Pt g)} (hX : X ⊆ pNeEval g) : arithmeticActionImpl γ.1 '' fixedFieldMemIcc Γ X = fixedFieldMemIcc Γ (arithmeticActionImpl γ.1 '' X) := by
  ext τ
  constructor
  · rintro ⟨_, ⟨s, hs, x, hx, rfl⟩, rfl⟩
    refine ⟨γ * s * γ⁻¹, hΓ.conj_mem s hs γ, arithmeticActionImpl γ.1 x, ⟨x, hx, rfl⟩, ?_⟩
    rw [← arithmeticActionIdentity_185 hL2 γ s (hX hx), ← arithmeticActionIdentity_185 hL2 (γ * s * γ⁻¹) γ (hX hx),
      inv_mul_cancel_right]
  · rintro ⟨s, hs, _, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨arithmeticActionImpl (γ⁻¹ * s * γ).1 x, ⟨γ⁻¹ * s * γ, by simpa using hΓ.conj_mem s hs γ⁻¹, x, hx, rfl⟩, ?_⟩
    rw [← arithmeticActionIdentity_185 hL2 γ _ (hX hx), ← arithmeticActionIdentity_185 hL2 s γ (hX hx),
      show γ * (γ⁻¹ * s * γ) = s * γ by group]

private theorem arithmeticActionIdentity_179 (hL2 : TendstoFilterCondition) {Γ : Subgroup (submoduleAddSubmonoid g)} {s : submoduleAddSubmonoid g} (hs : s ∈ Γ)
    {X : Set (Pt g)} (hX : X ⊆ pNeEval g) : fixedFieldMemIcc Γ (arithmeticActionImpl s.1 '' X) = fixedFieldMemIcc Γ X := by
  ext τ
  constructor
  · rintro ⟨t, ht, _, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨t * s, Γ.mul_mem ht hs, x, hx, (arithmeticActionIdentity_185 hL2 t s (hX hx)).symm⟩
  · rintro ⟨t, ht, x, hx, rfl⟩
    refine ⟨t * s⁻¹, Γ.mul_mem ht (Γ.inv_mem hs), arithmeticActionImpl s.1 x, ⟨x, hx, rfl⟩, ?_⟩
    rw [← arithmeticActionIdentity_185 hL2 _ _ (hX hx), inv_mul_cancel_right]

private theorem lieSubset_2 (𝔥 : Lie g) : existsSurjectiveMapRingHom 𝔥 ⊆ pNeEval g := fun _ hx => hx.1

private theorem submoduleBound_47 {𝔥 lieInProof_140 : Lie g} (h : 𝔥 ≤ lieInProof_140) : submoduleInProof_2 𝔥 ≤ submoduleInProof_2 lieInProof_140 :=
  Submodule.span_mono (Set.image_mono fun _ hx => h hx)

private theorem submoduleBoundSubset {𝔥 lieInProof_140 : Lie g} (h : 𝔥 ≤ lieInProof_140) : existsSurjectiveMapRingHom 𝔥 ⊆ existsSurjectiveMapRingHom lieInProof_140 :=
  fun _ ⟨hτ, J, hJImpl, hc⟩ => ⟨hτ, J, submoduleBound_47 h hJImpl, hc⟩

private theorem lieIff_6 {Γ : Subgroup (submoduleAddSubmonoid g)} {S : Set (Pt g)} :
    ArithmeticActionCondition Γ S ↔ ∃ 𝔥 : Lie g, (existsSurjectiveMapRingHom 𝔥).Nonempty ∧ S = fixedFieldMemIcc Γ (existsSurjectiveMapRingHom 𝔥) :=
  Iff.rfl

private theorem existsLieArithmeticAction (hL2 : TendstoFilterCondition) (frameInProof_16 : LieSubmoduleSubmoduleCondition_3) (frameInProof_20 : SymplecticGroupSubDepCondition) (γ : submoduleAddSubmonoid g) {𝔥 : Lie g}
    {τ : Pt g} (h : IntegralIdentityLogCondition 𝔥 τ) : ∃ lieInProof_140 : Lie g, IntegralIdentityLogCondition lieInProof_140 (arithmeticActionImpl γ.1 τ) ∧ arithmeticActionImpl γ.1 '' existsSurjectiveMapRingHom 𝔥 = existsSurjectiveMapRingHom lieInProof_140 ∧
      ∀ N, MatrixSubmoduleCondition (𝔥 : Set (matrixSymplecticGroup g ℚ)) N → MatrixSubmoduleCondition (lieInProof_140 : Set (matrixSymplecticGroup g ℚ)) N := by
  obtain ⟨hact, hspImpl, -, -⟩ := hL2 g
  obtain ⟨hcj, -, hT⟩ := frameInProof_20 g _ (hspImpl γ).1
  obtain ⟨lieInProof_140, h'⟩ := hcj 𝔥
  obtain ⟨-, hden, hT'⟩ := hT 𝔥 lieInProof_140 h'
  obtain ⟨-, -, hadm, hws, -⟩ := hT' τ h.1
  have e : arithmeticActionImpl γ.1 = castToBlocks (derivationInProof γ.1) := funext (hact γ.1)
  rw [e]
  refine ⟨lieInProof_140, hadm h, ?_, hden γ rfl⟩
  rw [((frameInProof_16 g τ).2.1 𝔥 h).2.1, ((frameInProof_16 g _).2.1 lieInProof_140 (hadm h)).2.1, hws]

private theorem existsLie_2 (hL2 : TendstoFilterCondition) (frameInProof_16 : LieSubmoduleSubmoduleCondition_3) (frameInProof_20 : SymplecticGroupSubDepCondition) {Γ : Subgroup (submoduleAddSubmonoid g)}
    {𝔥 : Lie g} {τ₀ p : Pt g} (h : IntegralIdentityLogCondition 𝔥 τ₀) (hp : p ∈ fixedFieldMemIcc Γ (existsSurjectiveMapRingHom 𝔥)) :
    ∃ lieInProof_140 : Lie g, IntegralIdentityLogCondition lieInProof_140 p ∧ fixedFieldMemIcc Γ (existsSurjectiveMapRingHom 𝔥) = fixedFieldMemIcc Γ (existsSurjectiveMapRingHom lieInProof_140) ∧
      ∀ N, MatrixSubmoduleCondition (𝔥 : Set (matrixSymplecticGroup g ℚ)) N → MatrixSubmoduleCondition (lieInProof_140 : Set (matrixSymplecticGroup g ℚ)) N := by
  obtain ⟨s, hs, τ, hτ, rfl⟩ := hp
  obtain ⟨lieInProof_140, h', himgImpl, hden⟩ :=
    existsLieArithmeticAction hL2 frameInProof_16 frameInProof_20 s ((((frameInProof_16 g τ₀).2.1 𝔥 h).2.2.2.1 τ).1 hτ)
  refine ⟨lieInProof_140, h', ?_, hden⟩
  rw [← himgImpl, arithmeticActionIdentity_179 hL2 hs (lieSubset_2 𝔥)]

private theorem existsLie_3 (hL2 : TendstoFilterCondition) (frameInProof_16 : LieSubmoduleSubmoduleCondition_3) (frameInProof_20 : SymplecticGroupSubDepCondition) {Γ : Subgroup (submoduleAddSubmonoid g)}
    {S : Set (Pt g)} (hS : ArithmeticActionCondition Γ S) {p : Pt g} (hp : p ∈ S) :
    ∃ 𝔥 : Lie g, IntegralIdentityLogCondition 𝔥 p ∧ S = fixedFieldMemIcc Γ (existsSurjectiveMapRingHom 𝔥) := by
  obtain ⟨𝔥, -, rfl⟩ := lieIff_6.1 hS
  obtain ⟨s, hs, τ, hτ, rfl⟩ := hp
  obtain ⟨minimalInProof_3, h₁, e⟩ := (frameInProof_16 g τ).1 𝔥 hτ
  obtain ⟨lieInProof_140, h', he, -⟩ := existsLie_2 hL2 frameInProof_16 frameInProof_20 (Γ := Γ) h₁
    ⟨s, hs, τ, by rw [e]; exact hτ, rfl⟩
  exact ⟨lieInProof_140, h', by rw [← he, e]⟩

end SiegelModularVarieties

open SiegelModularVarieties in
theorem SiegelModularVarieties.QuotientGroupMkOutEqMulTheory.submoduleMatrix_77 : SiegelModularVarieties.TendstoFilterCondition → SiegelModularVarieties.ModelSequenceOfBlowupsCondition → SiegelModularVarieties.LieSubmoduleSubmoduleCondition → SiegelModularVarieties.LieSubmoduleSubmoduleCondition_3 → SiegelModularVarieties.SymplecticGroupSubDepCondition → SiegelModularVarieties.submoduleMatrix_4 → SiegelModularVarieties.LieSubmoduleSubmoduleCondition_6 → SiegelModularVarieties.LieArithmeticActionCondition := by
  intro hL2 frameInProof_5 frameInProof_13 frameInProof_16 frameInProof_20 hA2 hSubmoduleMatrixIdentity_46 g M 𝒯 hl
  have hΓ : (adjoinLeSubmodule g M).Normal := (hA2 g M 𝒯 hl).2.1
  have hLie : LieClosedConditionCondition g M := (hSubmoduleMatrixIdentity_46 g M 𝒯 hl).1
  have hdom : ∀ {𝔥 : Lie g} {τ : Pt g}, IntegralIdentityLogCondition 𝔥 τ → existsSurjectiveMapRingHom 𝔥 = submoduleSubmodule 𝔥 τ :=
    fun h => ((frameInProof_16 g _).2.1 _ h).2.1
  have hmem : ∀ {𝔥 : Lie g} {τ : Pt g}, IntegralIdentityLogCondition 𝔥 τ → τ ∈ existsSurjectiveMapRingHom 𝔥 :=
    fun h => (((frameInProof_16 g _).2.1 _ h).2.2.2.1 _).2 h
  have hdim : ∀ {𝔥 : Lie g} {τ : Pt g}, IntegralIdentityLogCondition 𝔥 τ →
      dim (univSubgroup M) (fixedFieldMemIcc (adjoinLeSubmodule g M) (existsSurjectiveMapRingHom 𝔥)) = minpolyIdentity 𝔥 τ := fun h => by
    rw [hdom h]
    exact (hLie _ _ ((frameInProof_16 g _).2.1 _ h).1).2
  refine ⟨fun S => ⟨fun hS => ?_, fun ⟨𝔥, τ, h, hS⟩ => ?_⟩, fun S hS γ => ?_, fun p hp => ?_⟩
  · obtain ⟨𝔥, ⟨τ, hτ⟩, rfl⟩ := lieIff_6.1 hS
    obtain ⟨minimalInProof_3, h₁, e⟩ := (frameInProof_16 g τ).1 𝔥 hτ
    exact ⟨minimalInProof_3, τ, h₁, by rw [← e, hdom h₁]⟩
  · exact lieIff_6.2 ⟨𝔥, ⟨τ, hmem h⟩, by rw [hS, hdom h]⟩
  · obtain ⟨𝔥, ⟨τ, hτ⟩, rfl⟩ := lieIff_6.1 hS
    obtain ⟨minimalInProof_3, h₁, e⟩ := (frameInProof_16 g τ).1 𝔥 hτ
    obtain ⟨hFrame_76, h₂, himgImpl, -⟩ := existsLieArithmeticAction hL2 frameInProof_16 frameInProof_20 γ h₁
    refine lieIff_6.2 ⟨hFrame_76, ⟨_, hmem h₂⟩, ?_⟩
    rw [← e, arithmeticActionIdentity_152 hL2 hΓ γ (lieSubset_2 minimalInProof_3), himgImpl]
  · have hmt : IntegralIdentityLogCondition (subDep p) p := ((frameInProof_5 g).2.2.2.2 p hp).1
    have hIsLeastSubsetS : ∀ 𝔥 : Lie g, IntegralIdentityLogCondition 𝔥 p → subDep p ≤ 𝔥 := fun 𝔥 h => ((frameInProof_5 g).2.2.2.2 p hp).2 𝔥 h.2.2
    have hpS : p ∈ lieMvPolynomial M p := ⟨1, (adjoinLeSubmodule g M).one_mem, p, hmem hmt, (arithmeticActionEqLinearMap hL2 p).symm⟩
    have hdimS : dim (univSubgroup M) (lieMvPolynomial M p) = sd p := hdim hmt
    refine ⟨⟨⟨lieIff_6.2 ⟨subDep p, ⟨p, hmem hmt⟩, rfl⟩, hpS⟩, ?_⟩, hdimS, fun N => ⟨?_, ?_⟩⟩
    · intro S ⟨hS, lieInProof_175⟩
      obtain ⟨𝔥, h, rfl⟩ := existsLie_3 hL2 frameInProof_16 frameInProof_20 hS lieInProof_175
      exact lieSubset (submoduleBoundSubset (hIsLeastSubsetS 𝔥 h))
    · rintro ⟨𝔥, τ, h, hN, hS⟩
      rw [hS] at hpS
      obtain ⟨lieInProof_140, h', he, hden⟩ := existsLie_2 hL2 frameInProof_16 frameInProof_20 h hpS
      refine ⟨lieInProof_140, h', ?_, hden N hN⟩
      rw [← hdim h', ← he, ← hS, hdimS]
    · rintro ⟨𝔥, h, hmdImpl, hN⟩
      refine ⟨𝔥, p, h, hN, ?_⟩
      have hws : submoduleSubmodule (subDep p) p = submoduleSubmodule 𝔥 p :=
        (((frameInProof_13 g (subDep p) p ((frameInProof_16 g p).2.1 _ hmt).1).2.2.2.1 𝔥 ((frameInProof_16 g p).2.1 _ h).1).2
          (fun τ hτ => ⟨hτ.1, submoduleBound_47 (hIsLeastSubsetS 𝔥 h) hτ.2⟩)).2 hmdImpl.le
      show fixedFieldMemIcc _ (existsSurjectiveMapRingHom (subDep p)) = _
      rw [hdom hmt, hws, ← hdom h]
