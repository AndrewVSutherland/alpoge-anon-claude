module
public import P.EllipticGaloisImages.AuxiliaryFunctionBounds.RealCondition
public import P.EllipticGaloisImages.FrickeFunctions.PrimeZModCondition
public import P.EllipticGaloisImages.FrickeFunctions.ExistsOfFiniteSubring
public import P.EllipticGaloisImages.FrickeFunctions.LinearIndependentLeSubmodule
public import P.EllipticGaloisImages.FrickeFunctions.SubringIdentity

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private theorem detIdentity_5 {p : ℕ} (g : SL(2, ℤ)) :
    (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := (Int.castRingHom (ZMod p)).map_det g.1
  rw [g.2, map_one] at h
  exact h.symm

private theorem existsOfFiniteHsurj (withTopInProof_4 : SubringMulActionCondition) (formalMultilinearSeries_3 : CorollariesCondition_7) (hJImpl : CorollariesCondition)
    {p : ℕ} [Fact p.Prime] {A r : ℕ} {b : Fin r → ℍ → ℂ} {ι : Type}
    [Finite ι] [MulAction SL(2, ℤ) ι] (f : ι → ℍ → ℂ) (γ : ι → ℕ → subringInProof_6 p)
    (c : Fin r → ι) (hfc : ∀ i, f (c i) = b i) (hsurj : ∀ a, ∃ i, c i = a)
    (hexpImpl : ∀ a, MDiffHasSumCondition p A (f a) fun k => (γ a k : ℂ))
    (hinv : ∀ (g : SL(2, ℤ)) a τ, f (g • a) (g • τ) = f a τ)
    (σ : subringInProof_6 p ≃+* subringInProof_6 p) (u : Equiv.Perm (Fin r)) (l : ι ≃ ι)
    (hl : ∀ a k, σ (γ a k) = γ (l a) k)
    (hlc : ∀ i, l (c i) = c (u i)) (E : Subfield ℂ) (hE : ∀ x ∈ subringInProof_6 p, x ∈ E)
    (s : E →+* ℂ) (hs : ∀ x (hx : x ∈ subringInProof_6 p), s ⟨x, hE x hx⟩ = σ ⟨x, hx⟩)
    (τ₀ : ℍ) (hb : ∀ i, b i τ₀ ∈ E) (hj : modularFormDiscriminant τ₀ ∈ E) :
    ∃ (τ' : ℍ) (g : SL(2, ℤ)), modularFormDiscriminant τ' = s ⟨modularFormDiscriminant τ₀, hj⟩ ∧
      ∀ i (h : b i (g⁻¹ • τ₀) ∈ E), s ⟨b i (g⁻¹ • τ₀), h⟩ = b (u i) τ' := by
  have := Fintype.ofFinite ι
  have hvImpl : ∀ a, f a τ₀ ∈ E := by
    intro a
    obtain ⟨i, rfl⟩ := hsurj a
    rw [hfc]
    exact hb i
  obtain ⟨τ', hτ'⟩ := hJImpl.1 (s ⟨modularFormDiscriminant τ₀, hj⟩)
  obtain ⟨g, hg⟩ :=
    existsOfFiniteSubring withTopInProof_4 formalMultilinearSeries_3 f γ A hexpImpl hinv σ l hl E hE s hs τ₀ τ' hvImpl hj hτ'
  refine ⟨τ', g, hτ', fun i h => ?_⟩
  have e₁ : f (g • c i) τ₀ = b i (g⁻¹ • τ₀) := by
    rw [← hfc i, ← hinv g (c i) (g⁻¹ • τ₀), smul_inv_smul]
  rw [← hfc (u i), ← hlc, ← hg (c i)]
  exact congrArg s (Subtype.ext e₁.symm)

theorem RedAlgebraMapMapAlgebraMapOnFunData.detIdentity_24 (withTopInProof_4 : SubringMulActionCondition) (formalMultilinearSeries_3 : CorollariesCondition_7) (hJImpl : CorollariesCondition)
    {p : ℕ} [Fact p.Prime] {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → subringInProof_6 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → subringInProof_6 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} {L : Type} [Field L] (ι : L →+* ℂ)
    (hcyc : ∀ x ∈ subringInProof_6 p, x ∈ ι.fieldRange) (hL : RedAlgebraMapMapAlgebraMapOnFunData t N A r b β n m R)
    (τ₁ τ₂ : ℍ) (hb : ∀ i, b i τ₁ ∈ ι.fieldRange ∧ b i τ₂ ∈ ι.fieldRange) (j₁ j₂ : L)
    (hj₁ : ι j₁ = modularFormDiscriminant τ₁) (hj₂ : ι j₂ = modularFormDiscriminant τ₂) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hψ : ψ.det = t) (ρ : L) (hρ : ι ρ = R ψ τ₁ τ₂) (σ : L →+* ℂ) :
    ∃ (ψ' : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ₁' τ₂' : ℍ), ψ'.det = t ∧ modularFormDiscriminant τ₁' = σ j₁ ∧
      modularFormDiscriminant τ₂' = σ j₂ ∧ σ ρ = R ψ' τ₁' τ₂' := by
  let s : ι.fieldRange →+* ℂ := σ.comp ι.rangeRestrictFieldEquiv.symm.toRingHom
  have hCardEqFintypeCardLeFinrank : ∀ (x : L) (h : ι x ∈ ι.fieldRange), s ⟨ι x, h⟩ = σ x := by
    intro x h
    change σ (ι.rangeRestrictFieldEquiv.symm ⟨ι x, h⟩) = σ x
    congr 1
    apply ι.injective
    exact RingHom.rangeRestrictFieldEquiv_apply_symm_apply ι _
  have insertInProof_7 : ∀ (x : L) (z : ℂ) (hz : z ∈ ι.fieldRange), ι x = z → s ⟨z, hz⟩ = σ x := by
    rintro x z hz rfl
    exact hCardEqFintypeCardLeFinrank x hz
  obtain ⟨hAlgebraMapIdentity_44, cardInProof_127⟩ := subringIdentity_6 ι.fieldRange hcyc s
  obtain ⟨u, hu, htwImpl⟩ := hL.twist hAlgebraMapIdentity_44
  obtain ⟨ι', _, _, f, γ, c, hfc, -, hsurj, hexpImpl, hinv, hrel⟩ := hL.linearIndependentLeSubmodule
  obtain ⟨l, hl, hlc⟩ := hrel hAlgebraMapIdentity_44 u hu
  have hFieldRangeEqRingHom : modularFormDiscriminant τ₁ ∈ ι.fieldRange := RingHom.mem_fieldRange.2 ⟨j₁, hj₁⟩
  have hFieldRangeEqRingHom_2 : modularFormDiscriminant τ₂ ∈ ι.fieldRange := RingHom.mem_fieldRange.2 ⟨j₂, hj₂⟩
  obtain ⟨τ₁', g₁, hAlgEquivRefl_2, hg₁⟩ := existsOfFiniteHsurj withTopInProof_4 formalMultilinearSeries_3 hJImpl f γ c hfc hsurj
    hexpImpl hinv hAlgebraMapIdentity_44 u l hl hlc ι.fieldRange hcyc s cardInProof_127 τ₁ (fun i => (hb i).1) hFieldRangeEqRingHom
  obtain ⟨τ₂', g₂, hAlgEquivRefl, hg₂⟩ := existsOfFiniteHsurj withTopInProof_4 formalMultilinearSeries_3 hJImpl f γ c hfc hsurj
    hexpImpl hinv hAlgebraMapIdentity_44 u l hl hlc ι.fieldRange hcyc s cardInProof_127 τ₂ (fun i => (hb i).2) hFieldRangeEqRingHom_2
  have hψ₁ : (ψ * g₁.1.map ((↑) : ℤ → ZMod p)).det = t := by
    rw [det_mul, detIdentity_5, hψ, mul_one]
  set hSmulDefIdentity := (g₂⁻¹).1.map ((↑) : ℤ → ZMod p) * (ψ * g₁.1.map ((↑) : ℤ → ZMod p)) with spaceInProof_43
  have hψs : hSmulDefIdentity.det = t := by
    rw [spaceInProof_43, det_mul, hψ₁, detIdentity_5, one_mul]
  have hR : R ψ τ₁ τ₂ = R hSmulDefIdentity (g₁⁻¹ • τ₁) (g₂⁻¹ • τ₂) := by
    have e₁ := (hL.continuousPlaceEq ψ g₁ 1 (g₁⁻¹ • τ₁) τ₂ hψ).2
    have e₂ := (hL.continuousPlaceEq _ 1 g₂⁻¹ (g₁⁻¹ • τ₁) τ₂ hψ₁).1
    rw [smul_inv_smul] at e₁
    rw [e₁, ← e₂]
  obtain ⟨ψ', hFieldRange_5, hψ'⟩ := htwImpl hSmulDefIdentity hψs
  refine ⟨ψ', τ₁', τ₂', hFieldRange_5, ?_, ?_, ?_⟩
  · rw [hAlgEquivRefl_2]
    exact insertInProof_7 j₁ _ hFieldRangeEqRingHom hj₁
  · rw [hAlgEquivRefl]
    exact insertInProof_7 j₂ _ hFieldRangeEqRingHom_2 hj₂
  have hbx : ∀ (g : SL(2, ℤ)) (τ : ℍ), (∀ i, b i τ ∈ ι.fieldRange) →
      ∀ i, b i (g⁻¹ • τ) ∈ ι.fieldRange := by
    intro g τ h i
    obtain ⟨i', hi'⟩ := hL.integerInProof g⁻¹ i
    rw [hi']
    exact h i'
  have hFieldRange_2 := hbx g₁ τ₁ fun i => (hb i).1
  have hFieldRange_4 := hbx g₂ τ₂ fun i => (hb i).2
  choose μ hμ using fun i i' => RingHom.mem_fieldRange.1 (hcyc _ (m hSmulDefIdentity i i').2)
  choose α₁ hα₁ using fun i => RingHom.mem_fieldRange.1 (hFieldRange_2 i)
  choose α₂ hα₂ using fun i => RingHom.mem_fieldRange.1 (hFieldRange_4 i)
  have key : (n : L) * ρ = ∑ i, ∑ i', μ i i' * α₁ i * α₂ i' := by
    apply ι.injective
    rw [map_mul, map_natCast, hρ, hR, hL.tensor hSmulDefIdentity _ _ hψs]
    simp only [map_sum, map_mul, hμ, hα₁, hα₂]
  have hStarRingEndIdentity_5 : ∀ i i', σ (μ i i') = hAlgebraMapIdentity_44 (m hSmulDefIdentity i i') :=
    fun i i' => (insertInProof_7 _ _ (hcyc _ (m hSmulDefIdentity i i').2) (hμ i i')).symm.trans (cardInProof_127 _ _)
  have hFieldRange_3 : ∀ i, σ (α₁ i) = b (u i) τ₁' :=
    fun i => (insertInProof_7 _ _ (hFieldRange_2 i) (hα₁ i)).symm.trans (hg₁ i _)
  have hFieldRange : ∀ i, σ (α₂ i) = b (u i) τ₂' :=
    fun i => (insertInProof_7 _ _ (hFieldRange_4 i) (hα₂ i)).symm.trans (hg₂ i _)
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast hL.pos.2.ne'
  apply mul_left_cancel₀ hn
  rw [hψ' τ₁' τ₂', ← map_natCast σ n, ← map_mul, key]
  simp only [map_sum, map_mul, hStarRingEndIdentity_5, hFieldRange_3, hFieldRange]

end Corollaries
