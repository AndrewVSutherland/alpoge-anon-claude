module
public import P.EllipticGaloisImages.LargeImageFrames.WeierstrassCurvePrimeNumberFieldData
import P.EllipticGaloisImages.LargeImageFrames.ExistsMatrixZMod
import P.EllipticGaloisImages.LargeImageFrames.IsAlgebraicPeriodPair
import P.EllipticGaloisImages.LargeImageFrames.FieldRangeIdentity
import P.EllipticGaloisImages.LargeImageFrames.PeriodPairEqXRep
import P.EllipticGaloisImages.LatticeIsogenies.ExistsToAlgebraFaithfulSMul

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

theorem existsNumberField_8 {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    [Fact p.Prime] (hΔ : W.Δ ≠ 0) : ∃ (L : Type) (_ : Field L) (_ : NumberField L), Nonempty (WeierstrassCurvePrimeNumberFieldData W p L) := by
  classical
  choose τ₀ e₀ hj he hr hw using fun σ : F →+* ℂ => periodPairEqXRep W hΔ σ p
  have hAlgebraMapIdentity_69 : ∀ σ : F →+* ℂ, IsAlgebraic ℚ (modularFormDiscriminant (τ₀ σ)) := fun σ => by
    rw [hj σ]
    exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (W.c₄ ^ 3 / W.Δ)).algHom σ.toRatAlgHom
  let s : Finset ℂ := insert (zModStdAddChar p) (Finset.univ.image
    fun x : (F →+* ℂ) × Fin 3 × (Fin 2 → ZMod p) => periodPair_2 x.2.1 p x.2.2 (τ₀ x.1))
  have hs : ∀ x ∈ s, IsAlgebraic ℚ x := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact isAlgebraicInProof_44
    · obtain ⟨⟨σ, k, v⟩, -, rfl⟩ := Finset.mem_image.1 hx
      exact isAlgebraicPeriodPair k v (hAlgebraMapIdentity_69 σ)
  obtain ⟨L, _, _, hMem_20, ι, a₀, -, hsL⟩ :=
    fieldRangeIdentity F (IsAlgClosed.lift : F →ₐ[ℚ] ℂ).toRingHom s hs
  obtain ⟨ζ, hζ⟩ := RingHom.mem_fieldRange.1 (hsL _ (Finset.mem_insert_self _ _))
  have hξ : ∀ (σ : F →+* ℂ) (k : Fin 3) (v : Fin 2 → ZMod p), ∃ x : L, ι x = periodPair_2 k p v (τ₀ σ) :=
    fun σ k v => RingHom.mem_fieldRange.1 (hsL _ (Finset.mem_insert_of_mem
      (Finset.mem_image.2 ⟨(σ, k, v), Finset.mem_univ _, rfl⟩)))
  choose ξ hξ using hξ
  have hinv : ∀ a : F →+* L, ι (a (W.c₄ ^ 3 / W.Δ)) = modularFormDiscriminant (τ₀ (ι.comp a)) := fun a => (hj (ι.comp a)).symm
  have hconj : ∀ (t : L ≃ₐ[ℚ] L) (a : F →+* L), ∃ S : Matrix (Fin 2) (Fin 2) (ZMod p),
      ∃ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι (t x)) ∧
        DetCondition_6 σ (τ₀ (ι.comp a)) (τ₀ (ι.comp ((t : L →+* L).comp a))) S := by
    intro t a
    obtain ⟨σ, hσ⟩ := existsToAlgebraFaithfulSMul ι (ι.comp (t : L →+* L))
    have h : σ (modularFormDiscriminant (τ₀ (ι.comp a))) = modularFormDiscriminant (τ₀ (ι.comp ((t : L →+* L).comp a))) := by
      rw [← hinv, ← hinv, hσ]
      rfl
    obtain ⟨S, hS⟩ := existsMatrixZMod_3 (p := p) σ _ _ h
    exact ⟨S, σ, hσ, hS⟩
  choose S σ hσ hS using hconj
  exact ⟨L, inferInstance, inferInstance, ⟨{
    ι := ι
    ζ := ζ
    τ := fun a => τ₀ (ι.comp a)
    ξ := fun a => ξ (ι.comp a)
    S := S
    detIdentityLeM := hMem_20
    embeds := ⟨a₀⟩
    root := hζ
    invariant := hinv
    hPeriodPairIdentity := fun a k v => hξ _ k v
    basis := fun a => ⟨e₀ (ι.comp a), he _, hr _, hw _⟩
    conj := fun t a => ⟨σ t a, hσ t a, hS t a⟩ }⟩⟩

end Corollaries.LargeModPImage
