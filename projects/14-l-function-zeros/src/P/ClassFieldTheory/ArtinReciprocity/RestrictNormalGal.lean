import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.ArtinReciprocity.IsArithFrobAtRestrictNormal
import P.ClassFieldTheory.ArtinReciprocity.IsArithFrobAtValuationBound

namespace DeductionImpl

namespace ArtinReciprocity

open NumberField NumberField.InfinitePlace

noncomputable section

theorem valuationBoundIdentity_30 {K L L' : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field L'] [NumberField L'] [Algebra K L] [Algebra L L'] [Algebra K L'] [IsScalarTower K L L']
    [IsGalois K L] [IsGalois K L'] {Q : ℕ} {ζ : 𝓞 L'} (hζ : IsPrimitiveRoot ζ Q)
    (galInProof_11 : ∀ g : Gal(L'/K), (∀ x : L, g (algebraMap L L' x) = algebraMap L L' x) → g • ζ = ζ →
      g = 1) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (hab' : ∀ a b : Gal(L'/K), a * b = b * a) {p : Ideal (𝓞 K)} (hp : p.IsMaximal)
    (hpQ : (Q : 𝓞 K) ∉ p) (isDedekindDomainHeightOneSpectrum_8 : ¬ IdealIsMaximalCondition K L p) (restrictNormalInProof : ¬ IdealIsMaximalCondition K L' p) :
    (valuationBound_3 K L' p).restrictNormal L = valuationBound_3 K L p ∧ valuationBound_3 K L' p • ζ = ζ ^ Ideal.absNorm p := by
  obtain ⟨P, hPmax, hHPmaxIdeal_2⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L') p
  have hPp : P.under (𝓞 K) = p := hHPmaxIdeal_2.over.symm
  have hσ := isArithFrobAtValuationBound hab' hp restrictNormalInProof P hPp
  refine ⟨?_, ?_⟩
  · have h1 := isArithFrobAtRestrictNormal (F := L) P (valuationBound_3 K L' p) hσ
    have hunder : (P.under (𝓞 L)).under (𝓞 K) = p := by
      rw [Ideal.under_under]; exact hPp
    have hinImpl := inertiaEqBot isDedekindDomainHeightOneSpectrum_8 (P.under (𝓞 L)) hunder
    have h2 := valuationBoundIdentity_9 hab (P.under (𝓞 L)) hinImpl _ h1
    rw [hunder] at h2
    exact h2.symm
  · have hd : ((Q : ℕ) : 𝓞 L') ∉ P := by
      intro hmem
      apply hpQ
      rw [← hPp, Ideal.mem_comap, map_natCast]
      exact hmem
    have h3 := idealIdentity_15 (valuationBound_3 K L' p) P hσ hζ.pow_eq_one hd
    rw [hPp] at h3
    exact h3

theorem gEqH_3 {K L L' : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field L'] [NumberField L'] [Algebra K L] [Algebra L L'] [Algebra K L'] [IsScalarTower K L L']
    [IsGalois K L] [IsGalois K L'] {Q : ℕ} {ζ : 𝓞 L'} (hζ : IsPrimitiveRoot ζ Q)
    (galInProof_11 : ∀ g : Gal(L'/K), (∀ x : L, g (algebraMap L L' x) = algebraMap L L' x) → g • ζ = ζ →
      g = 1) {g h : Gal(L'/K)}
    (hL : g.restrictNormal L = h.restrictNormal L) (hz : g • ζ = h • ζ) : g = h := by
  have hx : ∀ x : L, g (algebraMap L L' x) = h (algebraMap L L' x) := by
    intro x
    rw [← AlgEquiv.restrictNormal_commutes, ← AlgEquiv.restrictNormal_commutes, hL]
  have h1 : h⁻¹ * g = 1 := by
    apply galInProof_11
    · intro x
      rw [AlgEquiv.mul_apply, hx x, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
    · rw [mul_smul, hz, inv_smul_smul]
  exact (inv_mul_eq_one.mp h1).symm

end

end ArtinReciprocity

end DeductionImpl
