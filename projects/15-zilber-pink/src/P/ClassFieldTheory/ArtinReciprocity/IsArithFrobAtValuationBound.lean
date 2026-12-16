import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition

namespace DeductionImpl

namespace ArtinReciprocity

open NumberField NumberField.InfinitePlace

noncomputable section

theorem valuationBoundIdentity_9 {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (hab : ∀ a b : Gal(L/K), a * b = b * a) (Q : Ideal (𝓞 L))
    [Q.IsMaximal] (hinImpl : Q.inertia Gal(L/K) = ⊥) (σ : Gal(L/K)) (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    valuationBound_3 K L (Q.under (𝓞 K)) = σ := by
  classical
  have hex : ∃ σ : Gal(L/K), ∃ Q' : Ideal (𝓞 L), Q'.IsMaximal ∧ Q'.under (𝓞 K) = Q.under (𝓞 K) ∧
      IsArithFrobAt (𝓞 K) σ Q' := ⟨σ, Q, inferInstance, rfl, hσ⟩
  rw [valuationBound_3, dite_cond_eq_true (eq_true hex)]
  obtain ⟨Q', hIsArithFrobAt, hIsPrimeEqHQ, hσ'⟩ := hex.choose_spec
  have hQp : Q.IsPrime := Ideal.IsMaximal.isPrime inferInstance
  have hIsPrimeIdentity_2 : Q'.IsPrime := hIsArithFrobAt.isPrime
  open scoped Pointwise in
  obtain ⟨τ, hτ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 L) Gal(L/K) Q Q'
    hIsPrimeEqHQ.symm
  open scoped Pointwise in
  have hc : IsArithFrobAt (𝓞 K) (τ * σ * τ⁻¹) (τ • Q) := hσ.conj τ
  have hcs : τ * σ * τ⁻¹ = σ := by rw [hab τ σ, mul_inv_cancel_right]
  rw [hcs, ← hτ] at hc
  have hmem := hσ'.mul_inv_mem_inertia hc
  open scoped Pointwise in
  have hin' : Q'.inertia Gal(L/K) = ⊥ := by
    rw [hτ, Ideal.inertia_smul, hinImpl, Subgroup.map_bot]
  rw [hin', Subgroup.mem_bot, mul_inv_eq_one] at hmem
  exact hmem

theorem inertiaEqBot {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] {p : Ideal (𝓞 K)} (hp : ¬ IdealIsMaximalCondition K L p)
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] (hQ : Q.under (𝓞 K) = p) : Q.inertia Gal(L/K) = ⊥ := by
  by_contra h
  exact hp ⟨Q, inferInstance, hQ, h⟩

theorem isArithFrobAtValuationBound {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (hab : ∀ a b : Gal(L/K), a * b = b * a) {p : Ideal (𝓞 K)}
    (hp : p.IsMaximal) (isDedekindDomainHeightOneSpectrum_8 : ¬ IdealIsMaximalCondition K L p) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    (hQ : Q.under (𝓞 K) = p) : IsArithFrobAt (𝓞 K) (valuationBound_3 K L p) Q := by
  have hQp : Q.IsPrime := Ideal.IsMaximal.isPrime inferInstance
  have : Finite ((𝓞 L) ⧸ Q) := inferInstance
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) Q
  have hinImpl := inertiaEqBot isDedekindDomainHeightOneSpectrum_8 Q hQ
  subst hQ
  rw [valuationBoundIdentity_9 hab Q hinImpl σ hσ]
  exact hσ

end

end ArtinReciprocity

end DeductionImpl
