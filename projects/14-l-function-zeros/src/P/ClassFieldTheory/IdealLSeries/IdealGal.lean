import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.KummerIndexBounds.NumberFieldCondition
import P.ClassFieldTheory.IdealLSeries.DifferentiableDedekindZetaCondition
import P.ClassFieldTheory.IdealLSeries.IdealAbsNorm
import P.ClassFieldTheory.IdealLSeries.DedekindZetaExpIdentity
import P.ClassFieldTheory.IdealLSeries.NotSubgroupGal
import P.ClassFieldTheory.IdealLSeries.DedekindZetaEqSubmonoidDep
import P.ClassFieldTheory.IdealLSeries.DifferentiableNeValuationIdentity

namespace DeductionImpl.InfinitePlaceIsMaximalTheory

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem idealGal_5 {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (hab : ∀ a b : Gal(L/K), a * b = b * a) (hr : NumberFieldIsGaloisCondition)
    (hhk : NumberFieldDifferentiableCondition) (ψ : Gal(L/K) →* ℂˣ) : DifferentiableDedekindZetaCondition (IicPrimeCardCondition.galInProof hr ψ) L := by
  classical
  have honeImpl : ∀ I : Ideal (𝓞 K), I ≠ ⊥ →
      (IicPrimeCardCondition.galInProof hr (1 : Gal(L/K) →* ℂˣ)).toFun I = 1 := by
    intro I hI
    induction I using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact absurd rfl hI
    | h₂ x hx =>
      rw [Ideal.isUnit_iff.mp hx]
      exact (IicPrimeCardCondition.galInProof hr (1 : Gal(L/K) →* ℂˣ)).map_top
    | h₃ a p ha hp ih =>
      have hp0 : p ≠ ⊥ := hp.ne_zero
      have hpp : p.IsPrime := (Ideal.prime_iff_isPrime hp0).mp hp
      rw [(IicPrimeCardCondition.galInProof hr (1 : Gal(L/K) →* ℂˣ)).map_mul, ih ha]
      rw [mul_one]
      exact IicPrimeCardCondition.toFunAsIdeal (K := K) (L := L) hr ⟨p, hpp, hp0⟩
  have hGalIdentity : (IicPrimeCardCondition.galInProof hr (1 : Gal(L/K) →* ℂˣ)).CharZeroSchemeCondition :=
    fun I hI _ => honeImpl I hI
  have hprinc : ∀ χ : Gal(L/K) →* ℂˣ, (IicPrimeCardCondition.galInProof hr χ).CharZeroSchemeCondition ↔ χ = 1 := by
    intro χ
    constructor
    · intro h
      by_contra hNeInProof
      exact IicPrimeCardCondition.notSubgroupGal hr hab hNeInProof h
    · rintro rfl
      exact hGalIdentity
  have hmem : ∀ χ : Gal(L/K) →* ℂˣ, χ ∈ IicPrimeCardCondition.submonoidDep K L := by
    intro χ
    simp [IicPrimeCardCondition.submonoidDep]
  choose F finiteDimensionalInProof_43 hF using fun χ : Gal(L/K) →* ℂˣ => differentiableNeValuationIdentity hhk (IicPrimeCardCondition.galInProof hr χ)
  refine ⟨F ψ, fun _ => 1, fun s => ∏ χ ∈ (IicPrimeCardCondition.submonoidDep K L).erase ψ, F χ s, finiteDimensionalInProof_43 ψ,
    differentiable_const 1, ?_, hF ψ, fun _ _ => one_ne_zero, ?_⟩
  · exact Differentiable.fun_finsetProd (fun χ _ => finiteDimensionalInProof_43 χ)
  · intro s hs
    rw [one_mul, Finset.mul_prod_erase (IicPrimeCardCondition.submonoidDep K L) (fun χ => F χ s) (hmem ψ),
      Finset.prod_congr rfl (fun χ _ => hF χ s hs), Finset.prod_mul_distrib,
      ← IicPrimeCardCondition.dedekindZetaEqSubmonoidDep hr hab hs]
    congr 1
    rw [Finset.prod_congr rfl (fun χ _ => if_congr (hprinc χ) rfl rfl)]
    rw [Finset.prod_ite_eq' (IicPrimeCardCondition.submonoidDep K L) 1 (fun _ => s - 1)]
    simp [hmem 1]

end

end DeductionImpl.InfinitePlaceIsMaximalTheory
