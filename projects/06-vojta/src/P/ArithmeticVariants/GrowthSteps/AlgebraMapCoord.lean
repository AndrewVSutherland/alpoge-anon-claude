import P.ArithmeticVariants.GrowthSteps.MvPolynomialAlgebraicIndependent
import P.ArithmeticVariants.GrowthSteps.DomainGtForm

noncomputable section
namespace Arithmetic.Variants.PointsImpl.HeightTransferCondition_2
open MvPolynomial Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.GrowthSteps.FinsetProdPowSubTheory

theorem algebraMapCoord_2 (hg : PrimeCharPCondition_27) : MvPolynomialAlgebraicIndependent_3 := by
  intro F γ σ K _ _ _ _ s r _ _ 𝒮 ρ c e x' sumSubtypeAddSumSubtype hT hminImpl hPolynomialGtAlgebraMap hB hA hρ S' _ _ t ϑ hreg
  obtain ⟨hW, -, hNeInProof⟩ := hreg
  have hBs : ∀ l : σ ⊕ Fin r, evalDerivation (algebraMap F S' ∘ c) t ϑ 𝒮.B ≠ 0 := fun l h =>
    hNeInProof l (by rw [FieldCharZeroCharZeroData.coordImpl, h, div_zero])
  have hx' : (fun l => evalDerivation (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) sumSubtypeAddSumSubtype (𝒮.A l) /
      evalDerivation (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) sumSubtypeAddSumSubtype 𝒮.B) = x' := by
    funext l; rw [← hA l, mul_div_cancel_left₀ _ hB]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have hgen : evalDerivation (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) sumSubtypeAddSumSubtype (domainGtForm 𝒮.B 𝒮.A (ρ i)) = 0 := by
      rw [mvPolynomialIdentity_73 _ _ _ _ _ _ hB, hx', hρ i, mul_zero]
    have h := hg F γ (Fin s) K S' c _ sumSubtypeAddSumSubtype 𝒮.W _ hT 𝒮.monic hminImpl hPolynomialGtAlgebraMap hgen t ϑ hW
    rw [mvPolynomialIdentity_73 _ _ _ _ _ _ (hBs (.inr i))] at h
    exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (hBs (.inr i)))
  · have hgen : evalDerivation (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) sumSubtypeAddSumSubtype
        (𝒮.A (.inl (e j)) - 𝒮.B * Polynomial.C (X (.inr j))) = 0 := by
      simp only [evalDerivation, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at hA ⊢
      rw [← hA]; simp [derivationInProof_2]
    have h := hg F γ (Fin s) K S' c _ sumSubtypeAddSumSubtype 𝒮.W _ hT 𝒮.monic hminImpl hPolynomialGtAlgebraMap hgen t ϑ hW
    simp only [evalDerivation, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h
    rw [FieldCharZeroCharZeroData.coordImpl, div_eq_iff (hBs (.inl (e j))), evalDerivation, evalDerivation, sub_eq_zero.1 h]
    simp [derivationInProof_2, mul_comm]
end Arithmetic.Variants.PointsImpl.HeightTransferCondition_2
