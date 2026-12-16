import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.KummerIndexBounds.NumberFieldCondition
import P.ClassFieldTheory.IdealLSeries.MvPolynomial
import P.ClassFieldTheory.IdealLSeries.LSeriesLeFinrank
import P.ClassFieldTheory.IdealLSeries.IdealAbsNorm

namespace DeductionImpl
namespace IicPrimeCardCondition

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem toFunAsIdeal (hr : NumberFieldIsGaloisCondition) (v : HeightOneSpectrum (𝓞 K)) :
    (galInProof (K := K) (L := L) hr 1).toFun v.asIdeal = 1 := by
  classical
  have hvImpl : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  obtain ⟨Q, isMaximalInProof_12, hQ⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) v.asIdeal
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) Q
  have h := (hr K L 1).choose_spec.1 Q σ hσ
  have hu : Q.under (𝓞 K) = v.asIdeal := (Ideal.LiesOver.over (P := Q) (p := v.asIdeal)).symm
  rw [hu] at h
  unfold galInProof
  rw [h]
  simp

theorem unfoldOfRealHom (hr : NumberFieldIsGaloisCondition) (n : ℕ) :
    (galInProof (K := K) (L := L) hr 1).heightOneSpectrumIcc n = (InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumIcc_2 K n : ℂ) := by
  unfold NumberFieldToFunIdealModulusData.heightOneSpectrumIcc InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumIcc_2
  have hc := Complex.ofRealHom.toAddMonoidHom.map_finsum_of_injective Complex.ofReal_injective
    (fun v : HeightOneSpectrum (𝓞 K) => ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0)
  simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, Complex.ofRealHom_eq_coe] at hc
  rw [hc]
  refine finsum_congr fun v => ?_
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [toFunAsIdeal (L := L) hr v, one_pow, one_mul]
  split_ifs <;> simp

theorem dedekindZetaExpIdentity (hr : NumberFieldIsGaloisCondition) {s : ℂ} (hs : 1 < s.re) :
    (galInProof (K := K) (L := L) hr 1).lSeriesCoeff s = dedekindZeta K s := by
  rw [NumberFieldToFunIdealModulusData.expIdentity_44 _ hs, InfinitePlaceIsDedekindDomainTheory.dedekindZetaEqExp hs]
  congr 2
  funext n
  rw [unfoldOfRealHom (L := L) hr n]

end

end IicPrimeCardCondition
end DeductionImpl
