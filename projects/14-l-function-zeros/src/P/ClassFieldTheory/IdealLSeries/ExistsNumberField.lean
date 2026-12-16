import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.KummerIndexBounds.NumberFieldCondition
import P.ClassFieldTheory.IdealLSeries.DifferentiableDedekindZetaCondition
import P.ClassFieldTheory.IdealLSeries.ToFunEqOne
import P.ClassFieldTheory.IdealLSeries.GalEqInfinitePlace
import P.ClassFieldTheory.ArtinReciprocity.ModulusIdentity
import P.ClassFieldTheory.KummerIndexBounds.ToFunEqValuationBound2
import P.ClassFieldTheory.IdealLSeries.IdealGal
import P.ClassFieldTheory.IdealLSeries.IdealAbsNorm2
import P.ClassFieldTheory.IdealLSeries.GalModulusIdentity
import P.ClassFieldTheory.ArtinReciprocity.IsArithFrobAtValuationBound
import P.ClassFieldTheory.LSeriesContinuation.InfinitePlaceNormBound
import P.ClassFieldTheory.LSeriesContinuation.NormBound3

namespace DeductionImpl.InfinitePlaceIsMaximalTheory

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem existsNumberField_10 {K : Type} [Field K] [NumberField K] (c : NumberFieldToFunIdealModulusData K) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M), DifferentiableDedekindZetaCondition c M := by
  classical
  obtain ⟨n₀, hn₀, hc⟩ := toFunEqOne c
  have hn : 3 ≤ n₀ * 3 := by omega
  obtain ⟨K', _, _, _, _, hab', hK', ζ, hζ⟩ := galEqInfinitePlace K hn
  obtain ⟨c', hmodImpl, hc'⟩ := modulusIdentity hK' c
  have hToFunIdentity : ∀ I : Ideal (𝓞 K'), I ≠ ⊥ → IsCoprime I c'.modulus → c'.toFun I ^ (n₀ * 3) = 1 := by
    intro I hI hcop
    have hNeInProof : c'.toFun I ≠ 0 := fun h0 => ((c'.eq_zero_iff I hI).mp h0) hcop
    have hJImpl : Ideal.relNorm (𝓞 K) I ≠ ⊥ := fun h => hI (Ideal.relNorm_eq_bot_iff.mp h)
    have hJcImpl : IsCoprime (Ideal.relNorm (𝓞 K) I) c.modulus := by
      by_contra hnc
      apply hNeInProof
      rw [hc' I]
      exact (c.eq_zero_iff _ hJImpl).mpr hnc
    rw [hc' I, pow_mul, hc _ hJImpl hJcImpl, one_pow]
  obtain ⟨L, _, _, _, _, hab, ψ, a, ha, hψ⟩ := toFunEqValuationBound_2 hn hζ c' hToFunIdentity
  have hr : NumberFieldIsGaloisCondition := DeductionImpl.infinitePlaceNormBound
  have hhk : NumberFieldDifferentiableCondition := DeductionImpl.normBoundInProof_14
  have hagreeImpl : ∀ p : Ideal (𝓞 K'), p.IsMaximal → ¬ a ≤ p →
      c'.toFun p = (IicPrimeCardCondition.galInProof hr ψ).toFun p := by
    intro p hp hap
    obtain ⟨isDedekindDomainHeightOneSpectrum_8, hvalImpl⟩ := hψ p hp hap
    obtain ⟨Q, hQmax, hHQmaxIdeal⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) p
    have hQ : Q.under (𝓞 K') = p := hHQmaxIdeal.over.symm
    have hinImpl := ArtinReciprocity.inertiaEqBot isDedekindDomainHeightOneSpectrum_8 Q hQ
    have hσ := ArtinReciprocity.isArithFrobAtValuationBound hab hp isDedekindDomainHeightOneSpectrum_8 Q hQ
    have hd := (hr K' L ψ).choose_spec.1 Q (ArtinReciprocity.valuationBound_3 K' L p) hσ
    have hcondImpl : ∀ g ∈ Q.inertia Gal(L/K'), ψ g = 1 := by
      intro g hg
      rw [hinImpl, Subgroup.mem_bot] at hg
      rw [hg, map_one]
    rw [if_pos hcondImpl, hQ] at hd
    rw [hvalImpl]
    exact hd.symm
  have hdivImpl : DifferentiableDedekindZetaCondition c' L :=
    idealAbsNorm_11 hhk a ha hagreeImpl (idealGal_5 hab hr hhk ψ)
  exact ⟨L, inferInstance, inferInstance, galModulusIdentity hr hhk hab' c c' hc' hdivImpl⟩

end

end DeductionImpl.InfinitePlaceIsMaximalTheory
