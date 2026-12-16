import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.KummerIndexBounds.NumberFieldCondition
import P.ClassFieldTheory.IdealLSeries.MvPolynomial
import P.ClassFieldTheory.IdealLSeries.LSeriesLeFinrank
import P.ClassFieldTheory.IdealLSeries.IdealAbsNorm
import P.ClassFieldTheory.IdealLSeries.SubmonoidDepIdentity

namespace DeductionImpl
namespace IicPrimeCardCondition

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

private lemma lSeriesSummableLog_3 {f : ℕ → ℂ} {s : ℂ} (hf : LSeriesSummable f s) :
    LSeriesSummable (fun n ↦ f n / (Real.log n : ℂ)) s := by
  have hn : Summable (fun n ↦ ‖LSeries.term f s n‖) := summable_norm_iff.mpr hf
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine Summable.of_norm_bounded (hn.mul_left (Real.log 2)⁻¹) (fun n ↦ ?_)
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> (simp [LSeries.term]; try positivity)
  · have hl : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast h)
    have hn0Impl : n ≠ 0 := by omega
    simp only [LSeries.term, hn0Impl, ite_false]
    rw [div_right_comm, norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith),
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ h2 hl) (norm_nonneg _)

theorem dedekindZetaEqSubmonoidDep (hr : NumberFieldIsGaloisCondition) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta L s = ∏ ψ ∈ submonoidDep K L, (galInProof hr ψ).lSeriesCoeff s := by
  have hsum : ∀ ψ ∈ submonoidDep K L,
      LSeriesSummable (fun n ↦ (galInProof hr ψ).heightOneSpectrumIcc n / (Real.log n : ℂ)) s :=
    fun ψ _ ↦ lSeriesSummableLog_3 (NumberFieldToFunIdealModulusData.lSeriesSummable _ hs)
  rw [InfinitePlaceIsDedekindDomainTheory.dedekindZetaEqExp hs,
    Finset.prod_congr rfl (fun ψ _ ↦ NumberFieldToFunIdealModulusData.expIdentity_44 (galInProof hr ψ) hs),
    ← Complex.exp_sum, ← LSeries_sum hsum]
  congr 1
  refine LSeries_congr (fun {n} _ ↦ ?_) s
  simp only [Finset.sum_apply]
  rw [← Finset.sum_div, ← submonoidDepIdentity_2 hr hab n]

end

end IicPrimeCardCondition
end DeductionImpl
