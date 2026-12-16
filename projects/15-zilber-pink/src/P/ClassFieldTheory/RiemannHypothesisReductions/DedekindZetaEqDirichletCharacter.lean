import Mathlib
import P.ClassFieldTheory.RiemannHypothesisReductions.Dslope
import P.ClassFieldTheory.RiemannHypothesisReductions.DirichletCharacterIdentity
import P.ClassFieldTheory.RiemannHypothesisReductions.ValueNeZero
import P.ClassFieldTheory.RiemannHypothesisReductions.LFunctionEqExp
import P.ClassFieldTheory.IdealLSeries.LSeriesLeFinrank

namespace DeductionImpl

namespace SchemeSettingImpl

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

variable {N : ℕ} [NeZero N] {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {N} ℚ K]

theorem dedekindZetaEqDirichletCharacter {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s * heightOneSpectrumAsIdeal_2 N K s = ∏ χ : DirichletCharacter ℂ N, χ.LFunction s := by
  have hN : N ≠ 0 := NeZero.ne N
  have hs0 : 0 < s.re := by linarith
  have hsum : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ N)),
      LSeriesSummable
        (fun n ↦ χ n * (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log n : ℂ)) s :=
    fun χ _ ↦ lSeriesSummableArithmeticFunction χ hs
  have hfunImpl : (fun n : ℕ ↦ (InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumIcc_2 K n : ℂ) / (Real.log n : ℂ)) =
      (∑ χ : DirichletCharacter ℂ N,
        fun n : ℕ ↦ χ n * (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log n : ℂ)) +
      fun n : ℕ ↦ (heightOneSpectrumIcc_3 N K n : ℂ) / (Real.log n : ℂ) := by
    funext n
    rw [Pi.add_apply, Finset.sum_apply, dirichletCharacterIdentity (N := N) n, add_div,
      Finset.sum_div]
  have hL : LSeries (fun n : ℕ ↦ (InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumIcc_2 K n : ℂ) / (Real.log n : ℂ)) s =
      ∑ χ : DirichletCharacter ℂ N,
        LSeries (fun n ↦ χ n * (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log n : ℂ)) s +
      LSeries (fun n : ℕ ↦ (heightOneSpectrumIcc_3 N K n : ℂ) / (Real.log n : ℂ)) s := by
    rw [hfunImpl, LSeries_add (LSeriesSummable.sum hsum) (lSeriesSummableLog hN hs0),
      LSeries_sum hsum]
  rw [InfinitePlaceIsDedekindDomainTheory.dedekindZetaEqExp hs, expIdentity_135 hN hs0, hL, ← Complex.exp_add,
    add_neg_cancel_right, Complex.exp_sum]
  exact Finset.prod_congr rfl fun χ _ ↦ (lFunctionEqExp χ hs).symm

end SchemeSettingImpl

end DeductionImpl
