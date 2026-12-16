import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ExplicitFormulaBounds.IsGreatestIsSquare
import P.ClassFieldTheory.IdealLSeries.MvPolynomial
import P.ClassFieldTheory.IdealLSeries.IdealAbsNorm
import P.ClassFieldTheory.IdealLSeries.FiniteUnivEqCard2
import P.ClassFieldTheory.IdealLSeries.IicIdentity2
import P.ClassFieldTheory.IdealLSeries.IicLeLog

namespace DeductionImpl
namespace IicPrimeCardCondition

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem normEqOne_24 (ψ : Gal(L/K) →* ℂˣ) (σ : Gal(L/K)) : ‖((ψ σ : ℂˣ) : ℂ)‖ = 1 :=
  normEqOne_22 ψ σ

theorem valueEqZero_745 (hr : NumberFieldIsGaloisCondition) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (n : ℕ) : (zModIdentity_42 hr σ n).im = 0 :=
  valueEqZero_570 hr hab σ n

theorem cardBound_207 (hr : NumberFieldIsGaloisCondition) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (n : ℕ) :
    (Nat.card Gal(L/K) : ℝ) * heightOneSpectrumIcc_4 σ n ≤ (zModIdentity_42 hr σ n).re :=
  cardBound_203 hr hab σ n

theorem iicLeLog_6 (hr : NumberFieldIsGaloisCondition) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (x : ℝ) (hx : 2 ≤ x) :
    ∑ n ∈ Finset.Iic ⌊x⌋₊, ((zModIdentity_42 hr σ n).re - (Nat.card Gal(L/K) : ℝ) * heightOneSpectrumIcc_4 σ n) ≤
      2 * cfInProof_3 L * Real.log x :=
  iicLeLog_4 hr hab σ x hx

theorem valueNonneg_270 (σ : Gal(L/K)) (n : ℕ) : 0 ≤ heightOneSpectrumIcc_4 σ n :=
  valueNonneg_281 σ n

theorem logIdentity_114 (σ : Gal(L/K)) {p : ℕ} (hp : p.Prime) :
    heightOneSpectrumIcc_4 σ p = (idealAbsNorm_5 σ p : ℝ) * Real.log p :=
  logIdentity_103 σ hp

theorem logBound_209 (σ : Gal(L/K)) (n : ℕ) :
    (idealAbsNorm_5 σ n : ℝ) * Real.log n ≤ heightOneSpectrumIcc_4 σ n :=
  logBound_287 σ n

theorem cardLeFinrank_9 (σ : Gal(L/K)) (n : ℕ) :
    (Nat.card Gal(L/K) : ℝ) * heightOneSpectrumIcc_4 σ n ≤
      Module.finrank ℚ L * ArithmeticFunction.vonMangoldt n :=
  cardLeFinrank_15 σ n

theorem iicIdentity (σ : Gal(L/K)) (x : ℝ) :
    (idealAbsNorm_3 (heightOneSpectrum_4 σ) x : ℝ) = ∑ n ∈ Finset.Iic ⌊x⌋₊, (idealAbsNorm_5 σ n : ℝ) :=
  iicIdentity_2 σ x

end

end IicPrimeCardCondition
end DeductionImpl
