import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ExplicitFormulaBounds.IsGreatestIsSquare
import P.ClassFieldTheory.IdealLSeries.IdealAbsNorm
import P.ClassFieldTheory.IdealLSeries.FiniteUnivEqCard
import P.ClassFieldTheory.IdealLSeries.SubmonoidDepEqNrComplexPlaces

namespace DeductionImpl
namespace IicPrimeCardCondition

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

theorem gammaIdentity {K : Type} [Field K] [NumberField K] (c : NumberFieldToFunIdealModulusData K) (s : ℂ) :
    c.gammaNrRealPlaces s = Gammaℝ s ^ (nrRealPlaces K - c.infinitePlaceIsReal.card + nrComplexPlaces K) *
      Gammaℝ (s + 1) ^ (c.infinitePlaceIsReal.card + nrComplexPlaces K) := by
  unfold NumberFieldToFunIdealModulusData.gammaNrRealPlaces
  rw [← Gammaℝ_mul_Gammaℝ_add_one, mul_pow, pow_add, pow_add]
  ring

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem submonoidDepEqGamma (hr : NumberFieldIsGaloisCondition) (hab : ∀ a b : Gal(L/K), a * b = b * a) (s : ℂ) :
    ∏ ψ ∈ submonoidDep K L, (galInProof hr ψ).gammaNrRealPlaces s =
      Gammaℝ s ^ nrRealPlaces L * Gammaℂ s ^ nrComplexPlaces L := by
  simp_rw [gammaIdentity]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
    ← Gammaℝ_mul_Gammaℝ_add_one, mul_pow, ← mul_assoc, ← pow_add]
  have hcard : (submonoidDep K L).card = Nat.card Gal(L/K) := finiteUnivEqCard hab
  have hS := submonoidDepEqNrComplexPlaces hr hab
  have hle : ∀ ψ ∈ submonoidDep K L, (galInProof hr ψ).infinitePlaceIsReal.card ≤ nrRealPlaces K := fun ψ _ => by
    classical
    convert Finset.card_le_univ (galInProof hr ψ).infinitePlaceIsReal
  have hfin : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  have hdegImpl : Module.finrank ℚ K * Module.finrank K L = Module.finrank ℚ L :=
    Module.finrank_mul_finrank ℚ K L
  have schemeInProof_20 : Nat.card Gal(L/K) = Module.finrank K L := IsGalois.card_aut_eq_finrank K L
  have hK := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
  have hL := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank L
  have h2 : ∑ ψ ∈ submonoidDep K L, ((galInProof hr ψ).infinitePlaceIsReal.card + nrComplexPlaces K) =
      nrComplexPlaces L := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hcard, hS]
  have h1Impl : ∑ ψ ∈ submonoidDep K L, ((nrRealPlaces K - (galInProof hr ψ).infinitePlaceIsReal.card +
      nrComplexPlaces K) + (galInProof hr ψ).infinitePlaceIsReal.card) =
      Nat.card Gal(L/K) * (nrRealPlaces K + nrComplexPlaces K) := by
    rw [Finset.sum_congr rfl (g := fun _ => nrRealPlaces K + nrComplexPlaces K)
      (fun ψ hψ => by have := hle ψ hψ; omega), Finset.sum_const, smul_eq_mul, hcard]
  rw [Finset.sum_add_distrib] at h1Impl
  have h1 : ∑ ψ ∈ submonoidDep K L, (nrRealPlaces K - (galInProof hr ψ).infinitePlaceIsReal.card +
      nrComplexPlaces K) = nrRealPlaces L + nrComplexPlaces L := by
    rw [← schemeInProof_20] at hdegImpl
    rw [← hK, ← hL] at hdegImpl
    generalize ∑ ψ ∈ submonoidDep K L, (nrRealPlaces K - (galInProof hr ψ).infinitePlaceIsReal.card +
      nrComplexPlaces K) = X at h1Impl ⊢
    generalize ∑ ψ ∈ submonoidDep K L, (galInProof hr ψ).infinitePlaceIsReal.card = S at h1Impl hS
    generalize Nat.card Gal(L/K) = n at h1Impl hS hdegImpl
    generalize nrRealPlaces L = a at hdegImpl ⊢
    generalize nrComplexPlaces L = b at hdegImpl hS ⊢
    generalize nrRealPlaces K = c at hdegImpl h1Impl
    generalize nrComplexPlaces K = d at hdegImpl h1Impl hS
    have e1 : (c + 2 * d) * n = n * c + 2 * (n * d) := by ring
    have e2 : n * (c + d) = n * c + n * d := by ring
    rw [e1] at hdegImpl
    rw [e2] at h1Impl
    generalize n * c = notBallCountable at hdegImpl h1Impl
    generalize n * d = nd at hdegImpl h1Impl hS
    omega
  rw [h1, h2]

end

end IicPrimeCardCondition
end DeductionImpl
