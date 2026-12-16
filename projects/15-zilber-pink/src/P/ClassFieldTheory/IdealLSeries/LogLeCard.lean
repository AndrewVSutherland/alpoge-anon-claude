import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ExplicitFormulaBounds.IsGreatestIsSquare
import P.ClassFieldTheory.IdealLSeries.IdealAbsNorm
import P.ClassFieldTheory.IdealLSeries.HeightOneSpectrum
import P.ClassFieldTheory.IdealLSeries.ProdMembership

namespace DeductionImpl
namespace IicPrimeCardCondition

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem logLeCard_8 :
    ∑ᶠ v ∈ heightOneSpectrum_15 K L, Real.log (Ideal.absNorm v.asIdeal) ≤
      2 / (Nat.card Gal(L/K) : ℝ) * cfInProof_3 L := by
  classical
  have hfin := differentIdealDifferentIdealNeBot_2 (K := K) (L := L)
  have hdvd := prodMembership_12 (K := K) (L := L)
  set R := hfin.toFinset with hR
  set D := differentIdeal (𝓞 K) (𝓞 L) with hD
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  set n := Module.finrank K L with hn
  have hcard : (Nat.card Gal(L/K) : ℝ) = n := by
    rw [IsGalois.card_aut_eq_finrank]
  have hnpos : (0 : ℝ) < n := by
    have : 0 < n := Module.finrank_pos
    exact_mod_cast this
  have hfr : Module.finrank (𝓞 K) (𝓞 L) = n :=
    (IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L).symm
  have hDne : D ≠ ⊥ := differentIdeal_ne_bot
  have h1 := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd)
  rw [Ideal.absNorm_algebraMap, map_prod, hfr, map_pow] at h1
  have hNNRealIdentity : 0 < Ideal.absNorm D := by
    rw [Nat.pos_iff_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]
    exact hDne
  have h2 := Nat.le_of_dvd (pow_pos hNNRealIdentity 2) h1
  have h3 : Ideal.absNorm D ≤ (discr L).natAbs := by
    rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L (𝓞 L)]
    exact Nat.le_mul_of_pos_right _ (pow_pos (Int.natAbs_pos.mpr (discr_ne_zero K)) _)
  have hvImpl : ∀ v ∈ R, (1 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) := by
    intro v _
    have : Ideal.absNorm v.asIdeal ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact v.ne_bot
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  have hsum : ∑ v ∈ R, Real.log (Ideal.absNorm v.asIdeal) =
      Real.log (∏ v ∈ R, (Ideal.absNorm v.asIdeal : ℝ)) := by
    rw [Real.log_prod]
    intro v aevalPderiv_4
    exact (lt_of_lt_of_le one_pos (hvImpl v aevalPderiv_4)).ne'
  have hIdealIdentity_35 : (1 : ℝ) ≤ ∏ v ∈ R, (Ideal.absNorm v.asIdeal : ℝ) :=
    Finset.one_le_prod₀ hvImpl
  have hAddNeZero : (∏ v ∈ R, (Ideal.absNorm v.asIdeal : ℝ)) ^ n ≤ (Ideal.absNorm D : ℝ) ^ 2 := by
    exact_mod_cast h2
  have hDr : (Ideal.absNorm D : ℝ) ≤ |(discr L : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast h3
  have hIdealIdentity_20 : (0 : ℝ) < Ideal.absNorm D := by exact_mod_cast hNNRealIdentity
  have logInProof_152 : (n : ℝ) * Real.log (∏ v ∈ R, (Ideal.absNorm v.asIdeal : ℝ)) ≤
      2 * Real.log (Ideal.absNorm D : ℝ) := by
    have e1 := Real.log_pow (∏ v ∈ R, (Ideal.absNorm v.asIdeal : ℝ)) n
    have e2 : Real.log ((Ideal.absNorm D : ℝ) ^ 2) = 2 * Real.log (Ideal.absNorm D : ℝ) := by
      rw [Real.log_pow]
      norm_num
    rw [← e1, ← e2]
    exact Real.log_le_log (pow_pos (lt_of_lt_of_le one_pos hIdealIdentity_35) _) hAddNeZero
  have hLogIdentity_3 : Real.log (Ideal.absNorm D : ℝ) ≤ cfInProof_3 L :=
    Real.log_le_log hIdealIdentity_20 hDr
  rw [hsum, hcard, div_mul_eq_mul_div, le_div_iff₀ hnpos]
  nlinarith

end

end IicPrimeCardCondition
end DeductionImpl
