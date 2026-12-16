module

public import P.ArtinLFunctions.ArtinLSeriesFactorization.PrimeDiscr
public import P.ArtinLFunctions.GaloisRepresentations.HasSumEqLinearMap
public import P.ArtinLFunctions.ArtinLSeriesFactorization.LinearMapIdentity
public import P.ArtinLFunctions.GaloisRepresentations.HasProdGtExp
public import P.ArtinLFunctions.ArtinLSeriesFactorization.NormLeC

@[expose] public section

namespace ArtinLSeries.GalIsDedekindDomainTheory

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

namespace EulerProduct

theorem idealBound_36 (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact v.isPrime.ne_top
  omega

theorem idealLtOne_3 (v : HeightOneSpectrum (𝓞 K)) {s : ℂ} (hs : 1 < s.re) :
    ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ < 1 := by
  have h2 := idealBound_36 v
  rw [Complex.norm_natCast_cpow_of_pos (by omega)]
  apply Real.rpow_lt_one_of_one_lt_of_neg
  · exact_mod_cast (by omega : 1 < Ideal.absNorm v.asIdeal)
  · simp only [Complex.neg_re]
    linarith

end EulerProduct

open EulerProduct

theorem hasProdGtIdeal [IsGalois K L] {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ Gal(L/K) V)
    (P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ) (hP : ∀ v, IsEulerFactor ρ v (P v)) {s : ℂ}
    (hs : 1 < s.re) :
    HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
      (Complex.exp (artinLSeries_6 (isCyclotomicExtensionGalEquivZMod ρ) s)) := by
  choose Q hQ comapAlgebraMap_11 σ hσ A hA absoluteValueInProof_13 using hP
  have key : ∀ v, (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹ =
      Complex.exp (∑' j, idealAbsNorm_4 (isCyclotomicExtensionGalEquivZMod ρ) s (v, j)) := by
    intro v
    have hz := idealLtOne_3 v hs
    have hpowImpl : ∀ k : ℕ, ∀ x, ((A v ^ k) x : V) = ρ (σ v ^ k) x := by
      intro k
      induction k with
      | zero => intro x; simp
      | succ k ih =>
        intro x
        rw [pow_succ', Module.End.mul_apply, hA v, ih, pow_succ', map_mul, Module.End.mul_apply]
    have hAn : A v ^ orderOf (σ v) = 1 := by
      ext x
      rw [hpowImpl, pow_orderOf_eq_one, map_one]
      rfl
    obtain ⟨w, hw, hIsIntegralIdentity_3⟩ := hasSumEqLinearMap (A v) (orderOf (σ v))
      (orderOf_pos (σ v)) hAn hz
    have htermImpl : (fun j : ℕ => idealAbsNorm_4 (isCyclotomicExtensionGalEquivZMod ρ) s (v, j)) = fun j : ℕ =>
        LinearMap.trace ℂ _ (A v ^ (j + 1)) * ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ (j + 1) /
          ((j : ℂ) + 1) := by
      funext j
      simp only [idealAbsNorm_4]
      rw [linearMapIdentity_21 ρ v (Q v) (hQ v) (comapAlgebraMap_11 v) (σ v) (hσ v) (A v) (hA v) (j + 1) (by omega),
        show -(((j : ℂ) + 1) * s) = ((j + 1 : ℕ) : ℂ) * (-s) by push_cast; ring,
        Complex.cpow_nat_mul]
    rw [htermImpl, hw.tsum_eq, hIsIntegralIdentity_3, absoluteValueInProof_13 v]
  rw [show (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) =
      fun v => Complex.exp (∑' j, idealAbsNorm_4 (isCyclotomicExtensionGalEquivZMod ρ) s (v, j)) from funext key]
  exact hasProdGtExp (idealAbsNorm_4 (isCyclotomicExtensionGalEquivZMod ρ) s) (summableInProof (isCyclotomicExtensionGalEquivZMod ρ) hs)

end ArtinLSeries.GalIsDedekindDomainTheory
