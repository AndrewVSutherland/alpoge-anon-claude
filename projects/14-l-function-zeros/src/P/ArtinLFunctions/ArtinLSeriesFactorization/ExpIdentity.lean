module

public import P.ArtinLFunctions.ArtinLSeriesFactorization.PrimeDiscr
public import P.ArtinLFunctions.ArtinLSeriesFactorization.NormLeC
public import P.ArtinLFunctions.ArtinLSeriesFactorization.ToFunIdentity
public import P.ArtinLFunctions.ArtinLSeriesFactorization.Ideal

@[expose] public section

namespace ArtinLSeries.GalIsDedekindDomainTheory

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem expIdentity_72 [IsGalois K L] (ψ : Gal(L/K) →* ℂˣ) (c : NumberFieldToFunIdealModulusData K)
    (hc : IdealIsMaximalCondition_2 ψ c) {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (artinLSeries_6 (fun g => (ψ g : ℂ)) s) = c.lSeriesCoeff s := by
  have hS := summableInProof (fun g : Gal(L/K) => (ψ g : ℂ)) hs
  have hinImpl : ∀ v : HeightOneSpectrum (𝓞 K),
      ∑' j : ℕ, idealAbsNorm_4 (fun g : Gal(L/K) => (ψ g : ℂ)) s (v, j) =
        -Complex.log (1 - ExpTsumPrimesLogEqTsumNatCastMulTheory.idealInProof_37 c s v.asIdeal) := by
    intro v
    refine Eq.trans ?_ (ExpTsumPrimesLogEqTsumNatCastMulTheory.hasSumLog
      (ExpTsumPrimesLogEqTsumNatCastMulTheory.idealLtOne c hs v.isPrime v.ne_bot)).tsum_eq
    refine tsum_congr fun j => ?_
    have he : -(((j : ℂ) + 1) * s) = ((j + 1 : ℕ) : ℂ) * (-s) := by
      push_cast
      ring
    rw [idealAbsNorm_4, toFunIdentity_2 ψ c hc v (j + 1) (by omega), ExpTsumPrimesLogEqTsumNatCastMulTheory.idealEqToFun,
      mul_pow, he, Complex.cpow_nat_mul]
  let e : HeightOneSpectrum (𝓞 K) ≃ {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} :=
    { toFun := fun v => ⟨v.asIdeal, v.isPrime, v.ne_bot⟩
      invFun := fun P => ⟨P.1, P.2.1, P.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [artinLSeries_6, hS.tsum_prod' (fun v => hS.prod_factor v), tsum_congr hinImpl,
    ← ExpTsumPrimesLogEqTsumNatCastMulTheory.expIdentity_83 c hs,
    ← e.tsum_eq (fun P => -Complex.log (1 - ExpTsumPrimesLogEqTsumNatCastMulTheory.idealInProof_37 c s P.1))]
  rfl

end ArtinLSeries.GalIsDedekindDomainTheory
