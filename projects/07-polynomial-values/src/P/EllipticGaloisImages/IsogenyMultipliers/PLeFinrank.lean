module
public import P.EllipticGaloisImages.LatticeIsogenies.ToAffinePoint

@[expose] public section

namespace Corollaries

open Module NumberField IsDedekindDomain

theorem pLeFinrank (hS : NumberFieldWeierstrassCurveCondition_48) {K : Type} [Field K] [NumberField K]
    (W : WeierstrassCurve K) (hΔ : W.Δ ≠ 0) {p : ℕ} (hp : p.Prime) (hj : IsIntegral ℤ (jInv W))
    (h : ZModCondition_4 W p) : p ≤ 144 * finrank ℚ K + 1 := by
  have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K)
    (Ideal.span {(p : ℤ)})
  have hpQ : (p : 𝓞 K) ∈ Q := by
    have hmem : (p : ℤ) ∈ Q.under ℤ := by
      rw [← (Ideal.liesOver_iff _ _).mp hQP]
      exact Ideal.subset_span rfl
    simpa using hmem
  have hAevalGtElim : Q ≠ ⊥ := by
    rintro rfl
    exact hp.ne_zero (by exact_mod_cast (Ideal.mem_bot.mp hpQ))
  let v : HeightOneSpectrum (𝓞 K) := ⟨Q, hQ.isPrime, hAevalGtElim⟩
  have hvImpl : v.valuation K (jInv W) ≤ 1 := by
    have hJLeK : ((⟨jInv W, hj⟩ : 𝓞 K) : K) = jInv W := rfl
    rw [← hJLeK]
    exact v.valuation_le_one (K := K) (⟨jInv W, hj⟩ : 𝓞 K)
  exact hS K W p v hΔ hp hpQ hvImpl h

end Corollaries
