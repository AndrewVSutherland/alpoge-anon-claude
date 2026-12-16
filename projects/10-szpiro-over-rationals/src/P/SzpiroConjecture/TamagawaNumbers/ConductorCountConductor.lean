module

public import P.SzpiroConjecture.TamagawaNumbers.CorollariesCondition2

@[expose] public section

namespace Corollaries

open Corollaries.ConductorCount WeierstrassCurve

private def weierstrassCurve_10 : WeierstrassCurve ℤ := ⟨0, -1, 1, -10, -20⟩

private lemma weierstrassCurveEqPow_5 : weierstrassCurve_10.Δ = -161051 := by
  simp [weierstrassCurve_10, Δ, b₂, b₄, b₆, b₈]

private lemma weierstrassCurveIdentity_3 : weierstrassCurve_10.c₄ = 496 := by
  simp [weierstrassCurve_10, c₄, b₂, b₄]

private lemma weierstrassCurveIdentity_15 :
    weierstrassCurve_10.baseChange ℚ = ⟨0, -1, 1, -10, -20⟩ := by
  ext <;> simp [weierstrassCurve_10]

private lemma valuationEqN_2 {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} {n : ℕ}
    (h : (p : ℤ_[p]) ^ n ∣ x) (h' : ¬ (p : ℤ_[p]) ^ (n + 1) ∣ x) : x.valuation = n := by
  have hx : x ≠ 0 := by rintro rfl; exact h' (dvd_zero _)
  have h₁ := (PadicInt.mem_span_pow_iff_le_valuation x hx n).1 (Ideal.mem_span_singleton.2 h)
  have h₂ := mt (PadicInt.mem_span_pow_iff_le_valuation x hx (n + 1)).2
    (by rwa [Ideal.mem_span_singleton])
  omega

private lemma conductorExponentEqAdd (baseChangeInProof_7 : PrimeWeierstrassCurveCondition_2) (p : ℕ) [Fact p.Prime] (n : ℕ)
    (hn : (p : ℤ) ^ n ∣ -161051) (hn' : ¬ (p : ℤ) ^ (n + 1) ∣ -161051)
    (hc : n = 0 ∨ ¬ (p : ℤ) ∣ 496) :
    conductorExponent ((weierstrassCurve_10.baseChange ℚ).baseChange ℚ_[p]) + max n 1 = n + 1 := by
  have hΔ : (weierstrassCurve_10.baseChange ℤ_[p]).Δ = ((-161051 : ℤ) : ℤ_[p]) := by
    simp [baseChange, map_Δ, weierstrassCurveEqPow_5]
  have hc₄ : (weierstrassCurve_10.baseChange ℤ_[p]).c₄ = ((496 : ℤ) : ℤ_[p]) := by
    simp [baseChange, map_c₄, weierstrassCurveIdentity_3]
  have hdvd : (p : ℤ_[p]) ^ n ∣ (weierstrassCurve_10.baseChange ℤ_[p]).Δ := by
    rwa [hΔ, PadicInt.pow_p_dvd_int_iff]
  have hPrimeNatAbs : ¬ (p : ℤ_[p]) ^ (n + 1) ∣ (weierstrassCurve_10.baseChange ℤ_[p]).Δ := by
    rwa [hΔ, PadicInt.pow_p_dvd_int_iff]
  have hform : IsTateFormImpl (weierstrassCurve_10.baseChange ℤ_[p]) (.typeI n) := by
    refine ⟨hdvd, hPrimeNatAbs, hc.imp_right fun h => ?_⟩
    rwa [hc₄, ← pow_one (p : ℤ_[p]), PadicInt.pow_p_dvd_int_iff, pow_one]
  have hBaseChangeIdentity_3 : IsModelOf (weierstrassCurve_10.baseChange ℤ_[p])
      ((weierstrassCurve_10.baseChange ℚ).baseChange ℚ_[p]) := by
    refine ⟨1, ?_⟩
    ext <;> simp [weierstrassCurve_10] <;> norm_cast
  have hE : ((weierstrassCurve_10.baseChange ℚ).baseChange ℚ_[p]).Δ ≠ 0 := by
    simp [baseChange, map_Δ, weierstrassCurveEqPow_5]
  simpa [KodairaSymbol.componentCountImpl, valuationEqN_2 hdvd hPrimeNatAbs] using
    baseChangeInProof_7 p _ hE _ _ hBaseChangeIdentity_3 hform

theorem conductorCountConductor : CorollariesCondition_337 := by
  intro baseChangeInProof_7
  rw [ConductorWeierstrassCurveCondition_2, ← weierstrassCurveIdentity_15, ConductorCount.conductor,
    finprod_eq_single _ ⟨11, by norm_num⟩]
  · have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    have h := conductorExponentEqAdd baseChangeInProof_7 11 5 (by norm_num) (by norm_num)
      (Or.inr (by norm_num))
    simp only at h ⊢
    rw [show conductorExponent ((weierstrassCurve_10.baseChange ℚ).baseChange ℚ_[11]) = 1 by omega,
      pow_one]
  · intro q hq
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    have hq' : (q : ℕ) ≠ 11 := fun h => hq (Subtype.ext h)
    have hPrimeNatAbs : ¬ ((q : ℕ) : ℤ) ∣ -161051 := by
      rw [Int.dvd_neg, show (161051 : ℤ) = ((11 ^ 5 : ℕ) : ℤ) by norm_num,
        Int.natCast_dvd_natCast]
      exact fun h => hq' ((Nat.prime_dvd_prime_iff_eq q.2 (by norm_num)).1 (q.2.dvd_of_dvd_pow h))
    have h := conductorExponentEqAdd baseChangeInProof_7 q 0 (by simp) (by simpa using hPrimeNatAbs) (Or.inl rfl)
    rw [show conductorExponent ((weierstrassCurve_10.baseChange ℚ).baseChange ℚ_[q]) = 0 by omega,
      pow_zero]

end Corollaries
