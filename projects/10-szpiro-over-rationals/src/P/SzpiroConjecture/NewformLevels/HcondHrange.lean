module
public import P.SzpiroConjecture.NewformLevels.CorollariesCondition2

@[expose] public section

namespace Corollaries

private theorem natAbsIdentity_43 (W : WeierstrassCurve ℤ)
    (h : IsCoprime W.Δ W.c₄) : corollariesInProof_3 W = ∏ q ∈ W.Δ.natAbs.primeFactors, q := by
  unfold corollariesInProof_3 natAbsPrimeFactors
  refine Finset.prod_congr rfl fun q hq => ?_
  obtain ⟨hprime, hdvd, -⟩ := Nat.mem_primeFactors.mp hq
  have hnot : ¬ (q : ℤ) ∣ W.c₄ := fun hc => by
    have hunit : IsUnit (q : ℤ) := h.isUnit_of_dvd' (Int.natCast_dvd.mpr hdvd) hc
    have honeImpl : q = 1 := by simpa using Int.isUnit_iff_natAbs_eq.mp hunit
    exact hprime.one_lt.ne' honeImpl
  simp [hnot]

theorem hcondHrange : CorollariesCondition_363 := by
  intro discrInProof_4 K hK naturalInequalityAt_7 W p hΔ hcop hN hp hPowBound_90
  have hcondImpl : 3 ^ 350 * K ^ 7 ≤ corollariesInProof_3 W := by
    rwa [natAbsIdentity_43 W hcop]
  obtain ⟨e, ⟨hinj, hrange⟩, hMem_20⟩ := discrInProof_4.2 K hK naturalInequalityAt_7 W p hΔ hcop hcondImpl hp hPowBound_90
  refine ⟨e, hinj, hrange, fun g => ?_⟩
  obtain ⟨σ, hσ⟩ := hMem_20 g
  refine ⟨σ.toRingEquiv, fun v => ?_⟩
  rw [← hσ v]
  rfl

end Corollaries
