module

public import P.EllipticGaloisImages.NonSurjectiveHeightBounds.CorollariesCondition

@[expose] public section

namespace Corollaries.WeierstrassCurveBaseChangeTheory

open AbcStatement WeierstrassCurve

private lemma naturalRadicalIdentity {W : WeierstrassCurve ℤ} (h : IsCoprime W.Δ W.c₄) :
    corollariesInProof_3 W = naturalRadical W.Δ.natAbs := by
  unfold corollariesInProof_3 natAbsPrimeFactors naturalRadical
  refine Finset.prod_congr rfl fun p hp ↦ ite_eq_right_iff.mpr fun hpc ↦ ?_
  have integerInProof_22 : (p : ℤ) ∣ W.Δ := Int.ofNat_dvd_left.mpr (Nat.dvd_of_mem_primeFactors hp)
  have hu := h.isUnit_of_dvd' integerInProof_22 hpc
  rw [Int.isUnit_iff_natAbs_eq, Int.natAbs_natCast] at hu
  exact ((Nat.prime_of_mem_primeFactors hp).one_lt.ne' hu).elim

private lemma naturalRadicalLeN {n : ℕ} (hn : n ≠ 0) : naturalRadical n ≤ n :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)

theorem natAbsNeZero_2 : CorollariesCondition_382 := by
  intro M hM W p hΔ hcop hN hp hPowBound_90
  by_contra hbig
  obtain ⟨-, hIdealIdentity_13⟩ := hM W p hΔ hcop hp hPowBound_90 hbig
  rw [naturalRadicalIdentity hcop] at hN
  have := naturalRadicalLeN (Int.natAbs_ne_zero.mpr hΔ)
  omega

end Corollaries.WeierstrassCurveBaseChangeTheory
