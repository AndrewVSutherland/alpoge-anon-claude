module
public import P.EllipticGaloisImages.FrobeniusAtPrimes.MaxDistinct
public import P.EllipticGaloisImages.FrobeniusAtPrimes.PowLeMax

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



theorem powLeFinrank_2 (errInProof_16 : NumberFieldPrimeCondition_2) {K : Type} [Field K] [NumberField K]
    (x : Fin 4 → K) (hx : ∀ k, x k ≠ 0) (h : ℝ) (hh : 0 ≤ h)
    (hsum : ∑ k, ht (x k) ≤ 4 * h + 4 * Real.log 3456) (p : ℕ) (hp : p.Prime) :
    (p : ℝ) ^ (1 / 4 : ℝ) ≤ 10 ^ 40 * finrank ℚ K * maxInProof_11 (finrank ℚ K) |(discr K : ℝ)| h *
      (h + log p ^ 3) ∨
    (1000 ≤ p ∧ ∃ (l : ℕ) (q : HeightOneSpectrum (𝓞 K)), l.Prime ∧ 5 ≤ l ∧ l ≠ p ∧ l % 12 = 1 ∧
      (l : ℝ) ≤ maxInProof_11 (finrank ℚ K) |(discr K : ℝ)| h ∧ (3 * l : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ) ∧
      Ideal.absNorm q.asIdeal = l ∧ ∀ k, vAdd q (x k) = 0) := by
  have hd : 1 ≤ finrank ℚ K := Module.finrank_pos
  have hD : 1 ≤ (discr K).natAbs := Int.natAbs_pos.2 (discr_ne_zero K)
  have hcast : (((discr K).natAbs : ℕ) : ℝ) = |(discr K : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [← hcast]
  have hp2 := hp.two_le
  by_cases hLeTransIdentity_45 : p < 1000
  · exact Or.inl (powLeMax_3 _ _ h p hd hD hh hp2 hLeTransIdentity_45)
  replace hLeTransIdentity_45 := not_lt.mp hLeTransIdentity_45
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hpp : (p : ℝ) ^ (1 / 4 : ℝ) ≤ p := by
    calc (p : ℝ) ^ (1 / 4 : ℝ) ≤ (p : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
      _ = p := Real.rpow_one _
  rcases maxDistinct_3 errInProof_16 x hx h hh hsum p with
    hpB | ⟨l, q, hl, hLBound, hlpImpl, hLogEqLogLeSelf, hlB, hqnImpl, hunit⟩
  · rw [← hcast] at hpB
    left
    apply powLeMax_13 _ _ h p hd hD hh hp2
    linarith
  · rw [← hcast] at hlB
    by_cases h3 : (p : ℝ) ^ (1 / 4 : ℝ) ≤ 3 * l
    · left
      apply powLeMax_13 _ _ h p hd hD hh hp2
      linarith
    · replace h3 := not_le.mp h3
      exact Or.inr ⟨hLeTransIdentity_45, l, q, hl, hLBound, hlpImpl, hLogEqLogLeSelf, hlB, h3, hqnImpl, hunit⟩

end Corollaries
