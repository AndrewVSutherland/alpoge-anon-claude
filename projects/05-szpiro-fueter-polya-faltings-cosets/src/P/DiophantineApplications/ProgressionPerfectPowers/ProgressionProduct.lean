module
public import P.DiophantineApplications.PolynomialValueRadicals.QualitativeNaturalAbcCondition

@[expose] public section

namespace Corollaries

def progressionProduct (n d k : ℕ) : ℕ := ∏ i ∈ Finset.range k, (n + i * d)

def corollariesInProof_22 (n d k : ℕ) : ℕ := n + (k - 1) * d

def IsPerfectPowerProgression (n d k y l : ℕ) : Prop :=
  0 < n ∧ 0 < d ∧ n.Coprime d ∧ 2 ≤ l ∧ progressionProduct n d k = y ^ l

def primeFactorsFilter_3 (K m : ℕ) : ℕ := ∏ p ∈ m.primeFactors.filter (· < K), p

end Corollaries
