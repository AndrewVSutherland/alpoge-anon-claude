module
public import P.DiophantineApplications.PolynomialValueRadicals.CastRingHomSeparableCondition
public import P.DiophantineApplications.ProgressionPerfectPowers.CoeffCard

@[expose] public section

namespace Corollaries

open AbcStatement Polynomial

theorem maxLeCard_2 {K : ℕ → ℕ → ℕ → ℕ} (hK : CastRingHomSeparableCondition_6 K) (W n : ℕ)
    {s : Finset ℕ} (hs : s ⊆ Finset.range W) {a b : ℕ} (ha : 0 < a) (hab : a.Coprime b) :
    max (a : ℝ) (b : ℝ) ^ ((s.card : ℝ) - 2 - 1 / ((n : ℝ) + 1)) ≤
      (K s.card (W ^ s.card) n : ℝ) * (naturalRadical (∏ t ∈ s, (a + t * b)) : ℝ) := by
  have hcop : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hab
  have hcast : (∏ t ∈ s, ((a : ℤ) + (t : ℤ) * (b : ℤ))) = ((∏ t ∈ s, (a + t * b) : ℕ) : ℤ) := by
    push_cast; rfl
  have hpos : 0 < ∏ t ∈ s, (a + t * b) :=
    Finset.prod_pos fun t _ => lt_of_lt_of_le ha (Nat.le_add_right _ _)
  have hNeInProof : rangeNatDegree (∏ t ∈ s, (X + C (t : ℤ))) a b ≠ 0 := by
    rw [prodIdentity_41, hcast]
    exact_mod_cast hpos.ne'
  have h := hK _ (prodMemCastRingHom s) (W ^ s.card) n (coeffCard_2 hs) a b hcop hNeInProof
  rw [natDegreeEqCard_2, prodIdentity_41, hcast, Int.natAbs_natCast] at h
  simpa using h

end Corollaries
