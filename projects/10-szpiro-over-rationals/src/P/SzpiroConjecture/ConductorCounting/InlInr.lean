module

public import P.SzpiroConjecture.ConductorCounting.CommSemiringDivisorsCondition

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConductorCountBounds

private theorem filterEqZMOD {V Z : ℝ} {m : ℕ} {a b : ℤ} {S : Finset (ℤ × ℤ)}
    (hS : ∀ q : ℤ × ℤ, q ∈ S ↔ negCubicDiscr q.1 q.2 ≠ 0 ∧ ((|negCubicDiscr q.1 q.2| : ℤ) : ℝ) ≤ V ∧
      ((|q.1| ^ 3 : ℤ) : ℝ) ≤ Z ∧ q.1 ≡ a [ZMOD m] ∧ q.2 ≡ b [ZMOD m])
    (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
    ((S.filter fun q => 0 < σ * negCubicDiscr q.1 q.2 : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) =
      {q : ℤ × ℤ | q ∈ corollariesInProof_20 σ V Z ∧ q.1 ≡ a [ZMOD m] ∧ q.2 ≡ b [ZMOD m]} := by
  ext q
  have habs : 0 < σ * negCubicDiscr q.1 q.2 → |negCubicDiscr q.1 q.2| = σ * negCubicDiscr q.1 q.2 := by
    rcases hσ with rfl | rfl <;> intro h
    · rw [one_mul] at h ⊢; exact abs_of_pos h
    · rw [neg_one_mul] at h ⊢; exact abs_of_neg (neg_pos.mp h)
  simp only [Finset.coe_filter, hS, corollariesInProof_20, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨-, hV, hZImpl, ha, hb⟩, hpos⟩
    exact ⟨⟨hpos, habs hpos ▸ hV, hZImpl⟩, ha, hb⟩
  · rintro ⟨⟨hpos, hV, hZImpl⟩, ha, hb⟩
    refine ⟨⟨fun h => ?_, habs hpos ▸ hV, hZImpl, ha, hb⟩, hpos⟩
    rw [h, mul_zero] at hpos
    exact lt_irrefl 0 hpos

theorem inlInr_94 : LiftPrimeCondition := by
  intro hLtInProof_10 hUopenInProof V Z hV eqvInProof_56 hZImpl m hm a b S hS
  have h1 := hUopenInProof 1 (Or.inl rfl)
  have h2 := hUopenInProof (-1) (Or.inr rfl)
  have hPowEqLeTrans_7 : 1 ≤ Z ^ ((1 : ℝ) / 3) := Real.one_le_rpow hZImpl (by norm_num)
  have houseNonneg : 0 ≤ V ^ ((1 : ℝ) / 2) + V * Z ^ (-(1 : ℝ) / 6) := by positivity
  rcases lt_or_ge V 1 with hV1 | hV1
  · have hS0 : S = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun q hq => ?_
      obtain ⟨hNeInProof, hle, -⟩ := (hS q).mp hq
      have : (1 : ℝ) ≤ ((|negCubicDiscr q.1 q.2| : ℤ) : ℝ) := by
        exact_mod_cast Int.one_le_abs hNeInProof
      linarith
    have hm2Impl : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hm)
    have hPowEqRpowLeOne : V ^ ((5 : ℝ) / 6) ≤ 1 := Real.rpow_le_one hV.le hV1.le (by norm_num)
    have coeffInProof_52 : 0 ≤ corollariesConductorCount_4 * V ^ ((5 : ℝ) / 6) / (m : ℝ) ^ 2 := by
      unfold corollariesConductorCount_4; have := h1.2.1; have := h2.2.1; positivity
    have hmainImpl : corollariesConductorCount_4 * V ^ ((5 : ℝ) / 6) / (m : ℝ) ^ 2 ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      unfold corollariesConductorCount_4
      nlinarith [h1.2.1, h1.2.2.1, h2.2.1, h2.2.2.1, Real.rpow_nonneg hV.le ((5 : ℝ) / 6)]
    rw [hS0, Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg coeffInProof_52]
    linarith
  · have hcard : (S.card : ℝ) =
        ({q : ℤ × ℤ | q ∈ corollariesInProof_20 1 V Z ∧ q.1 ≡ a [ZMOD m] ∧ q.2 ≡ b [ZMOD m]}.ncard : ℕ) +
        ({q : ℤ × ℤ | q ∈ corollariesInProof_20 (-1) V Z ∧ q.1 ≡ a [ZMOD m] ∧ q.2 ≡ b [ZMOD m]}.ncard :
          ℕ) := by
      rw [← filterEqZMOD hS 1 (Or.inl rfl), ← filterEqZMOD hS (-1) (Or.inr rfl),
        Set.ncard_coe_finset, Set.ncard_coe_finset, ← Nat.cast_add]
      congr 1
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext q
        simp only [Finset.mem_union, Finset.mem_filter, one_mul, neg_one_mul, neg_pos]
        constructor
        · intro hq
          rcases lt_trichotomy (negCubicDiscr q.1 q.2) 0 with h | h | h
          · exact Or.inr ⟨hq, h⟩
          · exact absurd h ((hS q).mp hq).1
          · exact Or.inl ⟨hq, h⟩
        · rintro (⟨hq, -⟩ | ⟨hq, -⟩) <;> exact hq
      · rw [Finset.disjoint_filter]
        intro q _ h
        simp only [neg_one_mul, neg_pos, not_lt]
        exact (one_mul (negCubicDiscr q.1 q.2) ▸ h).le
    have e1 := hLtInProof_10 1 (Or.inl rfl) V Z hV1 eqvInProof_56 m hm a b
    have e2 := hLtInProof_10 (-1) (Or.inr rfl) V Z hV1 eqvInProof_56 m hm a b
    rw [hcard, corollariesConductorCount_4, add_mul, add_div]
    rw [abs_le] at e1 e2 ⊢
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]

end Corollaries.ConductorCount
