module

public import P.SzpiroConjecture.ConductorCounting.CommSemiringDivisorsCondition

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConductorCountBounds Finset

private theorem powDvdX_12 {q c x : ℤ} (hq : Prime q) {i j : ℕ}
    (hc : ¬q ^ (i + 1) ∣ c) (h : q ^ (i + j) ∣ c * x) : q ^ j ∣ x := by
  rw [← emultiplicity_lt_iff_not_dvd] at hc
  rw [pow_dvd_iff_le_emultiplicity, emultiplicity_mul hq] at h
  rw [pow_dvd_iff_le_emultiplicity]
  generalize emultiplicity q c = d at hc h
  generalize emultiplicity q x = e at h ⊢
  induction d using ENat.recTopCoe with
  | top => exact absurd hc not_top_lt
  | coe d =>
    induction e using ENat.recTopCoe with
    | top => exact le_top
    | coe e => norm_cast at hc h ⊢; omega

private theorem powDvdB {p : ℕ} (hp : p = 2 ∨ p = 3) {A B : ℤ}
    (hred : CorollariesConductorCountCondition p A B) (hD : (p : ℤ) ^ 12 ∣ negCubicDiscr A B) : ¬(p : ℤ) ^ 6 ∣ B := by
  intro hB
  have hq : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (by rcases hp with rfl | rfl <;> norm_num)
  refine hred ⟨?_, hB⟩
  have hB2 : (p : ℤ) ^ 12 ∣ 27 * B ^ 2 :=
    Dvd.dvd.mul_left (by simpa [← pow_mul] using pow_dvd_pow_of_dvd hB 2) 27
  have hA3 : (p : ℤ) ^ (2 + 10) ∣ 4 * A ^ 3 := by
    rw [show 4 * A ^ 3 = negCubicDiscr A B - 27 * B ^ 2 by unfold negCubicDiscr; ring]
    exact dvd_sub hD hB2
  have h10Impl := powDvdX_12 hq (by rcases hp with rfl | rfl <;> norm_num) hA3
  rw [pow_three] at h10Impl
  by_contra hA
  have h7 := powDvdX_12 (i := 3) (j := 7) hq hA h10Impl
  exact hA (powDvdX_12 (i := 3) hq hA h7)

private theorem powDivisibility_100 {p k : ℕ} (hp : p = 2 ∨ p = 3) (hk : 12 ≤ k)
    {A B B' : ℤ} (hred : CorollariesConductorCountCondition p A B) (hD : (p : ℤ) ^ k ∣ negCubicDiscr A B)
    (hD' : (p : ℤ) ^ k ∣ negCubicDiscr A B') :
    (p : ℤ) ^ (k - 9) ∣ B - B' ∨ (p : ℤ) ^ (k - 9) ∣ B + B' := by
  have hq : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (by rcases hp with rfl | rfl <;> norm_num)
  have hB := powDvdB hp hred ((pow_dvd_pow _ hk).trans hD)
  have hX : (p : ℤ) ^ (3 + (6 + (k - 9))) ∣ 27 * ((B - B') * (B + B')) := by
    rw [show 3 + (6 + (k - 9)) = k by omega,
      show 27 * ((B - B') * (B + B')) = negCubicDiscr A B - negCubicDiscr A B' by unfold negCubicDiscr; ring]
    exact dvd_sub hD hD'
  have hX' := powDvdX_12 hq (by rcases hp with rfl | rfl <;> norm_num) hX
  by_cases h7 : (p : ℤ) ^ 7 ∣ B - B'
  · have hMulLeMulOfNonnegLeftIdentity : ¬(p : ℤ) ^ 7 ∣ B + B' := fun hMulLeMulOfNonnegLeftIdentity ↦ hB <|
      powDvdX_12 (i := 1) hq (by rcases hp with rfl | rfl <;> norm_num) <|
        show (p : ℤ) ^ (1 + 6) ∣ 2 * B by
          rw [show 2 * B = (B - B') + (B + B') by ring]; exact dvd_add h7 hMulLeMulOfNonnegLeftIdentity
    exact Or.inl (powDvdX_12 hq hMulLeMulOfNonnegLeftIdentity (by rwa [mul_comm] at hX'))
  · exact Or.inr (powDvdX_12 hq h7 hX')

open Classical in
private theorem rangeLePow_24 {p k M : ℕ} (hp : p = 2 ∨ p = 3) (hKLtM : k ≤ M) (A : ℤ) :
    #{b ∈ range (p ^ M) | CorollariesConductorCountCondition p A (b : ℕ) ∧ (p : ℤ) ^ k ∣ negCubicDiscr A (b : ℕ)} * p ^ k ≤
      p ^ 12 * p ^ M := by
  set s := {b ∈ range (p ^ M) | CorollariesConductorCountCondition p A (b : ℕ) ∧ (p : ℤ) ^ k ∣ negCubicDiscr A (b : ℕ)}
  have hp1 : 1 ≤ p := by rcases hp with rfl | rfl <;> norm_num
  rcases le_total k 12 with hk | hk
  · rw [mul_comm (p ^ 12)]
    refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right hp1 hk)
    exact (card_filter_le _ _).trans (card_range _).le
  rcases s.eq_empty_or_nonempty with hs | ⟨b₀, hb₀⟩
  · simp [hs]
  have valuationEqOneIffNotMem := (mem_filter.1 hb₀).2
  set n := p ^ (k - 9)
  have hn : 0 < n := by positivity
  have hMap_294 : ∀ b ∈ s, (b : ℤ) ≡ b₀ [ZMOD n] ∨ (b : ℤ) ≡ -b₀ [ZMOD n] := by
    intro b hb
    rcases powDivisibility_100 hp hk valuationEqOneIffNotMem.1 valuationEqOneIffNotMem.2 (mem_filter.1 hb).2.2 with h | h
    · exact Or.inl (Int.modEq_iff_dvd.2 (by push_cast [n]; exact h))
    · refine Or.inr (Int.modEq_iff_dvd.2 ?_)
      rw [show -(b₀ : ℤ) - b = -(b₀ + b) by ring, dvd_neg]
      push_cast [n]; exact h
  have hcard : #s ≤ #(range (p ^ (M - (k - 9))) ×ˢ (univ : Finset Bool)) := by
    refine card_le_card_of_injOn (fun b ↦ (b / n, decide ((b : ℤ) ≡ b₀ [ZMOD n]))) ?_ ?_
    · intro b hb
      simp only [coe_product, coe_range, coe_univ, Set.mem_prod, Set.mem_Iio, Set.mem_univ,
        and_true]
      rw [Nat.div_lt_iff_lt_mul hn, ← pow_add, show M - (k - 9) + (k - 9) = M by omega]
      exact mem_range.1 (mem_filter.1 hb).1
    · intro b hb b' hb' hbb'
      simp only [Prod.mk.injEq, decide_eq_decide] at hbb'
      have hmodImpl : (b : ℤ) ≡ b' [ZMOD n] := by
        rcases hMap_294 b hb with h | h
        · exact h.trans (hbb'.2.1 h).symm
        · rcases hMap_294 b' hb' with h' | h'
          · exact (hbb'.2.2 h').trans h'.symm
          · exact h.trans h'.symm
      have discriminantInProof_6 : b % n = b' % n := Int.natCast_modEq_iff.1 hmodImpl
      calc b = n * (b / n) + b % n := (Nat.div_add_mod b n).symm
        _ = n * (b' / n) + b' % n := by rw [hbb'.1, discriminantInProof_6]
        _ = b' := Nat.div_add_mod b' n
  simp only [card_product, card_range, card_univ, Fintype.card_bool] at hcard
  calc #s * p ^ k ≤ p ^ (M - (k - 9)) * 2 * p ^ k := Nat.mul_le_mul_right _ hcard
    _ = 2 * p ^ (M - (k - 9) + k) := by ring
    _ = 2 * p ^ (M + 9) := by rw [show M - (k - 9) + k = M + 9 by omega]
    _ ≤ p ^ 3 * p ^ (M + 9) := Nat.mul_le_mul_right _ (by rcases hp with rfl | rfl <;> norm_num)
    _ = p ^ 12 * p ^ M := by ring

theorem sumLeSumRange : RangeCorollariesCondition := by
  intro p hp k M hKLtM
  classical
  have hp0 : (0 : ℝ) < p := by rcases hp with rfl | rfl <;> norm_num
  have h := sum_le_sum fun a (_ : a ∈ range (p ^ M)) ↦ rangeLePow_24 hp hKLtM (a : ℤ)
  rw [← sum_mul, sum_const, card_range, smul_eq_mul] at h
  have mulLeAdd : ∀ a : ℕ, ∑ b ∈ range (p ^ M),
      corollariesConductorCount (CorollariesConductorCountCondition p a b ∧ (p : ℤ) ^ k ∣ negCubicDiscr a b) =
        #{b ∈ range (p ^ M) | CorollariesConductorCountCondition p a (b : ℕ) ∧ (p : ℤ) ^ k ∣ negCubicDiscr a (b : ℕ)} := by
    intro a
    rw [natCast_card_filter]
    exact sum_congr rfl fun b _ ↦ by unfold corollariesConductorCount; split_ifs <;> rfl
  have hPDvdM : (0 : ℝ) < ((p ^ M : ℕ) : ℝ) := by rw [Nat.cast_pow]; exact pow_pos hp0 M
  simp only [rangeInProof_10, mulLeAdd]
  rw [div_le_div_iff₀ (pow_pos hPDvdM 2) (pow_pos hp0 k)]
  have h' : ((∑ a ∈ range (p ^ M), #{b ∈ range (p ^ M) |
      CorollariesConductorCountCondition p a (b : ℕ) ∧ (p : ℤ) ^ k ∣ negCubicDiscr a (b : ℕ)} : ℕ) : ℝ) * (p : ℝ) ^ k ≤
        (p : ℝ) ^ 12 * ((p ^ M : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast h.trans_eq (by ring)
  push_cast at h' ⊢
  exact h'

end Corollaries.ConductorCount
