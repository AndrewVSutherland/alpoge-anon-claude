module

public import P.SzpiroConjecture.ConductorCounting.CardConditionCondition

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConductorCountBounds Finset Real

private def toNatInProof_9 (m : ℕ) (q : ℤ × ℤ) : ℕ × ℕ :=
  ((q.1 % (m : ℤ)).toNat, (q.2 % (m : ℤ)).toNat)

private theorem toNatIffZMOD_2 {m a : ℕ} (ha : a < m) (x : ℤ) :
    (x % (m : ℤ)).toNat = a ↔ x ≡ a [ZMOD m] := by
  have h0 : 0 ≤ x % (m : ℤ) := Int.emod_nonneg x (by omega)
  have ha' : (a : ℤ) < m := by exact_mod_cast ha
  rw [Int.ModEq, Int.emod_eq_of_lt (by positivity : (0 : ℤ) ≤ a) ha']
  omega

private theorem toNatMemRange {m : ℕ} (hm : 0 < m) (q : ℤ × ℤ) :
    toNatInProof_9 m q ∈ range m ×ˢ range m := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have h1 := Int.emod_nonneg q.1 hm'.ne'
  have h2 := Int.emod_lt_of_pos q.1 hm'
  have h3 := Int.emod_nonneg q.2 hm'.ne'
  have h4 := Int.emod_lt_of_pos q.2 hm'
  simp only [toNatInProof_9, mem_product, mem_range]
  omega

private theorem toNatIffZMOD {m : ℕ} {p : ℕ × ℕ} (hp : p ∈ range m ×ˢ range m)
    (q : ℤ × ℤ) : toNatInProof_9 m q = p ↔ q.1 ≡ p.1 [ZMOD m] ∧ q.2 ≡ p.2 [ZMOD m] := by
  rw [mem_product, mem_range, mem_range] at hp
  rw [toNatInProof_9, Prod.ext_iff, toNatIffZMOD_2 hp.1, toNatIffZMOD_2 hp.2]

private theorem powBoundInProof_1224 {n : ℕ} {X V : ℝ} (hn : 1 ≤ n) (hX : 1 ≤ X) (hV0 : 0 ≤ V)
    (hV : V ≤ n * X) :
    16 * ((X ^ 2) ^ ((1 : ℝ) / 3) + V ^ ((1 : ℝ) / 2) + V * (X ^ 2) ^ (-(1 : ℝ) / 6)) ≤
      48 * n * X ^ ((2 : ℝ) / 3) := by
  have hClosedBallMembership : 0 < X := zero_lt_one.trans_le hX
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpowImpl : ∀ r : ℝ, (X ^ 2) ^ r = X ^ (2 * r) := fun r => by
    rw [← rpow_natCast, ← rpow_mul hClosedBallMembership.le]; norm_num
  rw [hpowImpl, hpowImpl]
  have hXe : 0 ≤ X ^ ((2 : ℝ) / 3) := rpow_nonneg hClosedBallMembership.le _
  have h1 : X ^ (2 * ((1 : ℝ) / 3)) ≤ n * X ^ ((2 : ℝ) / 3) := by
    rw [show 2 * ((1 : ℝ) / 3) = 2 / 3 by norm_num]
    exact le_mul_of_one_le_left hXe hn1
  have h2 : V ^ ((1 : ℝ) / 2) ≤ n * X ^ ((2 : ℝ) / 3) := by
    calc V ^ ((1 : ℝ) / 2) ≤ (n * X) ^ ((1 : ℝ) / 2) := rpow_le_rpow hV0 hV (by norm_num)
      _ = (n : ℝ) ^ ((1 : ℝ) / 2) * X ^ ((1 : ℝ) / 2) := mul_rpow (by positivity) hClosedBallMembership.le
      _ ≤ (n : ℝ) ^ (1 : ℝ) * X ^ ((2 : ℝ) / 3) :=
          mul_le_mul (rpow_le_rpow_of_exponent_le hn1 (by norm_num))
            (rpow_le_rpow_of_exponent_le hX (by norm_num)) (rpow_nonneg hClosedBallMembership.le _) (by positivity)
      _ = n * X ^ ((2 : ℝ) / 3) := by rw [rpow_one]
  have h3 : V * X ^ (2 * (-(1 : ℝ) / 6)) ≤ n * X ^ ((2 : ℝ) / 3) := by
    have hsplit : X ^ ((2 : ℝ) / 3) = X * X ^ (2 * (-(1 : ℝ) / 6)) := by
      rw [← rpow_one_add' hClosedBallMembership.le (by norm_num)]; norm_num
    rw [hsplit, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hV (rpow_nonneg hClosedBallMembership.le _)
  linarith

private noncomputable def factorizationProd_4 (f : ℕ → ℤ → ℤ → ℕ) (X : ℝ) (n : ℕ) (p : ℕ × ℕ) : ℝ :=
  factorizationProd n p.1 p.2 *
    (corollariesConductorCount_4 * (factorizationProd_2 f n p.1 p.2 * X) ^ ((5 : ℝ) / 6) / ((n ^ 6 : ℕ) : ℝ) ^ 2)

private theorem toNatZeroLtOne (hcountImpl : CardNcardCondition) (hper : ZMODCondition_3)
    (hbdImpl : FactorizationProdCondition) {f : ℕ → ℤ → ℤ → ℕ} (hf : ZMODCondition_2 f) {n : ℕ} {X : ℝ}
    (hn : 1 ≤ n) (hNLeX : (n : ℝ) ≤ X) {U : Finset (ℤ × ℤ)}
    (hU : ∀ q ∈ U, negCubicDiscr q.1 q.2 ≠ 0 ∧ ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2)
    (corollariesInProof_536 : ∀ q : ℤ × ℤ, negCubicDiscr q.1 q.2 ≠ 0 → ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2 →
      ((|negCubicDiscr q.1 q.2| : ℤ) : ℝ) ≤ n * X → q ∈ U)
    {p : ℕ × ℕ} (hp : p ∈ range (n ^ 6) ×ˢ range (n ^ 6)) :
    |∑ q ∈ U with toNatInProof_9 (n ^ 6) q = p, factorizationProd_3 f X n q.1 q.2 - factorizationProd_4 f X n p| ≤
      48 * n * X ^ ((2 : ℝ) / 3) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hX : 1 ≤ X := hn1.trans hNLeX
  have hClosedBallMembership : 0 < X := zero_lt_one.trans_le hX
  have hMap_294 : ∀ q ∈ {q ∈ U | toNatInProof_9 (n ^ 6) q = p},
      factorizationProd n q.1 q.2 = factorizationProd n p.1 p.2 ∧
      (factorizationProd n p.1 p.2 ≠ 0 → factorizationProd_2 f n q.1 q.2 = factorizationProd_2 f n p.1 p.2) := by
    intro q hq
    rw [mem_filter, toNatIffZMOD hp] at hq
    have h := hper f hf n q.1 q.2 p.1 p.2 (by exact_mod_cast hq.2.1) (by exact_mod_cast hq.2.2)
    exact ⟨h.1, fun hs => h.2 (h.1 ▸ hs)⟩
  rcases eq_or_ne (factorizationProd n p.1 p.2) 0 with hs | hs
  · have hzeroImpl : ∑ q ∈ U with toNatInProof_9 (n ^ 6) q = p, factorizationProd_3 f X n q.1 q.2 = 0 :=
      sum_eq_zero fun q hq => by simp [factorizationProd_3, (hMap_294 q hq).1, hs]
    rw [hzeroImpl, factorizationProd_4, hs]
    simp only [Int.cast_zero, zero_mul, sub_zero, abs_zero]
    positivity
  set v := factorizationProd_2 f n p.1 p.2
  have hvImpl := (hbdImpl f n p.1 p.2).2 hn
  set S := {q ∈ U | toNatInProof_9 (n ^ 6) q = p ∧ ((|negCubicDiscr q.1 q.2| : ℤ) : ℝ) ≤ v * X}
  have hsum : ∑ q ∈ U with toNatInProof_9 (n ^ 6) q = p, factorizationProd_3 f X n q.1 q.2 =
      factorizationProd n p.1 p.2 * (S.card : ℝ) := by
    rw [card_filter, Nat.cast_sum, mul_sum, sum_filter]
    refine sum_congr rfl fun q hq => ?_
    by_cases hqp : toNatInProof_9 (n ^ 6) q = p
    · have hq' : q ∈ {q ∈ U | toNatInProof_9 (n ^ 6) q = p} := mem_filter.2 ⟨hq, hqp⟩
      simp only [hqp, true_and, factorizationProd_3, (hMap_294 q hq').1, (hMap_294 q hq').2 hs, corollariesConductorCount]
      split_ifs <;> simp
    · simp [hqp]
  have hS : ∀ q : ℤ × ℤ, q ∈ S ↔ negCubicDiscr q.1 q.2 ≠ 0 ∧
      ((|negCubicDiscr q.1 q.2| : ℤ) : ℝ) ≤ v * X ∧ ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2 ∧
      q.1 ≡ p.1 [ZMOD (n ^ 6 : ℕ)] ∧ q.2 ≡ p.2 [ZMOD (n ^ 6 : ℕ)] := by
    intro q
    rw [mem_filter, toNatIffZMOD hp]
    constructor
    · rintro ⟨hq, hclImpl, hD⟩
      exact ⟨(hU q hq).1, hD, (hU q hq).2, hclImpl⟩
    · rintro ⟨hD0, hD, hA, hclImpl⟩
      refine ⟨corollariesInProof_536 q hD0 hA (hD.trans ?_), hclImpl, hD⟩
      exact mul_le_mul_of_nonneg_right hvImpl.2 hClosedBallMembership.le
  have eqvInProof_56 : v * X ≤ X ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (hvImpl.2.trans hNLeX) hClosedBallMembership.le
  have hcnt := hcountImpl (v * X) (X ^ 2) (mul_pos hvImpl.1 hClosedBallMembership) eqvInProof_56 (one_le_pow₀ hX) (n ^ 6)
    (Nat.one_le_iff_ne_zero.2 (by positivity)) p.1 p.2 S hS
  have hs1 : |(factorizationProd n p.1 p.2 : ℝ)| ≤ 1 := by exact_mod_cast (hbdImpl f n p.1 p.2).1
  rw [hsum, factorizationProd_4, ← mul_sub, abs_mul]
  calc |(factorizationProd n p.1 p.2 : ℝ)| *
        |(S.card : ℝ) - corollariesConductorCount_4 * (v * X) ^ ((5 : ℝ) / 6) / ((n ^ 6 : ℕ) : ℝ) ^ 2|
      ≤ 1 * (16 * ((X ^ 2) ^ ((1 : ℝ) / 3) + (v * X) ^ ((1 : ℝ) / 2) +
          v * X * (X ^ 2) ^ (-(1 : ℝ) / 6))) :=
        mul_le_mul hs1 hcnt (abs_nonneg _) zero_le_one
    _ ≤ 48 * n * X ^ ((2 : ℝ) / 3) := by
        rw [one_mul]
        exact powBoundInProof_1224 hn hX (mul_pos hvImpl.1 hClosedBallMembership).le
          (mul_le_mul_of_nonneg_right hvImpl.2 hClosedBallMembership.le)

theorem hcountCastNonneg : ZMODConditionCondition := by
  intro hcountImpl hper hbdImpl f hf n X hn hNLeX U hU corollariesInProof_536
  have hm : 0 < n ^ 6 := by positivity
  have hClosedBallMembership : 0 ≤ X := (Nat.cast_nonneg n).trans hNLeX
  have hmainImpl : corollariesConductorCount_4 * rangeFactorizationProd f n * X ^ ((5 : ℝ) / 6) =
      ∑ p ∈ range (n ^ 6) ×ˢ range (n ^ 6), factorizationProd_4 f X n p := by
    rw [sum_product, rangeFactorizationProd, rangeInProof_10]
    simp only [factorizationProd_4, mul_sum, sum_mul, sum_div]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [mul_rpow ((hbdImpl f n a b).2 hn).1.le hClosedBallMembership]
    ring
  rw [hmainImpl, ← sum_fiberwise_of_maps_to (fun q _ => toNatMemRange hm q), ← sum_sub_distrib]
  calc |∑ p ∈ range (n ^ 6) ×ˢ range (n ^ 6),
        (∑ q ∈ U with toNatInProof_9 (n ^ 6) q = p, factorizationProd_3 f X n q.1 q.2 -
          factorizationProd_4 f X n p)|
      ≤ ∑ p ∈ range (n ^ 6) ×ˢ range (n ^ 6),
          |∑ q ∈ U with toNatInProof_9 (n ^ 6) q = p, factorizationProd_3 f X n q.1 q.2 -
            factorizationProd_4 f X n p| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ range (n ^ 6) ×ˢ range (n ^ 6), 48 * (n : ℝ) * X ^ ((2 : ℝ) / 3) :=
        sum_le_sum fun p hp => toNatZeroLtOne hcountImpl hper hbdImpl hf hn hNLeX hU corollariesInProof_536 hp
    _ = 48 * (n : ℝ) ^ 13 * X ^ ((2 : ℝ) / 3) := by
        rw [sum_const, card_product, card_range, nsmul_eq_mul]
        push_cast
        ring

end Corollaries.ConductorCount
