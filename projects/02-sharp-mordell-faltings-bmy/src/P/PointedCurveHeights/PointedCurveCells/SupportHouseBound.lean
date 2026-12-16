import P.PointedCurveHeights.PointedCurveCells.SupportHouse

noncomputable section

open PowerSeries Finset

namespace Arithmetic.MilnorWood.GenusImpl.PointedCurveCells.RingSeminormHineqTheory
open Arithmetic.MilnorWood.GenusImpl.PointedCurveCells.SumIcoIcoCommCoeffZeroXMulTheory_2

variable {R : Type} [CommRing R]

theorem supportHouseBound_36 {ν : RingSeminorm R} (hν : ν 1 ≤ 1) {a b K : ℕ} {t : R} {Y P : PowerSeries R}
    {ι : Type} {L : Finset ι} {c : ι → R} {e f g : ι → ℕ} {r x δ A : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) (hValueNonneg : 0 ≤ δ) (hδ1 : δ ≤ 1) (hA : 0 ≤ A) (hP0 : constantCoeff P = 0)
    (hP : C t * ((Y ^ b - 1) - P * ∑ j ∈ range a, ((1 + P) ^ j - 1) -
      ∑ i ∈ L, C (c i) * X ^ e i * Y ^ f i * (1 + P) ^ g i) = P)
    (hY : ∀ W, supportHouse_2 ν r W (Y - 1) ≤ x) (ht : ν t ≤ A) (hc : ∀ i ∈ L, ν (c i) ≤ A) (he : ∀ i ∈ L, 1 ≤ e i)
    (hf : ∀ i ∈ L, f i ≤ K) (hg : ∀ i ∈ L, g i ≤ K) (ha : a ≤ K) (hb : b ≤ K) (hL : L.card ≤ K)
    (hineq : A * (K * 2 ^ K * x + δ * (K * (K * 2 ^ K * δ)) + K * (A * r * 2 ^ K * 2 ^ K)) ≤ δ) :
    ∀ W, supportHouse_2 ν r W P ≤ δ := by
  have h2K : (1 : ℝ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
  have hmono : ∀ n ≤ K, (n : ℝ) * 2 ^ n ≤ K * 2 ^ K := fun n hn =>
    mul_le_mul (by exact_mod_cast hn) (pow_le_pow_right₀ (by norm_num) hn) (by positivity) (by positivity)
  have hpow2 : ∀ {y : ℝ}, 0 ≤ y → y ≤ 1 → ∀ n ≤ K, (1 + y) ^ n ≤ 2 ^ K := fun hy0 hy1 n hn =>
    (pow_le_pow_left₀ (by linarith) (by linarith) n).trans (pow_le_pow_right₀ (by norm_num) hn)
  intro W
  induction W with
  | zero =>
    simp [supportHouse_2, hP0]
    exact hValueNonneg
  | succ W ih =>
    set T := ∑ j ∈ range a, ((1 + P) ^ j - 1) with hTdef
    set S := ∑ i ∈ L, C (c i) * X ^ e i * Y ^ f i * (1 + P) ^ g i with hSdef
    have hP1 : supportHouse_2 ν r W ((1 + P) - 1) ≤ δ := by rwa [add_sub_cancel_left]
    have hT0Impl : constantCoeff T = 0 := by simp [hTdef, hP0]
    have hT : supportHouse_2 ν r W T ≤ K * (K * 2 ^ K * δ) := by
      refine (supportHouseBound_5 hr0 W _ _).trans ?_
      have htermImpl : ∀ j ∈ range a, supportHouse_2 ν r W ((1 + P) ^ j - 1) ≤ K * 2 ^ K * δ := by
        intro j hj
        have hjaImpl : j ≤ K := (Finset.mem_range.mp hj).le.trans ha
        calc supportHouse_2 ν r W ((1 + P) ^ j - 1) ≤ (1 + δ) ^ j - 1 := supportHouseLePow_3 hr0 W hP1 j
          _ ≤ j * 2 ^ j * δ := powBoundInProof_375 hValueNonneg hδ1 j
          _ ≤ K * 2 ^ K * δ := mul_le_mul_of_nonneg_right (hmono j hjaImpl) hValueNonneg
      refine (Finset.sum_le_sum htermImpl).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha) (by positivity)
    have hPdimT : supportHouse_2 ν r (W + 1) (P * T) ≤ δ * (K * (K * 2 ^ K * δ)) :=
      (supportHouseBound_20 hr0 W hP0 hT0Impl).trans
        (mul_le_mul ih hT (supportHouseNonneg_3 hr0 W T) hValueNonneg)
    have hYbEqLam : supportHouse_2 ν r (W + 1) (Y ^ b - 1) ≤ K * 2 ^ K * x :=
      calc supportHouse_2 ν r (W + 1) (Y ^ b - 1) ≤ (1 + x) ^ b - 1 := supportHouseLePow_3 hr0 (W + 1) (hY _) b
        _ ≤ b * 2 ^ b * x := powBoundInProof_375 hx0 hx1 b
        _ ≤ K * 2 ^ K * x := mul_le_mul_of_nonneg_right (hmono b hb) hx0
    have hS : supportHouse_2 ν r (W + 1) S ≤ K * (A * r * 2 ^ K * 2 ^ K) := by
      refine (supportHouseBound_5 hr0 (W + 1) _ _).trans ?_
      have htermImpl : ∀ i ∈ L, supportHouse_2 ν r (W + 1) (C (c i) * X ^ e i * Y ^ f i * (1 + P) ^ g i) ≤
          A * r * 2 ^ K * 2 ^ K := by
        intro i hi
        rw [show C (c i) * X ^ e i * Y ^ f i * (1 + P) ^ g i = C (c i) * (X ^ e i * (Y ^ f i * (1 + P) ^ g i)) by ring]
        have matroidIsBaseIff : supportHouse_2 ν r W (Y ^ f i) ≤ 2 ^ K :=
          (supportHouseBound_12 hr0 hν W (hY W) (f i)).trans (hpow2 hx0 hx1 _ (hf i hi))
        have boundedDegree_141 : supportHouse_2 ν r W ((1 + P) ^ g i) ≤ 2 ^ K :=
          (supportHouseBound_12 hr0 hν W hP1 (g i)).trans (hpow2 hValueNonneg hδ1 _ (hg i hi))
        have hprodImpl : supportHouse_2 ν r W (Y ^ f i * (1 + P) ^ g i) ≤ 2 ^ K * 2 ^ K :=
          (supportHouseBound_11 hr0 W _ _).trans (mul_le_mul matroidIsBaseIff boundedDegree_141 (supportHouseNonneg_3 hr0 W _) (by positivity))
        calc supportHouse_2 ν r (W + 1) (C (c i) * (X ^ e i * (Y ^ f i * (1 + P) ^ g i)))
            ≤ ν (c i) * supportHouse_2 ν r (W + 1) (X ^ e i * (Y ^ f i * (1 + P) ^ g i)) :=
              supportHouseBound_31 hr0 _ _ _
          _ ≤ A * (r * (2 ^ K * 2 ^ K)) :=
              mul_le_mul (hc i hi) ((supportHouseBound_18 hr0 hr1 W (he i hi) _).trans
                (mul_le_mul_of_nonneg_left hprodImpl hr0)) (supportHouseNonneg_3 hr0 _ _) hA
          _ = A * r * 2 ^ K * 2 ^ K := by ring
      refine (Finset.sum_le_sum htermImpl).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hL) (by positivity)
    have hQ : supportHouse_2 ν r (W + 1) ((Y ^ b - 1) - P * T - S) ≤
        K * 2 ^ K * x + δ * (K * (K * 2 ^ K * δ)) + K * (A * r * 2 ^ K * 2 ^ K) :=
      (supportHouseBound_17 hr0 _ _ _).trans (add_le_add ((supportHouseBound_17 hr0 _ _ _).trans (add_le_add hYbEqLam hPdimT)) hS)
    rw [← hP]
    calc supportHouse_2 ν r (W + 1) (C t * ((Y ^ b - 1) - P * T - S))
        ≤ ν t * supportHouse_2 ν r (W + 1) ((Y ^ b - 1) - P * T - S) := supportHouseBound_31 hr0 _ _ _
      _ ≤ A * (K * 2 ^ K * x + δ * (K * (K * 2 ^ K * δ)) + K * (A * r * 2 ^ K * 2 ^ K)) :=
          mul_le_mul ht hQ (supportHouseNonneg_3 hr0 _ _) hA
      _ ≤ δ := hineq

end Arithmetic.MilnorWood.GenusImpl.PointedCurveCells.RingSeminormHineqTheory
