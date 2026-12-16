module

public import P.SzpiroConjecture.ConductorCounting.CardConditionCondition

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConductorCountBounds

private theorem oneBound_356 (A B : ℤ) : 1 ≤ natAbsPrimeFactors_2 A B := by
  refine Nat.succ_le_of_lt (Finset.prod_pos fun p hp => ?_)
  have := Nat.pos_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  split_ifs <;> positivity

private theorem natAbsLeMul_4 (A B : ℤ) :
    (negCubicDiscr A B).natAbs ≤ 31 * integralExistsLift A B := by
  have h := Int.natAbs_add_le (4 * A ^ 3) (27 * B ^ 2)
  norm_num [Int.natAbs_mul, Int.natAbs_pow] at h
  have h₁ := le_max_left (A.natAbs ^ 3) (B.natAbs ^ 2)
  have h₂ := le_max_right (A.natAbs ^ 3) (B.natAbs ^ 2)
  rw [negCubicDiscr, integralExistsLift]
  linarith

private theorem powBoundInProof_1537 {T : ℝ} {k : ℕ} (hk : k ≠ 0) (hT : 0 < T)
    (ncardInProof_5 : T ≤ 2 ^ k) : 1 / 2 ≤ T ^ (-(1 : ℝ) / k) := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  calc (1 : ℝ) / 2 = ((2 : ℝ) ^ k) ^ (-(1 : ℝ) / k) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_div_cancel₀ _ hk',
          Real.rpow_neg_one, one_div]
    _ ≤ T ^ (-(1 : ℝ) / k) :=
        Real.rpow_le_rpow_of_nonpos hT ncardInProof_5 (div_nonpos_of_nonpos_of_nonneg (by norm_num)
          (Nat.cast_nonneg k))

private theorem hprodNatAbs (hfac : NatAbsPrimeCondition) {X s : ℝ} (hX : 0 ≤ X)
    (hs : 0 < s) {A B : ℤ} (hred : PrimeCondition A B) (hA : A ≠ 0) (hB : B ≠ 0)
    (hD : negCubicDiscr A B ≠ 0) (hN : (natAbsPrimeFactors_2 A B : ℝ) ≤ X)
    (hNsImpl : X / s < natAbsPrimeFactors_2 A B) (hJImpl : s ^ 2 < natAbsInProof_6 A B) :
    PrimeConditionCondition X (X * s / 31) A B := by
  refine ⟨hred, hA, hB, hD, hN, ?_⟩
  have hprodImpl : (natAbsPrimeFactors_2 A B : ℝ) * natAbsInProof_6 A B = (negCubicDiscr A B).natAbs := by
    exact_mod_cast (hfac A B hD).1
  have carrierInProof_15 : ((negCubicDiscr A B).natAbs : ℝ) ≤ 31 * integralExistsLift A B := by
    exact_mod_cast natAbsLeMul_4 A B
  have hXs : X * s = X / s * s ^ 2 := by field_simp
  have hlt : X * s < (natAbsPrimeFactors_2 A B : ℝ) * natAbsInProof_6 A B :=
    hXs ▸ mul_lt_mul'' hNsImpl hJImpl (by positivity) (by positivity)
  rw [div_le_iff₀ (by norm_num)]
  linarith

theorem corollariesConductorCount_14 : CardConditionCondition_31 := by
  intro hfac hFilterIdentity_7 C₁ C₂ heightLeFinrank hPolynomialMembership n X T hX hT S hS
  have hClosedBallMembership : 0 < X := by linarith
  have he : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  have hax : 0 ≤ (corollariesInProof_21 n : ℝ) * X ^ ((1 : ℝ) / 2 + 1 / ((n : ℝ) + 1)) := by positivity
  have hC₁ : 0 ≤ (C₁ n : ℝ) * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * T ^ (-(1 : ℝ) / 12) := by
    positivity
  have hC₂ : 0 ≤ (C₂ n : ℝ) * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) := by positivity
  by_cases hcoordEach_2 : T ≤ 4096
  · have hc : 1 / 2 ≤ T ^ (-(1 : ℝ) / 12) := by
      exact_mod_cast powBoundInProof_1537 (k := 12) (by norm_num) hT (by norm_num [hcoordEach_2])
    have h := hPolynomialMembership n X hX S fun q hq => ⟨(hS q hq).1, (hS q hq).2.1, (hS q hq).2.2.1⟩
    nlinarith [mul_le_mul_of_nonneg_left hc hC₂]
  push Not at hcoordEach_2
  have hs : (64 : ℝ) < √T := (Real.lt_sqrt (by norm_num)).mpr (by norm_num; linarith)
  have hs0 : 0 < √T := by linarith
  have hsTImpl : √T ^ (-(1 : ℝ) / 6) = T ^ (-(1 : ℝ) / 12) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT.le]
    norm_num
  classical
  have hsplit := Finset.card_filter_add_card_filter_not (s := S)
    (fun q : ℤ × ℤ => q.1 = 0 ∨ q.2 = 0)
  have hsplit' := Finset.card_filter_add_card_filter_not
    (s := S.filter fun q : ℤ × ℤ => ¬ (q.1 = 0 ∨ q.2 = 0))
    (fun q : ℤ × ℤ => (natAbsPrimeFactors_2 q.1 q.2 : ℝ) ≤ X / √T)
  set S₀ := S.filter fun q : ℤ × ℤ => q.1 = 0 ∨ q.2 = 0
  set R := S.filter fun q : ℤ × ℤ => ¬ (q.1 = 0 ∨ q.2 = 0)
  set S₁ := R.filter fun q : ℤ × ℤ => (natAbsPrimeFactors_2 q.1 q.2 : ℝ) ≤ X / √T
  set S₂ := R.filter fun q : ℤ × ℤ => ¬ (natAbsPrimeFactors_2 q.1 q.2 : ℝ) ≤ X / √T
  have hcard : (S.card : ℝ) = S₀.card + S₁.card + S₂.card := by
    exact_mod_cast (by omega : S.card = S₀.card + S₁.card + S₂.card)
  have h₀ := hFilterIdentity_7 n X hX S₀ fun q hq => by
    obtain ⟨hqS, hq⟩ := Finset.mem_filter.mp hq
    exact ⟨(hS q hqS).1, hq, (hS q hqS).2.1, (hS q hqS).2.2.1⟩
  have h₁ : (S₁.card : ℝ) ≤ C₂ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) *
      T ^ (-(1 : ℝ) / 12) := by
    by_cases hXs : 1 ≤ X / √T
    · calc (S₁.card : ℝ) ≤ C₂ n * (X / √T) ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) :=
            hPolynomialMembership n (X / √T) hXs S₁ fun q hq => by
              obtain ⟨hMulLeM, hq⟩ := Finset.mem_filter.mp hq
              have hq' := hS q (Finset.mem_filter.mp hMulLeM).1
              exact ⟨hq'.1, hq'.2.1, hq⟩
        _ = C₂ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) *
              √T ^ (-((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1))) := by
            rw [Real.rpow_neg hs0.le, Real.div_rpow hClosedBallMembership.le hs0.le, div_eq_mul_inv, mul_assoc]
        _ ≤ C₂ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * √T ^ (-(1 : ℝ) / 6) := by
            gcongr
            exacts [by linarith, by linarith]
        _ = _ := by rw [hsTImpl]
    · push Not at hXs
      have hempty : S₁ = ∅ := Finset.filter_eq_empty_iff.mpr fun q _ hq => by
        have : (1 : ℝ) ≤ natAbsPrimeFactors_2 q.1 q.2 := by
          exact_mod_cast oneBound_356 q.1 q.2
        linarith
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
  have h₂ : (S₂.card : ℝ) ≤ 2 * C₁ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) *
      T ^ (-(1 : ℝ) / 12) := by
    have hZImpl : 1 ≤ X * √T / 31 := by
      rw [le_div_iff₀ (by norm_num)]
      nlinarith
    have h31 : 1 / 2 ≤ (31 : ℝ) ^ (-(1 : ℝ) / 6) := by
      exact_mod_cast powBoundInProof_1537 (k := 6) (by norm_num) (by norm_num) (by norm_num)
    have hXe : X ^ (1 + 1 / ((n : ℝ) + 1)) * X ^ (-(1 : ℝ) / 6) =
        X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) := by
      rw [← Real.rpow_add hClosedBallMembership]
      ring_nf
    calc (S₂.card : ℝ) ≤ C₁ n * X ^ (1 + 1 / ((n : ℝ) + 1)) * (X * √T / 31) ^ (-(1 : ℝ) / 6) :=
          heightLeFinrank n X _ hX hZImpl S₂ fun q hq => by
            obtain ⟨hMulLeM, hNsImpl⟩ := Finset.mem_filter.mp hq
            obtain ⟨hqS, hax⟩ := Finset.mem_filter.mp hMulLeM
            obtain ⟨hred, hD, hN, hJImpl⟩ := hS q hqS
            push Not at hax hNsImpl
            exact hprodNatAbs hfac hClosedBallMembership.le hs0 hred hax.1 hax.2 hD hN hNsImpl
              (by rwa [Real.sq_sqrt hT.le])
      _ = C₁ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * T ^ (-(1 : ℝ) / 12) /
            31 ^ (-(1 : ℝ) / 6) := by
          rw [Real.div_rpow (by positivity) (by norm_num), Real.mul_rpow hClosedBallMembership.le hs0.le, hsTImpl,
            ← hXe]
          ring
      _ ≤ _ := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left h31 hC₁]
  rw [hcard]
  nlinarith

end Corollaries.ConductorCount
