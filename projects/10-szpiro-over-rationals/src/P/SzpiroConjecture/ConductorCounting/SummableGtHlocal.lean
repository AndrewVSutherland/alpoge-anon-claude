module

public import P.SzpiroConjecture.ConductorCounting.CorollariesConductorCountCondition2

@[expose] public section

namespace Corollaries.ConductorCount

open Finset

private theorem rangeEqIcc_3 {g : ℕ → ℝ} (h₀ : g 0 = 0) (N : ℕ) :
    ∑ n ∈ range (N + 1), g n = ∑ n ∈ Icc 1 N, g n := by
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot N.succ_pos, h₀, zero_add]
  rfl

private theorem summableLeM {c : ℕ → ℝ} {M : ℝ} (hc₀ : c 0 = 0)
    (hIntegrableOnGtRexp : ∀ N : ℕ, ∑ n ∈ Icc 1 N, |c n| * (n : ℝ) ^ ((1 : ℝ) / 36) ≤ M) :
    Summable (fun n : ℕ => |c n| * (n : ℝ) ^ ((1 : ℝ) / 36)) ∧
      ∑' n : ℕ, |c n| * (n : ℝ) ^ ((1 : ℝ) / 36) ≤ M := by
  have houseNonneg (n : ℕ) : 0 ≤ |c n| * (n : ℝ) ^ ((1 : ℝ) / 36) := by positivity
  have hrange (N : ℕ) : ∑ n ∈ range N, |c n| * (n : ℝ) ^ ((1 : ℝ) / 36) ≤ M := by
    calc _ ≤ ∑ n ∈ range (N + 1), |c n| * (n : ℝ) ^ ((1 : ℝ) / 36) :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.2 N.le_succ) fun n _ _ =>
            houseNonneg n
      _ = ∑ n ∈ Icc 1 N, |c n| * (n : ℝ) ^ ((1 : ℝ) / 36) :=
          rangeEqIcc_3 (by simp [hc₀]) N
      _ ≤ M := hIntegrableOnGtRexp N
  exact ⟨summable_of_sum_range_le houseNonneg hrange, Real.tsum_le_of_sum_range_le houseNonneg hrange⟩

private theorem summableGt_6 {c : ℕ → ℝ} {M : ℝ} (hc₀ : c 0 = 0)
    (hIntegrableOnGtRexp : ∀ N : ℕ, ∑ n ∈ Icc 1 N, |c n| * (n : ℝ) ^ ((1 : ℝ) / 36) ≤ M) :
    Summable fun n => |c n| := by
  refine (summableLeM hc₀ hIntegrableOnGtRexp).1.of_nonneg_of_le (fun _ => abs_nonneg _) fun n => ?_
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [hc₀]
  · exact le_mul_of_one_le_right (abs_nonneg _)
      (Real.one_le_rpow (Nat.one_le_cast.2 hn) (by norm_num))

private theorem iccSummableGt {c : ℕ → ℝ} {M : ℝ} (hc₀ : c 0 = 0)
    (hIntegrableOnGtRexp : ∀ N : ℕ, ∑ n ∈ Icc 1 N, |c n| * (n : ℝ) ^ ((1 : ℝ) / 36) ≤ M) {Y : ℝ}
    (hY : 1 ≤ Y) :
    |∑ n ∈ Icc 1 ⌊Y⌋₊, c n - ∑' n, c n| ≤ M * Y ^ (-(1 : ℝ) / 36) := by
  obtain ⟨hg, hGLeM⟩ := summableLeM hc₀ hIntegrableOnGtRexp
  have habs := summableGt_6 hc₀ hIntegrableOnGtRexp
  have hValuationIdentity_5 : 0 < Y := one_pos.trans_le hY
  set N := ⌊Y⌋₊
  set g : ℕ → ℝ := fun n => |c n| * (n : ℝ) ^ ((1 : ℝ) / 36)
  rw [← rangeEqIcc_3 hc₀, ← habs.of_abs.sum_add_tsum_nat_add (N + 1),
    sub_add_cancel_left, abs_neg]
  have htail (k : ℕ) : |c (k + (N + 1))| ≤ g (k + (N + 1)) * Y ^ (-(1 : ℝ) / 36) := by
    have hlt : Y < ((k + (N + 1) : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.lt_floor_add_one Y, (k.cast_nonneg : (0 : ℝ) ≤ k)]
    have hpowImpl : Y ^ ((1 : ℝ) / 36) ≤ ((k + (N + 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 36) :=
      Real.rpow_le_rpow hValuationIdentity_5.le hlt.le (by norm_num)
    rw [neg_div, Real.rpow_neg hValuationIdentity_5.le, mul_assoc]
    refine le_mul_of_one_le_right (abs_nonneg _) ?_
    rwa [← div_eq_mul_inv, one_le_div (by positivity)]
  have hSummableEqSummableNatAddIff_2 : Summable fun k => |c (k + (N + 1))| := (summable_nat_add_iff _).2 habs
  have hSummableEqSummableNatAddIff : Summable fun k => g (k + (N + 1)) := (summable_nat_add_iff _).2 hg
  calc |∑' k, c (k + (N + 1))| ≤ ∑' k, |c (k + (N + 1))| := by
        simpa only [Real.norm_eq_abs] using
          norm_tsum_le_tsum_norm (f := fun k => c (k + (N + 1))) hSummableEqSummableNatAddIff_2
      _ ≤ ∑' k, g (k + (N + 1)) * Y ^ (-(1 : ℝ) / 36) :=
        Summable.tsum_le_tsum htail hSummableEqSummableNatAddIff_2 (hSummableEqSummableNatAddIff.mul_right _)
      _ = (∑' k, g (k + (N + 1))) * Y ^ (-(1 : ℝ) / 36) := tsum_mul_right
      _ ≤ M * Y ^ (-(1 : ℝ) / 36) := by
        gcongr
        calc ∑' k, g (k + (N + 1)) ≤ ∑' n, g n := by
              rw [← hg.sum_add_tsum_nat_add (N + 1)]
              exact le_add_of_nonneg_left (sum_nonneg fun n _ => by positivity)
          _ ≤ M := hGLeM

theorem summableGtHlocal : CoprimeConditionIccCondition_2 := by
  intro hmul hIntegrableOnGtRexp primeFactorsInProof_6 primeFactorsInProof_8 f hf
  obtain ⟨hc₀, hc₁, hMulLeMulOfNonnegLeftIdentity_15⟩ := hmul f hf
  have habs := summableGt_6 hc₀ (hIntegrableOnGtRexp f hf)
  have hlocal (p : Nat.Primes) : ∑' e, rangeFactorizationProd f (p ^ e) = towerConstantsMax f p := by
    unfold towerConstantsMax
    split_ifs with hp
    · have h23 : (p : ℕ) = 2 ∨ (p : ℕ) = 3 := by
        have h₂ := p.2.two_le
        have h₄ : (p : ℕ) ≠ 4 := fun h => absurd (h ▸ p.2) (by norm_num)
        omega
      exact (primeFactorsInProof_8 f p h23).1.tsum_eq
    · exact (primeFactorsInProof_6 f p p.2 (not_lt.1 hp)).1.tsum_eq
  have hprodImpl : HasProd (fun p : Nat.Primes => towerConstantsMax f p) (∑' n, rangeFactorizationProd f n) := by
    simpa only [hlocal] using EulerProduct.eulerProduct_hasProd hc₁
      (fun {m n} h => hMulLeMulOfNonnegLeftIdentity_15 m n h) (by simpa only [Real.norm_eq_abs] using habs) hc₀
  refine ⟨hprodImpl.multipliable, fun Y hY => ?_⟩
  rw [hprodImpl.tprod_eq]
  exact iccSummableGt hc₀ (hIntegrableOnGtRexp f hf) hY

end Corollaries.ConductorCount
