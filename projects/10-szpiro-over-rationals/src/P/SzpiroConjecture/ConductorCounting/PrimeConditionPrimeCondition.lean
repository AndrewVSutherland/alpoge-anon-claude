module
public import P.SzpiroConjecture.ConductorCounting.CorollariesConductorCountCondition2

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConductorCountBounds

private theorem leMulOfPosLeftLe (f : ℕ → ℤ → ℤ → ℕ) (A B : ℤ) :
    natAbsPrimeFactors_2 A B ≤ corollariesConductorCount_3 f A B :=
  Nat.le_mul_of_pos_left _ (by positivity)

private theorem infiniteExistsSubsetCardEq {s : Set (ℤ × ℤ)} (c : ℝ)
    (h : ∀ t : Finset (ℤ × ℤ), ↑t ⊆ s → (t.card : ℝ) ≤ c) : s.Finite := by
  by_contra hs
  obtain ⟨t, htsImpl, ht⟩ := Set.Infinite.exists_subset_card_eq hs (⌊c⌋₊ + 1)
  have hc := h t htsImpl
  rw [ht] at hc
  push_cast at hc
  linarith [Nat.lt_floor_add_one c]

private theorem powIdentity_836 {X : ℝ} (hX : 0 < X) :
    (X ^ ((1 : ℝ) / 90)) ^ 14 * X ^ ((2 : ℝ) / 3) = X ^ ((37 : ℝ) / 45) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hX.le, ← Real.rpow_add hX]
  norm_num

private theorem powIdentity_908 {X : ℝ} (hX : 0 ≤ X) :
    (X ^ ((1 : ℝ) / 90)) ^ (-(1 : ℝ) / 36) = X ^ (-(1 : ℝ) / 3240) := by
  rw [← Real.rpow_mul hX]
  norm_num

theorem primeConditionPrimeCondition : CorollariesConductorCountCondition_4 := by
  intro argumentInProof_9 argumentInProof_15 C₁ C₂ argumentInProof_14 argumentInProof_3 cardCondition_64 f hf n X hX
  classical
  have hValuationIdentity_3 : (0 : ℝ) < X := by linarith
  have hε : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  have hsub : ∀ q ∈ primeCondition_5 f X, PrimeCondition q.1 q.2 ∧ negCubicDiscr q.1 q.2 ≠ 0 ∧
      (natAbsPrimeFactors_2 q.1 q.2 : ℝ) ≤ X := fun q ⟨hr, hd, hc⟩ =>
    ⟨hr, hd, le_trans (by exact_mod_cast leMulOfPosLeftLe f q.1 q.2) hc⟩
  have hfin : (primeCondition_5 f X).Finite :=
    infiniteExistsSubsetCardEq _ fun t ht => argumentInProof_14 0 X hX t fun q hq => hsub q (ht hq)
  refine ⟨hfin, ?_⟩
  let low : ℤ × ℤ → Prop := fun q => ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2
  have hcard : ((primeCondition_5 f X).ncard : ℝ) =
      (hfin.toFinset.filter low).card + (hfin.toFinset.filter fun q => ¬ low q).card := by
    rw [Set.ncard_eq_toFinset_card _ hfin,
      ← Finset.card_filter_add_card_filter_not (s := hfin.toFinset) low]
    push_cast
    rfl
  set Y : ℝ := X ^ ((1 : ℝ) / 90) with hAlgebraMapEqAeval
  have hY : 1 ≤ Y := Real.one_le_rpow hX (by norm_num)
  have hYX : Y ≤ X :=
    (Real.rpow_le_rpow_of_exponent_le hX (by norm_num : (1 : ℝ) / 90 ≤ 1)).trans_eq
      (Real.rpow_one X)
  have hlowImpl := cardCondition_64 f hf (3 * n + 2) X Y hY hYX (hfin.toFinset.filter low) fun q => by
    simp [low]
  have hAddBound_17 := argumentInProof_3 n X hX (hfin.toFinset.filter fun q => ¬ low q) fun q hq => by
    obtain ⟨hqS, hq⟩ := Finset.mem_filter.mp hq
    obtain ⟨hr, hd, hc⟩ := hsub q (hfin.mem_toFinset.mp hqS)
    exact ⟨hr, hd, hc, not_le.mp hq⟩
  have htail := (argumentInProof_9 f hf).2 Y hY
  obtain ⟨-, hA₁, maxInProof_125, -⟩ := argumentInProof_15 1 (Or.inl rfl)
  obtain ⟨-, hA₂, maxInProof_123, -⟩ := argumentInProof_15 (-1) (Or.inr rfl)
  have hexpImpl : (5 : ℝ) / 6 + 3 / (((3 * n + 2 : ℕ) : ℝ) + 1) = 5 / 6 + 1 / ((n : ℝ) + 1) := by
    push_cast
    field_simp
    ring
  set E : ℝ := X ^ ((5 : ℝ) / 6 - 1 / 3240 + 1 / ((n : ℝ) + 1))
  have hle : ∀ a : ℝ, a ≤ 5 / 6 - 1 / 3240 + 1 / ((n : ℝ) + 1) → X ^ a ≤ E :=
    fun a ha => Real.rpow_le_rpow_of_exponent_le hX ha
  have factorialCondition_15 : Y ^ 14 * X ^ ((2 : ℝ) / 3) ≤ E := by
    rw [hAlgebraMapEqAeval, powIdentity_836 hValuationIdentity_3]
    exact hle _ (by linarith)
  have hPowMembership : X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * Y ^ (-(1 : ℝ) / 36) = E := by
    rw [hAlgebraMapEqAeval, powIdentity_908 hValuationIdentity_3.le, ← Real.rpow_add hValuationIdentity_3]
    congr 1
    ring
  have hhead : Y ^ (-(1 : ℝ) / 36) * X ^ ((5 : ℝ) / 6) ≤ E := by
    rw [hAlgebraMapEqAeval, powIdentity_908 hValuationIdentity_3.le, ← Real.rpow_add hValuationIdentity_3]
    exact hle _ (by linarith)
  have hCutEqMin : X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1)) ≤ E := hle _ (by linarith)
  rw [hexpImpl, mul_assoc _ (X ^ _) (Y ^ _), hPowMembership] at hlowImpl
  have hmid : |corollariesConductorCount_4 * ((∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, rangeFactorizationProd f m) -
      ∏' p : Nat.Primes, towerConstantsMax f p) * X ^ ((5 : ℝ) / 6)| ≤ 2 * corollariesConductorCount_5 * E := by
    have hT : 0 ≤ corollariesConductorCount_4 := by unfold corollariesConductorCount_4; linarith
    rw [abs_mul, abs_mul, abs_of_nonneg hT, abs_of_nonneg (Real.rpow_nonneg hValuationIdentity_3.le _)]
    calc corollariesConductorCount_4 * |(∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, rangeFactorizationProd f m) -
          ∏' p : Nat.Primes, towerConstantsMax f p| * X ^ ((5 : ℝ) / 6)
        ≤ 2 * (corollariesConductorCount_5 * Y ^ (-(1 : ℝ) / 36)) * X ^ ((5 : ℝ) / 6) := by
          gcongr
          unfold corollariesConductorCount_4
          linarith
      _ = 2 * corollariesConductorCount_5 * (Y ^ (-(1 : ℝ) / 36) * X ^ ((5 : ℝ) / 6)) := by ring
      _ ≤ 2 * corollariesConductorCount_5 * E := mul_le_mul_of_nonneg_left hhead (by positivity)
  have hMulLeMulOfNonnegLeftIdentity_63 := hAddBound_17.trans (mul_le_mul_of_nonneg_left hCutEqMin (by positivity))
  rw [hcard, maxDescendedBlowupData]
  push_cast [corollariesInProof_52]
  rw [abs_le] at hlowImpl hmid ⊢
  constructor <;> nlinarith [hlowImpl.1, hlowImpl.2, hmid.1, hmid.2, hMulLeMulOfNonnegLeftIdentity_63, factorialCondition_15,
    (Nat.cast_nonneg _ : (0 : ℝ) ≤ ((Finset.filter (fun q => ¬ low q) hfin.toFinset).card : ℝ))]

end Corollaries.ConductorCount
