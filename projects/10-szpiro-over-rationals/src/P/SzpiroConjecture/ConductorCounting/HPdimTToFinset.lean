module

public import P.SzpiroConjecture.ConductorCounting.CardConditionCondition

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConductorCountBounds

private theorem iccLePow_7 {Y : ℝ} (hY : 0 ≤ Y) :
    ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, (m : ℝ) ^ 13 ≤ Y ^ 14 :=
  calc ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, (m : ℝ) ^ 13 ≤ ∑ _m ∈ Finset.Icc 1 ⌊Y⌋₊, Y ^ 13 :=
        Finset.sum_le_sum fun m hm => pow_le_pow_left₀ (Nat.cast_nonneg m)
          ((Nat.cast_le.2 (Finset.mem_Icc.1 hm).2).trans (Nat.floor_le hY)) 13
    _ = ⌊Y⌋₊ * Y ^ 13 := by simp
    _ ≤ Y * Y ^ 13 := by gcongr; exact Nat.floor_le hY
    _ = Y ^ 14 := by ring

open Classical in
private theorem sumEqFilter_3 {α : Type*} (U : Finset α) (P : α → Prop) :
    ∑ q ∈ U, corollariesConductorCount (P q) = ((U.filter P).card : ℝ) := by
  simp [corollariesConductorCount, Finset.sum_boole]

theorem hPdimTToFinset : CardConditionCondition_19 := by
  classical
  intro hPdimT hPowIdentity_58 onePointData hTSubsetIcc C₁ C₂ hEqInProof_38 f hf n X Y hY hYX S hS
  have hX : 1 ≤ X := hY.trans hYX
  set U : Finset (ℤ × ℤ) := S ∪ (onePointData 1 (Y * X) (X ^ 2)).toFinset ∪
    (onePointData (-1) (Y * X) (X ^ 2)).toFinset with hU
  have hUmemImpl : ∀ q ∈ U, negCubicDiscr q.1 q.2 ≠ 0 ∧ ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2 := by
    intro q hq
    simp only [hU, Finset.mem_union, Set.Finite.mem_toFinset, corollariesInProof_20,
      Set.mem_ofPred_eq] at hq
    rcases hq with (hq | hq) | hq
    · obtain ⟨⟨-, hD, -⟩, hA⟩ := (hS q).1 hq
      exact ⟨hD, hA⟩
    · exact ⟨fun h => by linarith [hq.1, h], hq.2.2⟩
    · exact ⟨fun h => by linarith [hq.1, h], hq.2.2⟩
  have corollariesInProof_536 : ∀ m ∈ Finset.Icc 1 ⌊Y⌋₊, ∀ q : ℤ × ℤ, negCubicDiscr q.1 q.2 ≠ 0 →
      ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2 → ((|negCubicDiscr q.1 q.2| : ℤ) : ℝ) ≤ m * X → q ∈ U := by
    intro m hm q hD hA hle
    have hMBound_7 : (m : ℝ) ≤ Y :=
      (Nat.cast_le.2 (Finset.mem_Icc.1 hm).2).trans (Nat.floor_le (by linarith))
    have hle' : ((|negCubicDiscr q.1 q.2| : ℤ) : ℝ) ≤ Y * X :=
      hle.trans (mul_le_mul_of_nonneg_right hMBound_7 (by linarith))
    simp only [hU, Finset.mem_union, Set.Finite.mem_toFinset, corollariesInProof_20, Set.mem_ofPred_eq]
    rcases hD.lt_or_gt with hneg | hpos
    · exact Or.inr ⟨by linarith, by simpa [abs_of_neg hneg] using hle', hA⟩
    · exact Or.inl (Or.inr ⟨by linarith, by simpa [abs_of_pos hpos] using hle', hA⟩)
  have hcard : (S.card : ℝ) =
      ∑ q ∈ U, corollariesConductorCount (PrimeCondition q.1 q.2 ∧ (corollariesConductorCount_3 f q.1 q.2 : ℝ) ≤ X) := by
    rw [sumEqFilter_3]
    congr 2
    ext q
    simp only [Finset.mem_filter]
    constructor
    · intro hq
      obtain ⟨⟨hR, -, hN⟩, -⟩ := (hS q).1 hq
      exact ⟨by simp [hU, hq], hR, hN⟩
    · rintro ⟨hq, hR, hN⟩
      exact (hS q).2 ⟨⟨hR, (hUmemImpl q hq).1, hN⟩, (hUmemImpl q hq).2⟩
  have htail : |∑ q ∈ U, (corollariesConductorCount (PrimeCondition q.1 q.2 ∧
        (corollariesConductorCount_3 f q.1 q.2 : ℝ) ≤ X) -
        ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, factorizationProd_3 f X m q.1 q.2)| ≤
      9 * (arithmeticExplicitInequalities_3 n : ℝ) ^ 2 * corollariesInProof_73 C₁ C₂ n *
        X ^ ((5 : ℝ) / 6 + 3 / ((n : ℝ) + 1)) * Y ^ (-(1 : ℝ) / 36) := by
    have hW : ∀ q ∈ U, corollariesConductorCount (FactorizationProdCondition_2 f X Y q.1 q.2) *
          (9 * 3 ^ (natAbsPrimeFactors_2 q.1 q.2).primeFactors.card) ≤
        corollariesConductorCount (FactorizationProdCondition_2 f X Y q.1 q.2) *
          (9 * ((arithmeticExplicitInequalities_3 n : ℝ) ^ 2 * X ^ (2 / ((n : ℝ) + 1)))) := by
      intro q _
      unfold corollariesConductorCount
      split_ifs with h
      · gcongr
        exact hTSubsetIcc f n X Y hX hY q.1 q.2 h
      · simp
    have hcountImpl := hEqInProof_38 f n X Y hY hYX (U.filter fun q => FactorizationProdCondition_2 f X Y q.1 q.2)
      fun q hq => (Finset.mem_filter.1 hq).2
    have hexpImpl : X ^ ((5 : ℝ) / 6 + 3 / ((n : ℝ) + 1)) =
        X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * X ^ (2 / ((n : ℝ) + 1)) := by
      rw [← Real.rpow_add (by linarith)]
      ring_nf
    calc _ ≤ ∑ q ∈ U, |corollariesConductorCount (PrimeCondition q.1 q.2 ∧
            (corollariesConductorCount_3 f q.1 q.2 : ℝ) ≤ X) -
            ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, factorizationProd_3 f X m q.1 q.2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q ∈ U, corollariesConductorCount (FactorizationProdCondition_2 f X Y q.1 q.2) *
            (9 * 3 ^ (natAbsPrimeFactors_2 q.1 q.2).primeFactors.card) :=
          Finset.sum_le_sum fun q hq => hPdimT f X Y hY q.1 q.2 (hUmemImpl q hq).1
      _ ≤ ∑ q ∈ U, corollariesConductorCount (FactorizationProdCondition_2 f X Y q.1 q.2) *
            (9 * ((arithmeticExplicitInequalities_3 n : ℝ) ^ 2 * X ^ (2 / ((n : ℝ) + 1)))) := Finset.sum_le_sum hW
      _ = ((U.filter fun q => FactorizationProdCondition_2 f X Y q.1 q.2).card : ℝ) *
            (9 * ((arithmeticExplicitInequalities_3 n : ℝ) ^ 2 * X ^ (2 / ((n : ℝ) + 1)))) := by
          rw [← Finset.sum_mul, sumEqFilter_3]
      _ ≤ corollariesInProof_73 C₁ C₂ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * Y ^ (-(1 : ℝ) / 36) *
            (9 * ((arithmeticExplicitInequalities_3 n : ℝ) ^ 2 * X ^ (2 / ((n : ℝ) + 1)))) := by gcongr
      _ = _ := by rw [hexpImpl]; ring
  have hRangeEqBy_2 : |∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, (∑ q ∈ U, factorizationProd_3 f X m q.1 q.2 -
        corollariesConductorCount_4 * rangeFactorizationProd f m * X ^ ((5 : ℝ) / 6))| ≤ 48 * Y ^ 14 * X ^ ((2 : ℝ) / 3) :=
    calc _ ≤ ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, |∑ q ∈ U, factorizationProd_3 f X m q.1 q.2 -
            corollariesConductorCount_4 * rangeFactorizationProd f m * X ^ ((5 : ℝ) / 6)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, 48 * (m : ℝ) ^ 13 * X ^ ((2 : ℝ) / 3) := by
          refine Finset.sum_le_sum fun m hm => hPowIdentity_58 f hf m X (Finset.mem_Icc.1 hm).1 ?_ U hUmemImpl
            (corollariesInProof_536 m hm)
          exact (Nat.cast_le.2 (Finset.mem_Icc.1 hm).2).trans
            ((Nat.floor_le (by linarith)).trans hYX)
      _ = 48 * (∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, (m : ℝ) ^ 13) * X ^ ((2 : ℝ) / 3) := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ 48 * Y ^ 14 * X ^ ((2 : ℝ) / 3) := by
          gcongr
          exact iccLePow_7 (by linarith)
  have hsplit : (S.card : ℝ) -
      corollariesConductorCount_4 * (∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, rangeFactorizationProd f m) * X ^ ((5 : ℝ) / 6) =
      ∑ q ∈ U, (corollariesConductorCount (PrimeCondition q.1 q.2 ∧ (corollariesConductorCount_3 f q.1 q.2 : ℝ) ≤ X) -
        ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, factorizationProd_3 f X m q.1 q.2) +
      ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, (∑ q ∈ U, factorizationProd_3 f X m q.1 q.2 -
        corollariesConductorCount_4 * rangeFactorizationProd f m * X ^ ((5 : ℝ) / 6)) := by
    rw [hcard, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_comm (s := U),
      Finset.mul_sum, Finset.sum_mul]
    ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith)

end Corollaries.ConductorCount
