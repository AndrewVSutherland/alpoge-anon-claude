module
public import P.LogMeasureWeights.LatticeResidueCounting.LocNIdentity
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.BasisOneLeCardLeHouseData
public import P.GaloisPrimeEstimates.ModulusChanges.CardStrictBound
public import P.GaloisReductionEstimates.PrimeDigitCones.DivLeDivIffLe

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.HmodltModAddDivTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction ZeroFreeHalfPlane.Field

theorem addBound_408 {q : ℕ} [NeZero q] {X : MixedSampleSpace → ZMod q} (hX : IsUniformLocal X) {s : MixedSampleSpace → ℤ} {a : ℝ} (ha : 0 ≤ a)
    {Q : ℕ} (hQ : 0 < Q) (hs : ∀ o, (|s o| : ℝ) ≤ a) :
    eventProbability (fun o => ¬ (0 ≤ ((X o).val : ℤ) + s o ∧ ((X o).val : ℤ) + s o < ((q / Q * Q : ℕ) : ℤ))) ≤
      (2 * a + Q) / q := by
  classical
  set M := q / Q * Q
  set c := ⌈a⌉₊
  set f := ⌊a⌋₊
  have hfl : ((f : ℕ) : ℤ) = ⌊a⌋ := Int.natCast_floor_eq_floor ha
  have hsub : ∀ o, ¬ (0 ≤ ((X o).val : ℤ) + s o ∧ ((X o).val : ℤ) + s o < (M : ℤ)) →
      (X o).val < c ∨ M ≤ (X o).val + f := by
    intro o h
    have hso := hs o
    have h1 : (s o : ℝ) ≤ a := le_trans (le_abs_self _) hso
    have h2 : -(s o : ℝ) ≤ a := le_trans (neg_le_abs _) hso
    by_cases h0 : 0 ≤ ((X o).val : ℤ) + s o
    · right
      have hlt : ¬ (((X o).val : ℤ) + s o < (M : ℤ)) := fun hh => h ⟨h0, hh⟩
      have hsfImpl : s o ≤ ⌊a⌋ := Int.le_floor.mpr (by exact_mod_cast h1)
      rw [← hfl] at hsfImpl
      omega
    · left
      have hneg : (((X o).val : ℤ) : ℝ) + (s o : ℝ) < 0 := by exact_mod_cast (lt_of_not_ge h0)
      have hx : ((X o).val : ℝ) < a := by push_cast at hneg; linarith
      exact Nat.lt_ceil.mpr hx
  have hA : eventProbability (fun o => (X o).val < c) ≤ (c : ℝ) / q := by
    rw [ZeroFreeHalfPlane.MeasureRealUnionCardBijTheory.rangeIdentity_24 hX (· < c)]
    gcongr
    calc ((Finset.range q).filter (· < c)).card ≤ (Finset.range c).card :=
          Finset.card_le_card (fun v hvImpl => by simp only [Finset.mem_filter] at hvImpl; simpa using hvImpl.2)
      _ = c := by simp
  have hB : eventProbability (fun o => M ≤ (X o).val + f) ≤ ((q - (M - f) : ℕ) : ℝ) / q := by
    rw [ZeroFreeHalfPlane.MeasureRealUnionCardBijTheory.rangeIdentity_24 hX (fun v => M ≤ v + f)]
    gcongr
    calc ((Finset.range q).filter (fun v => M ≤ v + f)).card ≤ (Finset.Ico (M - f) q).card :=
          Finset.card_le_card (fun v hvImpl => by
            simp only [Finset.mem_filter, Finset.mem_range] at hvImpl
            simp only [Finset.mem_Ico]
            omega)
      _ = q - (M - f) := by simp
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hmodImpl : q % Q + M = q := Nat.mod_add_div' q Q
  have hmodlt : q % Q < Q := Nat.mod_lt q hQ
  have hcountImpl : ((q - (M - f) : ℕ) : ℝ) ≤ (Q : ℝ) - 1 + f := by
    have : q - (M - f) ≤ Q - 1 + f := by omega
    calc ((q - (M - f) : ℕ) : ℝ) ≤ ((Q - 1 + f : ℕ) : ℝ) := by exact_mod_cast this
      _ = (Q : ℝ) - 1 + f := by
          rw [Nat.cast_add, Nat.cast_sub (by omega)]
          simp
  have hclImpl : (c : ℝ) < a + 1 := Nat.ceil_lt_add_one ha
  have hfaImpl : (f : ℝ) ≤ a := Nat.floor_le ha
  calc eventProbability (fun o => ¬ (0 ≤ ((X o).val : ℤ) + s o ∧ ((X o).val : ℤ) + s o < ((M : ℕ) : ℤ)))
      ≤ eventProbability (fun o => (X o).val < c ∨ M ≤ (X o).val + f) := by
        unfold eventProbability
        exact measureReal_mono (fun o ho => hsub o ho)
    _ ≤ eventProbability (fun o => (X o).val < c) + eventProbability (fun o => M ≤ (X o).val + f) := by
        unfold eventProbability
        rw [Set.setOf_or]
        exact measureReal_union_le _ _
    _ ≤ (c : ℝ) / q + ((q - (M - f) : ℕ) : ℝ) / q := add_le_add hA hB
    _ ≤ (2 * a + Q) / q := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith) hq.le

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {Y : ℕ} {ζ : ℝ}

theorem reprLeCard (T : w.IdealPrimesAlgebraMapAbsNormEqData ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y)
    (hN : 2 ≤ N') {Q : ℕ} (hQ : 0 < Q) (hQq : Q ≤ Y * N') {t : ℝ} {u u' : 𝓞 L}
    (hb : ∀ o j, (|(w.linearIndependentMemSubmodule β).repr (u * T.Yv β N' o) j| : ℝ) ≤ t * ((Y : ℝ) * N') ∧
      (|(w.linearIndependentMemSubmodule β).repr (u' * T.Yv β N' o) j| : ℝ) ≤ t * ((Y : ℝ) * N')) :
    eventProbability (fun o => ¬ ∀ j, (0 ≤ (w.linearIndependentMemSubmodule β).repr (T.IntermediateFieldFiniteDimensional_2 β N' (false, u) o) j ∧
             (w.linearIndependentMemSubmodule β).repr (T.IntermediateFieldFiniteDimensional_2 β N' (false, u) o) j < ((Y * N' / Q * Q : ℕ) : ℤ)) ∧
      (0 ≤ (w.linearIndependentMemSubmodule β).repr (T.IntermediateFieldFiniteDimensional_2 β N' (true, u') o) j ∧
        (w.linearIndependentMemSubmodule β).repr (T.IntermediateFieldFiniteDimensional_2 β N' (true, u') o) j < ((Y * N' / Q * Q : ℕ) : ℤ))) ≤
      2 * Fintype.card w.D * (2 * t + Q / ((Y : ℝ) * N')) := by
  classical
  have hPowEqPowPos : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have hNpos : (0 : ℝ) < N' := by exact_mod_cast (show 0 < N' by omega)
  have hq : (0 : ℝ) < (Y : ℝ) * N' := mul_pos hPowEqPowPos hNpos
  rcases lt_or_ge t 0 with ht | ht
  · by_cases hD : IsEmpty w.D
    · have h0 : eventProbability (fun o => ¬ ∀ j, (0 ≤ (w.linearIndependentMemSubmodule β).repr (T.IntermediateFieldFiniteDimensional_2 β N' (false, u) o) j ∧
          (w.linearIndependentMemSubmodule β).repr (T.IntermediateFieldFiniteDimensional_2 β N' (false, u) o) j < ((Y * N' / Q * Q : ℕ) : ℤ)) ∧
          (0 ≤ (w.linearIndependentMemSubmodule β).repr (T.IntermediateFieldFiniteDimensional_2 β N' (true, u') o) j ∧
          (w.linearIndependentMemSubmodule β).repr (T.IntermediateFieldFiniteDimensional_2 β N' (true, u') o) j < ((Y * N' / Q * Q : ℕ) : ℤ))) = 0 := by
        unfold eventProbability
        simp [IsEmpty.forall_iff]
      rw [h0, Fintype.card_eq_zero]
      simp
    · exfalso
      obtain ⟨j⟩ := not_isEmpty_iff.mp hD
      obtain ⟨o⟩ := nonempty_of_isProbabilityMeasure (productUniformMeasure)
      have h1 := (hb o j).1
      have h2 : t * ((Y : ℝ) * N') < 0 := mul_neg_of_neg_of_pos ht hq
      linarith [abs_nonneg ((((w.linearIndependentMemSubmodule β).repr (u * T.Yv β N' o) j : ℤ)) : ℝ)]
  · set a := t * ((Y : ℝ) * N') with mvPowerSeriesSlice
    have ha : 0 ≤ a := mul_nonneg ht hq.le
    have hReprIdentity_2 : ∀ o j, (w.linearIndependentMemSubmodule β).repr (T.IntermediateFieldFiniteDimensional_2 β N' (false, u) o) j =
        ((T.submoduleExpIdentity_9 β N' o j).val : ℤ) + (w.linearIndependentMemSubmodule β).repr (u * T.Yv β N' o) j := by
      intro o j
      change (w.linearIndependentMemSubmodule β).repr (lieLeNorm (w.linearIndependentMemSubmodule β) (T.submoduleExpIdentity_9 β N' o) + u * T.Yv β N' o) j = _
      rw [map_add, Finsupp.add_apply, reprIdentity]
    have hReprIdentity : ∀ o j, (w.linearIndependentMemSubmodule β).repr (T.IntermediateFieldFiniteDimensional_2 β N' (true, u') o) j =
        ((T.submoduleExpIdentity_8 β N' o j).val : ℤ) + (w.linearIndependentMemSubmodule β).repr (u' * T.Yv β N' o) j := by
      intro o j
      change (w.linearIndependentMemSubmodule β).repr (lieLeNorm (w.linearIndependentMemSubmodule β) (T.submoduleExpIdentity_8 β N' o) + u' * T.Yv β N' o) j = _
      rw [map_add, Finsupp.add_apply, reprIdentity]
    have hcast : (((Y * N' : ℕ) : ℝ)) = (Y : ℝ) * N' := by push_cast; ring
    have keyU : ∀ j, eventProbability (fun o => ¬ (0 ≤ (w.linearIndependentMemSubmodule β).repr (T.IntermediateFieldFiniteDimensional_2 β N' (false, u) o) j ∧
        (w.linearIndependentMemSubmodule β).repr (T.IntermediateFieldFiniteDimensional_2 β N' (false, u) o) j < ((Y * N' / Q * Q : ℕ) : ℤ))) ≤
        (2 * a + Q) / ((Y : ℝ) * N') := by
      intro j
      simp only [hReprIdentity_2]
      have hX : IsUniformLocal (fun o => T.submoduleExpIdentity_9 β N' o j) :=
        ZeroFreeHalfPlane.evalAddMonoidHomZMod (E := fun j o => T.submoduleExpIdentity_9 β N' o j) (T.haveINeZero_2 β hY hN) j
      have := addBound_408 (q := Y * N') hX (s := fun o => (w.linearIndependentMemSubmodule β).repr (u * T.Yv β N' o) j) ha hQ
        (fun o => (hb o j).1)
      rwa [hcast] at this
    have hReprGt : ∀ j, eventProbability (fun o => ¬ (0 ≤ (w.linearIndependentMemSubmodule β).repr (T.IntermediateFieldFiniteDimensional_2 β N' (true, u') o) j ∧
        (w.linearIndependentMemSubmodule β).repr (T.IntermediateFieldFiniteDimensional_2 β N' (true, u') o) j < ((Y * N' / Q * Q : ℕ) : ℤ))) ≤
        (2 * a + Q) / ((Y : ℝ) * N') := by
      intro j
      simp only [hReprIdentity]
      have hX : IsUniformLocal (fun o => T.submoduleExpIdentity_8 β N' o j) :=
        ZeroFreeHalfPlane.evalAddMonoidHomZMod (E := fun j o => T.submoduleExpIdentity_8 β N' o j) (T.haveINeZero_3 β hY hN) j
      have := addBound_408 (q := Y * N') hX (s := fun o => (w.linearIndependentMemSubmodule β).repr (u' * T.Yv β N' o) j) ha hQ
        (fun o => (hb o j).2)
      rwa [hcast] at this
    calc _ ≤ eventProbability (fun o => ∃ j ∈ (Finset.univ : Finset w.D),
          (¬ (0 ≤ (w.linearIndependentMemSubmodule β).repr (T.IntermediateFieldFiniteDimensional_2 β N' (false, u) o) j ∧
            (w.linearIndependentMemSubmodule β).repr (T.IntermediateFieldFiniteDimensional_2 β N' (false, u) o) j < ((Y * N' / Q * Q : ℕ) : ℤ))) ∨
          (¬ (0 ≤ (w.linearIndependentMemSubmodule β).repr (T.IntermediateFieldFiniteDimensional_2 β N' (true, u') o) j ∧
            (w.linearIndependentMemSubmodule β).repr (T.IntermediateFieldFiniteDimensional_2 β N' (true, u') o) j < ((Y * N' / Q * Q : ℕ) : ℤ)))) := by
          unfold eventProbability
          refine measureReal_mono (fun o ho => ?_)
          obtain ⟨j, hj⟩ := not_forall.mp ho
          exact ⟨j, Finset.mem_univ _, not_and_or.mp hj⟩
      _ ≤ ∑ j ∈ (Finset.univ : Finset w.D), eventProbability (fun o =>
          (¬ (0 ≤ (w.linearIndependentMemSubmodule β).repr (T.IntermediateFieldFiniteDimensional_2 β N' (false, u) o) j ∧
            (w.linearIndependentMemSubmodule β).repr (T.IntermediateFieldFiniteDimensional_2 β N' (false, u) o) j < ((Y * N' / Q * Q : ℕ) : ℤ))) ∨
          (¬ (0 ≤ (w.linearIndependentMemSubmodule β).repr (T.IntermediateFieldFiniteDimensional_2 β N' (true, u') o) j ∧
            (w.linearIndependentMemSubmodule β).repr (T.IntermediateFieldFiniteDimensional_2 β N' (true, u') o) j < ((Y * N' / Q * Q : ℕ) : ℤ)))) := by
          unfold eventProbability
          refine (measureReal_mono (fun o ho => ?_) (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
          obtain ⟨j, hj, hB⟩ := ho
          exact Set.mem_biUnion hj hB
      _ ≤ ∑ _j ∈ (Finset.univ : Finset w.D), 2 * ((2 * a + Q) / ((Y : ℝ) * N')) := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          have aMemB : ∀ A B : MixedSampleSpace → Prop, eventProbability (fun o => A o ∨ B o) ≤ eventProbability A + eventProbability B := by
            intro A B
            unfold eventProbability
            rw [Set.setOf_or]
            exact measureReal_union_le _ _
          refine (aMemB _ _).trans ?_
          linarith [keyU j, hReprGt j]
      _ = 2 * Fintype.card w.D * (2 * t + Q / ((Y : ℝ) * N')) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mvPowerSeriesSlice]
          field_simp

end ZeroFreeHalfPlane.Field.QuantitativeImpl.HmodltModAddDivTheory
