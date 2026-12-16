module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ShiftLastCoord
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.ValuationSubring

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.SumMapLeLogIffExpLeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem logCardEqLog (w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L) (p : valuationSubringInProof L) :
    w.logCard p = Real.log ((p.1.P : ℕ) : ℝ) / Module.finrank ℚ L := by
  simp only [Ext.logCard]
  rw [← Module.finrank_eq_card_basis w.b]

theorem valueNonneg_63 (w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L) (p : valuationSubringInProof L) : 0 ≤ w.logCard p := by
  rw [logCardEqLog]
  exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem rangeLeLog_16 (M : ℕ) :
    ∑ n ∈ Finset.range (M + 1), (1 / (n : ℝ)) ≤ 1 + Real.log M := by
  calc ∑ n ∈ Finset.range (M + 1), (1 / (n : ℝ))
      = (harmonic M : ℝ) := by
        rw [Finset.sum_range_succ']
        simp [harmonic]
    _ ≤ 1 + Real.log M := harmonic_le_one_add_log M

theorem logCardLeLog (w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L) (M : ℕ) (s : Finset (valuationSubringInProof L))
    (hs : ∀ p ∈ s, (p.1.P : ℕ) ≤ M) :
    ∑ p ∈ s, w.logCard p / ((p.1.P : ℕ) : ℝ) ≤ Real.log M * (1 + Real.log M) := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset Nat.Primes, ∀ P : Nat.Primes, P ∈ S ↔ (P : ℕ) ≤ M :=
    ⟨(Finset.range (M + 1)).preimage (fun P : Nat.Primes => (P : ℕ))
      (fun a _ b _ hab => Subtype.ext hab), fun _ =>
      (Finset.mem_preimage.trans Finset.mem_range).trans Nat.lt_succ_iff⟩
  let e : Nat.Primes ↪ ℕ := ⟨fun P => (P : ℕ), fun a b hab => Subtype.ext hab⟩
  have hsub : s ⊆ ZeroFreeHalfPlane.Field.QuantitativeImpl.valuationSubringInProof_25 (L := L) S :=
    fun p hp => (ZeroFreeHalfPlane.Field.QuantitativeImpl.valuationSubringIff_2 S p).2 ((hS _).2 (hs p hp))
  have h := ZeroFreeHalfPlane.Field.QuantitativeImpl.sumMemValuationSubring (L := L) S (fun P => 1 / ((P : ℕ) : ℝ))
  have hMeasureLeAdd : 0 ≤ Real.log M := Real.log_natCast_nonneg M
  calc ∑ p ∈ s, w.logCard p / ((p.1.P : ℕ) : ℝ)
      ≤ ∑ p ∈ ZeroFreeHalfPlane.Field.QuantitativeImpl.valuationSubringInProof_25 (L := L) S,
          w.logCard p / ((p.1.P : ℕ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun p _ _ => div_nonneg (valueNonneg_63 w p) (Nat.cast_nonneg _))
    _ = ∑ P ∈ S.filter (fun P => ValuationCondition L P),
          Real.log ((P : ℕ) : ℝ) * (1 / ((P : ℕ) : ℝ)) := by
        rw [← h]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [logCardEqLog]
        ring
    _ ≤ ∑ P ∈ S, Real.log M * (1 / ((P : ℕ) : ℝ)) := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_).trans
          (Finset.sum_le_sum fun P hP => ?_)
        · intro P _ _
          exact mul_nonneg (Real.log_natCast_nonneg _) (by positivity)
        · have hPowBound_76 : (P : ℕ) ≤ M := (hS P).1 hP
          exact mul_le_mul_of_nonneg_right
            (Real.log_le_log (by exact_mod_cast P.2.pos) (by exact_mod_cast hPowBound_76)) (by positivity)
    _ = Real.log M * ∑ n ∈ S.map e, (1 / (n : ℝ)) := by
        rw [← Finset.mul_sum, Finset.sum_map]
        rfl
    _ ≤ Real.log M * (1 + Real.log M) := by
        refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg ?_
          (fun n _ _ => by positivity)).trans (rangeLeLog_16 M)) hMeasureLeAdd
        intro n hn
        obtain ⟨P, hP, rfl⟩ := Finset.mem_map.1 hn
        exact Finset.mem_range.2 (Nat.lt_succ_of_le ((hS P).1 hP))

theorem logCardLeLog_2 (w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L) (Q : ℕ) (s : Finset (valuationSubringInProof L))
    (hs : ∀ p ∈ s, (p.1.P : ℕ) = Q) : ∑ p ∈ s, w.logCard p ≤ Real.log Q := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simpa using Real.log_natCast_nonneg Q
  · have hsub : s ⊆ ZeroFreeHalfPlane.Field.QuantitativeImpl.valuationSubringInProof_25 (L := L) {p₀.1.P} := fun p hp => by
      rw [ZeroFreeHalfPlane.Field.QuantitativeImpl.valuationSubringIff_2, Finset.mem_singleton]
      exact Subtype.ext ((hs p hp).trans (hs p₀ hp₀).symm)
    have h := ZeroFreeHalfPlane.Field.QuantitativeImpl.sumMemValuationSubring (L := L) {p₀.1.P} (fun _ => (1 : ℝ))
    calc ∑ p ∈ s, w.logCard p
        ≤ ∑ p ∈ ZeroFreeHalfPlane.Field.QuantitativeImpl.valuationSubringInProof_25 (L := L) {p₀.1.P}, w.logCard p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => valueNonneg_63 w p)
      _ = ∑ P ∈ ({p₀.1.P} : Finset Nat.Primes).filter (fun P => ValuationCondition L P),
            Real.log ((P : ℕ) : ℝ) * 1 := by
          rw [← h]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [logCardEqLog, mul_one]
      _ ≤ ∑ P ∈ ({p₀.1.P} : Finset Nat.Primes), Real.log ((P : ℕ) : ℝ) * 1 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun P _ _ => by rw [mul_one]; exact Real.log_natCast_nonneg _)
      _ = Real.log Q := by
          rw [Finset.sum_singleton, mul_one, hs p₀ hp₀]

end ArtinLSeries.SumMapLeLogIffExpLeTheory

end
