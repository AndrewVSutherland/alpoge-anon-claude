import P.ResidueGeometry.PrimeErrorTerms.PrimesErr

open scoped BigOperators
noncomputable section
namespace Arithmetic.E.PairMemDomUpperData
open Arithmetic.E

theorem primesCondition_2 : PrimesCondition := by
  intro A d n S m m' q q' h hm hqqImpl
  obtain ⟨B, hB, hq⟩ := h
  exact ⟨B, hB.trans hm, fun P hP logHeightInProof_8 => hqqImpl P hP (hq P hP logHeightInProof_8)⟩

theorem hBHq : PrimesCondition_2 := by
  classical
  intro A d n S m m' q q' h h'
  obtain ⟨B, hB, hq⟩ := h
  obtain ⟨B', hB', hq'⟩ := h'
  refine ⟨B ∪ B', ?_, fun P hP logHeightInProof_8 => ?_⟩
  · have h1 : ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by
      exact_mod_cast Finset.card_union_le B B'
    linarith
  · rw [Finset.mem_union, not_or] at logHeightInProof_8
    exact ⟨hq P hP logHeightInProof_8.1, hq' P hP logHeightInProof_8.2⟩

theorem primesCard : PrimesCardCondition_5 := by
  classical
  intro A d n S ι s m r h
  have h' : ∀ i ∈ s, ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ m ∧ ∀ P ∈ S.W, P ∉ B → r i P := h
  choose! B hB hr using h'
  refine ⟨s.biUnion B, ?_, fun P hP logHeightInProof_8 i hi => hr i hi P hP fun hPi =>
      logHeightInProof_8 (Finset.mem_biUnion.2 ⟨i, hi, hPi⟩)⟩
  calc ((s.biUnion B).card : ℝ) ≤ ((∑ i ∈ s, (B i).card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ = ∑ i ∈ s, ((B i).card : ℝ) := by push_cast; rfl
    _ ≤ ∑ _i ∈ s, m := Finset.sum_le_sum hB
    _ = s.card * m := by rw [Finset.sum_const, nsmul_eq_mul]

theorem cardTransLt : PrimesCardCondition_6 := by
  classical
  intro A d n S m q h hm
  obtain ⟨B, hB, hq⟩ := h
  have hlt : B.card < S.W.card := by exact_mod_cast hB.trans_lt hm
  obtain ⟨P, hPW, logHeightInProof_8⟩ : ∃ P ∈ S.W, P ∉ B := by
    by_contra hcon
    push_neg at hcon
    exact absurd (Finset.card_le_card fun P hP => hcon P hP) (not_le.2 hlt)
  exact ⟨P, hPW, hq P hPW logHeightInProof_8⟩

theorem arithmeticInProof_110 : PrimesLogCondition_6 := by
  intro A d n S q h
  exact ⟨∅, by simp, fun P hP _ => h P hP⟩

theorem filterLeT_2 (S : Finset Nat.Primes) (f : Nat.Primes → ℝ)
    (hf : ∀ P, 0 ≤ f P) {T ε : ℝ}
    (h : ∑ P ∈ S, f P * Real.log ((P : ℕ) : ℝ) ≤ T) :
    ((S.filter fun P => ε < f P).card : ℝ) * (ε * (1 / 2)) ≤ T := by
  classical
  calc _ = (S.filter fun P => ε < f P).card • (ε * (1 / 2)) := (nsmul_eq_mul _ _).symm
    _ ≤ ∑ P ∈ S.filter (fun P => ε < f P), f P * Real.log ((P : ℕ) : ℝ) :=
        Finset.card_nsmul_le_sum _ _ _ fun P hP =>
          mul_le_mul (Finset.mem_filter.1 hP).2.le (ArithmeticProofFramework.Ultralimits.PrimesCardCondition_2.logBound_26 P.2)
              (by norm_num) (hf P)
    _ ≤ ∑ P ∈ S, f P * Real.log ((P : ℕ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ =>
          mul_nonneg (hf P) (Real.log_natCast_nonneg _)
    _ ≤ T := h

theorem filterLeDivIff : PrimesLogCondition_7 := by
  classical
  intro A d n S f T ε hf hε hT
  refine ⟨S.W.filter fun P => ε < f P, ?_, fun P hP logHeightInProof_8 => ?_⟩
  · rw [le_div_iff₀ hε]
    linarith [filterLeT_2 S.W f hf (ε := ε) (hT S.W)]
  · by_contra hcon
    exact logHeightInProof_8 (Finset.mem_filter.2 ⟨hP, not_le.1 hcon⟩)

theorem filterPrimes_3 : ExpIsUnitCondition := by
  classical
  intro A d n S u T hu0 logNumberField_3
  refine ⟨S.W.filter fun P : Nat.Primes => ((P : ℕ) : ℤ) ∣ u, ?_, fun P hP logHeightInProof_8 => ?_⟩
  · have hc : (S.W.filter fun P : Nat.Primes => ((P : ℕ) : ℤ) ∣ u).card ≤
        u.natAbs.primeFactors.card := by
      refine Finset.card_le_card_of_injOn (fun P : Nat.Primes => (P : ℕ)) (fun P hP => ?_)
        (fun P _ Q _ h => Subtype.ext h)
      have hd := (Finset.mem_filter.1 (Finset.mem_coe.1 hP)).2
      show (P : ℕ) ∈ u.natAbs.primeFactors
      rw [Nat.mem_primeFactors]
      exact ⟨P.2, by simpa using Int.natAbs_dvd_natAbs.2 hd, Int.natAbs_ne_zero.2 hu0⟩
    exact le_trans (by exact_mod_cast hc) (ArithmeticProofFramework.Ultralimits.PrimesCardCondition_2.primeFactorsBound hu0 logNumberField_3)
  · have hnd : ¬ ((P : ℕ) : ℤ) ∣ u := fun h => logHeightInProof_8 (Finset.mem_filter.2 ⟨hP, h⟩)
    refine ⟨hnd, ?_⟩
    rw [ZMod.coe_int_isUnit_iff_isCoprime]
    push_cast
    exact ((Nat.prime_iff_prime_int.1 P.2).coprime_iff_not_dvd.2 hnd).pow_left

end Arithmetic.E.PairMemDomUpperData
