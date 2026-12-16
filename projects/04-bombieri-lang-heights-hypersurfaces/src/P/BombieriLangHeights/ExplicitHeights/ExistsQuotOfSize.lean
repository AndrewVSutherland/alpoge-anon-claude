module
public import P.BombieriLangHeights.ExplicitHeights.AlgOfSize

@[expose] public section

noncomputable section
namespace Arithmetic.ExplicitHeights.PairLiftCondition
open AbcStatement MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm

private theorem aevalDistinct_28 (P : Pair) (y : P.K) :
    ∃ a b : MvPolynomial (Fin (P.M + 1)) ℤ, aeval P.x b ≠ 0 ∧ aeval P.x b * y = aeval P.x a := by
  have hy : y ∈ IntermediateField.adjoin ℚ (Set.range P.x) := by
    rw [P.hIntermediateFieldEqTop]; exact IntermediateField.mem_top
  induction hy using IntermediateField.adjoin_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    exact ⟨X i, 1, by simp, by simp⟩
  | algebraMap r =>
    refine ⟨C r.num, C (r.den : ℤ), by simp, ?_⟩
    simp only [eq_intCast, eq_ratCast, map_intCast, map_natCast]
    rw [Rat.cast_def]
    field_simp
  | add z w _ _ hz hw =>
    obtain ⟨a, b, hb, he⟩ := hz
    obtain ⟨c, d, hd, hf⟩ := hw
    refine ⟨a * d + c * b, b * d, by simpa using mul_ne_zero hb hd, ?_⟩
    simp only [map_add, map_mul]
    rw [← he, ← hf]
    ring
  | inv z _ hz =>
    obtain ⟨a, b, hb, he⟩ := hz
    by_cases h0 : z = 0
    · exact ⟨0, 1, by simp, by simp [h0]⟩
    · refine ⟨b, a, ?_, ?_⟩
      · rw [← he]; exact mul_ne_zero hb h0
      · rw [← he]; field_simp
  | mul z w _ _ hz hw =>
    obtain ⟨a, b, hb, he⟩ := hz
    obtain ⟨c, d, hd, hf⟩ := hw
    refine ⟨a * c, b * d, by simpa using mul_ne_zero hb hd, ?_⟩
    simp only [map_mul]
    rw [← he, ← hf]
    ring

theorem existsQuotOfSize (P : Pair) (y : P.K) : ∃ g, QuotOfSize g P.x y := by
  obtain ⟨a, b, hb, he⟩ := aevalDistinct_28 P y
  obtain ⟨ga, ha⟩ := boundedDegreeEqAeval a
  obtain ⟨gb, hb'⟩ := boundedDegreeEqAeval b
  exact ⟨max ga gb, a, b, boundedDegree (le_max_left _ _) ha,
    boundedDegree (le_max_right _ _) hb', hb, he⟩

theorem existsQuotOfSize_2 (P : Pair) {ι : Type} [Finite ι] (y : ι → P.K) :
    ∃ g, ∀ i, QuotOfSize g P.x (y i) := by
  have := Fintype.ofFinite ι
  choose g hg using fun i => existsQuotOfSize P (y i)
  exact ⟨∑ i, g i, fun i =>
    quotOfSize (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) (hg i)⟩

end Arithmetic.ExplicitHeights.PairLiftCondition
