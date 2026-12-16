module
public import P.ExplicitAbcCorollaries.SquarefreeGaps.NcardConditionFactorialCondition

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

namespace SquarefreeConditionCondition

theorem powDvdN (n : ℕ) : Squarefree n ↔ ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  simp only [sq]

theorem squarefreeIffPrimeCondition {z g m : ℕ}
    (H : ¬ ∃ i ≤ g, ∃ p : ℕ, p.Prime ∧ z < p ∧ p ^ 2 ∣ m + i) (i : ℕ) (hi : i ≤ g) :
    Squarefree (m + i) ↔ PrimeCondition_29 z (m + i) := by
  rw [powDvdN]
  constructor
  · exact fun h p hp _ => h p hp
  · intro h p hp hdvd
    by_cases hpz : p ≤ z
    · exact h p hp hpz hdvd
    · exact H ⟨i, hi, p, hp, by omega, hdvd⟩

theorem squarefreeIff_2 (hMatrixBound : SquarefreeCondition_2) {z g m : ℕ} (hg : 1 ≤ g)
    (H : ¬ ∃ i ≤ g, ∃ p : ℕ, p.Prime ∧ z < p ∧ p ^ 2 ∣ m + i) :
    (Squarefree m ∧ sInfSquarefree m = g) ↔ PrimeConditionCondition_10 z g m := by
  have e := squarefreeIffPrimeCondition H
  have e0 : Squarefree m ↔ PrimeCondition_29 z m := by simpa using e 0 (Nat.zero_le g)
  rw [hMatrixBound m g hg, PrimeConditionCondition_10, e0, e g le_rfl]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  exact forall_congr' fun i => forall_congr' fun _ => forall_congr' fun h2 => by rw [e i h2.le]

theorem ncardBound_9 (P Q B : ℕ → Prop) (N : ℕ) (h : ∀ m, ¬ B m → P m → Q m) :
    {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ P m}.ncard ≤
      {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Q m}.ncard + {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ B m}.ncard := by
  have hsub : {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ P m} ⊆
      {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Q m} ∪ {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ B m} := by
    rintro m ⟨h1, h2, hP⟩
    by_cases hB : B m
    · exact Or.inr ⟨h1, h2, hB⟩
    · exact Or.inl ⟨h1, h2, h m hB hP⟩
  have hfin : ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Q m} ∪ {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ B m}).Finite :=
    (Set.finite_Iic N).subset fun m hm => hm.elim (fun h => h.2.1) fun h => h.2.1
  exact (Set.ncard_le_ncard hsub hfin).trans (Set.ncard_union_le _ _)

end SquarefreeConditionCondition

open SquarefreeConditionCondition in
theorem primeNcardBound : SquarefreeConditionCondition := by
  intro hMatrixBound expInProof_151 z g N hz hg
  set B : ℕ → Prop := fun m => ∃ i ≤ g, ∃ p : ℕ, p.Prime ∧ z < p ∧ p ^ 2 ∣ m + i
  have h1 := ncardBound_9 (fun m => Squarefree m ∧ sInfSquarefree m = g) (PrimeConditionCondition_10 z g) B N
    fun m hB hP => (squarefreeIff_2 hMatrixBound hg hB).1 hP
  have h2 := ncardBound_9 (PrimeConditionCondition_10 z g) (fun m => Squarefree m ∧ sInfSquarefree m = g) B N
    fun m hB hP => (squarefreeIff_2 hMatrixBound hg hB).2 hP
  have hB := expInProof_151 z g N hz
  have c1 : ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ sInfSquarefree m = g}.ncard : ℝ) ≤
      {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ PrimeConditionCondition_10 z g m}.ncard +
        {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ B m}.ncard := by exact_mod_cast h1
  have c2 : ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ PrimeConditionCondition_10 z g m}.ncard : ℝ) ≤
      {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ sInfSquarefree m = g}.ncard +
        {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ B m}.ncard := by exact_mod_cast h2
  rw [abs_sub_le_iff]
  constructor <;> linarith

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
