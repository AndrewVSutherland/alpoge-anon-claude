module
public import P.ExplicitAbcCorollaries.SquarefreeGaps.ComputableCondition

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

namespace ArithmeticExplicitInequalities_9

theorem squarefreeEqIcc (N g : ℕ) :
    ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ sInfSquarefree m = g}.ncard) =
      ((Finset.Icc 1 N).filter (fun m => Squarefree m ∧ sInfSquarefree m = g)).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext m
  simp [and_assoc]

theorem iccIdentity_2 (hB : ArithmeticExplicitInequalities_13) (A : ℝ) (G N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N with Squarefree m ∧ sInfSquarefree m ≤ G, (sInfSquarefree m : ℝ) ^ A =
      ∑ g ∈ Finset.Icc 1 G, (g : ℝ) ^ A *
        ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ sInfSquarefree m = g}.ncard : ℝ) := by
  set s := (Finset.Icc 1 N).filter (fun m => Squarefree m ∧ sInfSquarefree m ≤ G)
  have hmaps : ∀ m ∈ s, sInfSquarefree m ∈ Finset.Icc 1 G := by
    intro m hm
    obtain ⟨hm1, -, hMBound⟩ : m ∈ Finset.Icc 1 N ∧ Squarefree m ∧ sInfSquarefree m ≤ G := by
      simpa [s] using hm
    exact Finset.mem_Icc.2 ⟨(hB m (Finset.mem_Icc.1 hm1).1).1, hMBound⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun g hg => ?_
  have hDerivativeIdentity_2 : g ≤ G := (Finset.mem_Icc.1 hg).2
  rw [Finset.sum_congr rfl (g := fun _ => (g : ℝ) ^ A) (fun m hm => by
    rw [(Finset.mem_filter.1 hm).2]), Finset.sum_const, nsmul_eq_mul, mul_comm, squarefreeEqIcc]
  congr 3
  ext m
  simp only [s, Finset.mem_filter]
  constructor
  · rintro ⟨⟨h1, h2, -⟩, h4⟩
    exact ⟨h1, h2, h4⟩
  · rintro ⟨h1, h2, h4⟩
    exact ⟨⟨h1, h2, h4 ▸ hDerivativeIdentity_2⟩, h4⟩

end ArithmeticExplicitInequalities_9

open ArithmeticExplicitInequalities_9 in
theorem iccIdentityAddDiv : ArithmeticExplicitInequalities_9 := by
  intro hEqImpl hB A G N
  rw [hEqImpl, ← iccIdentity_2 hB, ← add_div]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not
    ((Finset.Icc 1 N).filter (fun m => Squarefree m)) (fun m => sInfSquarefree m ≤ G)]
  simp only [Finset.filter_filter, not_le]

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
