module
public import P.ExplicitAbcCorollaries.SquarefreeGaps.ArithmeticExplicitInequalities
public import P.ExplicitAbcCorollaries.SquarefreeGaps.MaxLeMaxRight

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

open Arithmetic.IntegerAbcCorollaries.ArithmeticCondition_284 in
theorem mulIdentityDivNonneg : ArithmeticExplicitInequalities_14 := by
  intro c hT k hk N t ht
  have mulIdentity_19 : (0 : ℝ) < (t : ℝ) ^ k := by
    have : (0 : ℝ) < t := by exact_mod_cast ht
    positivity
  have hB : 0 ≤ (arithmeticExplicitInequalities_6 k : ℝ) / (t : ℝ) ^ k := div_nonneg (Nat.cast_nonneg _) mulIdentity_19.le
  have hstart : 1 ≤ arithmeticExplicitInequalities_7 c k := by simp [arithmeticExplicitInequalities_7]
  have key := ncardLeMul
    (fun m => Squarefree m ∧ ∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i))
    ((arithmeticExplicitInequalities_6 k : ℝ) / (t : ℝ) ^ k) hB (arithmeticExplicitInequalities_7 c k) hstart (fun x hx => by
      calc _ ≤ (arithmeticExplicitInequalities_6 k : ℝ) * x / (t : ℝ) ^ k := hT k hk x t hx ht
        _ = (arithmeticExplicitInequalities_6 k : ℝ) / (t : ℝ) ^ k * x := by ring) N
  calc _ ≤ 2 * ((arithmeticExplicitInequalities_6 k : ℝ) / (t : ℝ) ^ k) * N := key
    _ = 2 * (arithmeticExplicitInequalities_6 k : ℝ) * N / (t : ℝ) ^ k := by ring

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
