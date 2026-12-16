module
public import P.ExplicitAbcCorollaries.PrimrecConstants.ComputableCondition

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

namespace UnivConditionCondition_2

theorem corollariesUnivCondition_2 {a b c d : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (hac : a ≠ c) (sumBound : a ≠ d) (h : a + b = c + d) :
    Corollaries.NoVanishingSubsum ![a, b, -c, -d] := by
  intro s hNeInProof hs
  obtain ⟨x, hx⟩ := hNeInProof
  obtain ⟨y, hy⟩ : ∃ y, y ∉ s := by
    by_contra! hallImpl
    exact hs (Finset.eq_univ_of_forall hallImpl)
  have hsum : ∑ i ∈ s, ![a, b, -c, -d] i
      = ∑ i, if i ∈ s then ![a, b, -c, -d] i else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hsum, Fin.sum_univ_four]
  have hinImpl : (0 : Fin 4) ∈ s ∨ (1 : Fin 4) ∈ s ∨ (2 : Fin 4) ∈ s ∨ (3 : Fin 4) ∈ s := by
    fin_cases x <;> simp_all
  have hout : (0 : Fin 4) ∉ s ∨ (1 : Fin 4) ∉ s ∨ (2 : Fin 4) ∉ s ∨ (3 : Fin 4) ∉ s := by
    fin_cases y <;> simp_all
  by_cases h0 : (0 : Fin 4) ∈ s <;> by_cases h1 : (1 : Fin 4) ∈ s <;>
    by_cases h2 : (2 : Fin 4) ∈ s <;> by_cases h3 : (3 : Fin 4) ∈ s <;>
    simp [h0, h1, h2, h3] at hinImpl hout ⊢ <;> omega

end UnivConditionCondition_2

open UnivConditionCondition_2 in
theorem hAHB_2 : UnivConditionCondition_2 := by
  intro N A B A' B' hN hA hB hA' hB' hABound_3 hAB' heq
  have inlInr : N ≠ 0 := by omega
  have hinj : Function.Injective fun n : ℕ => n ^ N := Nat.pow_left_injective inlInr
  refine corollariesUnivCondition_2 (a := (A : ℤ) ^ N) (b := (B : ℤ) ^ N) (c := (A' : ℤ) ^ N)
    (d := (B' : ℤ) ^ N) (by positivity) (by positivity) (by positivity) (by positivity) ?_ ?_
    (by exact_mod_cast heq)
  · intro h
    exact hABound_3 (hinj (by exact_mod_cast h))
  · intro h
    exact hAB' (hinj (by exact_mod_cast h))

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
