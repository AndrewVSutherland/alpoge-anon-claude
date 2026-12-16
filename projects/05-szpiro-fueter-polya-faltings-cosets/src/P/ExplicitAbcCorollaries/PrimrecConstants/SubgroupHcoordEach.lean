module
public import P.ExplicitAbcCorollaries.PrimrecConstants.ComputableCondition

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

open AbcStatement Corollaries

namespace CoprimeConditionCondition_2

private lemma powLeftInjective (hR : CoprimeCondition_5) (hT : CoprimeCondition_3)
    (K : ℕ → ℕ) (hK : NaturalInequalityAtCondition K) (N x y z : ℕ) (hN : K 0 + 7 ≤ N) (hx : 0 < x) (hy : 0 < y)
    (h : x ^ N + y ^ N = z ^ N) : False := by
  obtain ⟨X, Y, Z, hX, hY, hXY, hXLeAdd⟩ := hR N x y z (by omega) hx hy h
  exact hT K hK N X Y Z hX hY hXY hXLeAdd hN

end CoprimeConditionCondition_2

open CoprimeConditionCondition_2 in
theorem subgroupHcoordEach : CoprimeConditionCondition_2 := by
  intro hR3 coefficientNormMvPolynomial matroidInProof_2 hV4 subgroupInProof_13 hcoordEach_2 K κ C hK hC N hN a b a' b' hab hab' heq
  unfold arithmeticExplicitInequalities_16 at hN
  have inlInr : N ≠ 0 := by omega
  rcases Nat.eq_zero_or_pos b with hb | hb
  · obtain rfl : a = 0 := by omega
    subst hb
    have h0 : b' ^ N = 0 := by
      rw [zero_pow inlInr, add_zero] at heq
      omega
    have : b' = 0 := (pow_eq_zero_iff inlInr).mp h0
    omega
  rcases Nat.eq_zero_or_pos b' with hb' | hb'
  · obtain rfl : a' = 0 := by omega
    subst hb'
    have h0 : b ^ N = 0 := by
      rw [zero_pow inlInr, add_zero] at heq
      omega
    have : b = 0 := (pow_eq_zero_iff inlInr).mp h0
    omega
  rcases Nat.eq_zero_or_pos a with ha | ha <;> rcases Nat.eq_zero_or_pos a' with ha' | ha'
  · subst ha ha'
    rw [zero_pow inlInr, zero_add, zero_add] at heq
    exact ⟨rfl, Nat.pow_left_injective inlInr heq⟩
  · subst ha
    rw [zero_pow inlInr, zero_add] at heq
    exact (powLeftInjective hR3 coefficientNormMvPolynomial K hK N a' b' b (by omega) ha' hb' heq.symm).elim
  · subst ha'
    rw [zero_pow inlInr, zero_add] at heq
    exact (powLeftInjective hR3 coefficientNormMvPolynomial K hK N a b b' (by omega) ha hb heq).elim
  · by_cases h1 : a = a'
    · subst h1
      exact ⟨rfl, Nat.pow_left_injective inlInr (Nat.add_left_cancel heq)⟩
    by_cases h2 : a = b'
    · subst h2
      have hbbImpl : b ^ N = a' ^ N := by omega
      have : b = a' := Nat.pow_left_injective inlInr hbbImpl
      omega
    exfalso
    obtain ⟨g, A, B, A', B', hg, rfl, rfl, rfl, rfl, hcop, hE⟩ :=
      matroidInProof_2 N a b a' b' (by omega) ha hb ha' hb' heq
    have hA : 0 < A := Nat.pos_of_mul_pos_left ha
    have hB : 0 < B := Nat.pos_of_mul_pos_left hb
    have hA' : 0 < A' := Nat.pos_of_mul_pos_left ha'
    have hB' : 0 < B' := Nat.pos_of_mul_pos_left hb'
    have hABound_3 : A ≠ A' := fun h => h1 (by rw [h])
    have hAB' : A ≠ B' := fun h => h2 (by rw [h])
    exact hcoordEach_2 κ C hC N A B A' B' hA hB hA' hB' hABound_3 hE (subgroupInProof_13 N A B A' B' hcop)
      (hV4 N A B A' B' (by omega) hA hB hA' hB' hABound_3 hAB' hE) (by omega)

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
