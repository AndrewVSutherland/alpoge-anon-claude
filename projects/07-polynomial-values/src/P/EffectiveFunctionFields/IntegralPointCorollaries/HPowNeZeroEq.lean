module
public import P.EffectiveFunctionFields.IntegralPointCorollaries.CorollariesIntegralCondition

@[expose] public section

noncomputable section
namespace Corollaries.Integral
open NumberField Height Module Polynomial Arithmetic.V AbcStatement Corollaries.Curves

private lemma powIdentity_563 {F : Type} [Field F] [NumberField F] (t : F) :
    logHeightFinrank_2 1 (t ^ 2) 0 = ht t / 3 := by
  have hvImpl : ![(0 : F) ^ 6, 1 ^ 3, (t ^ 2) ^ 2] = ![0, 1, t ^ 4] := by
    ext i; fin_cases i <;> simp; ring
  unfold logHeightFinrank_2 ht
  rw [hvImpl, logHeight_cons_zero, logHeight_swap, ← logHeight₁_eq_logHeight, logHeight₁_pow]
  push_cast
  field_simp
  ring

private lemma rootMapOneEq (rootInProof : NumberFieldCondition_10) {F E : Type} [Field F] [NumberField F] [Field E]
    [NumberField E] (f : F →+* E) (t : F) (ht0Impl : 4 + 27 * t ^ 4 ≠ 0) : ht (f t) = ht t := by
  obtain ⟨C, -, h⟩ := rootInProof
  have hd : 4 * (1 : F) ^ 3 + 27 * (t ^ 2) ^ 2 ≠ 0 := by
    convert ht0Impl using 1; ring
  have h1 := (h F 1 (t ^ 2) 0 t (by ring) hd).2.2.2.2 E f
  rw [map_one, map_pow, map_zero, powIdentity_563, powIdentity_563] at h1
  linarith

theorem hPowNeZeroEq (rootInProof : NumberFieldCondition_10) {F E : Type} [Field F] [NumberField F] [Field E]
    [NumberField E] (f : F →+* E) (z : F) : ht (f z) = ht z := by
  by_cases h0 : 4 + 27 * z ^ 4 = 0
  · have hz : z ≠ 0 := by
      rintro rfl; norm_num at h0
    have hi : 4 + 27 * z⁻¹ ^ 4 ≠ 0 := by
      intro h'
      have h'' : 4 * z ^ 4 + 27 = 0 := by
        have hz4Impl : z ^ 4 ≠ 0 := pow_ne_zero 4 hz
        field_simp at h'
        linear_combination h'
      have hLinearCombinationIdentity_4 : (713 : F) = 0 := by linear_combination 27 * h'' - 4 * h0
      norm_num at hLinearCombinationIdentity_4
    have key := rootMapOneEq rootInProof f z⁻¹ hi
    rw [map_inv₀] at key
    unfold ht at key ⊢
    rwa [logHeight₁_inv, logHeight₁_inv] at key
  · exact rootMapOneEq rootInProof f z h0

end Corollaries.Integral
