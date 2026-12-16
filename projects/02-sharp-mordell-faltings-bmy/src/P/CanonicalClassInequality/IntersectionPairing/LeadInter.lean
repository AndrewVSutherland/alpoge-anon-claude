import P.CanonicalClassInequality.IntersectionPairing.InterHs2

noncomputable section

namespace Arithmetic.Parshin.Inter

open Module FunctionFieldCurves IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

def LeadCondition {F : Type} [Field F] (g : F → ℝ) : Prop := ∀ a a', a ≠ 0 → a' ≠ 0 → g (a * a') = g a + g a'

namespace LeadCondition

variable {F : Type} [Field F] {g : F → ℝ} (h : LeadCondition g)
include h

theorem ackMembership : g 1 = 0 := by simpa using h 1 1 one_ne_zero one_ne_zero

theorem fderivIdentity {a : F} (ha : a ≠ 0) : g a⁻¹ = -g a := by
  have := h a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, h.ackMembership] at this
  linarith

theorem evalLePow {a a' : F} (ha : a ≠ 0) (ha' : a' ≠ 0) : g (a / a') = g a - g a' := by
  rw [div_eq_mul_inv, h _ _ ha (inv_ne_zero ha'), h.fderivIdentity ha', sub_eq_add_neg]

theorem pow {a : F} (ha : a ≠ 0) (n : ℕ) : g (a ^ n) = n * g a := by
  induction n with
  | zero => simp [h.ackMembership]
  | succ n ih => rw [pow_succ, h _ _ (pow_ne_zero n ha) ha, ih]; push_cast; ring

theorem adjoinEqPow_2 {a : F} (ha : a ≠ 0) (n : ℤ) : g (a ^ n) = n * g a := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · simp [h.pow ha]
  · simp [h.fderivIdentity (pow_ne_zero n ha), h.pow ha]

theorem inlMemInr {J : Type} (s : Finset J) (a : J → F) (ha : ∀ j ∈ s, a j ≠ 0) : g (∏ j ∈ s, a j) = ∑ j ∈ s, g (a j) := by
  induction s using Finset.induction_on with
  | empty => simp [h.ackMembership]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, h _ _ (ha j (Finset.mem_insert_self _ _))
      (Finset.prod_ne_zero_iff.2 fun i hi => ha i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => ha i (Finset.mem_insert_of_mem hi)]

end LeadCondition

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem haMapMulGt (w : Valuation F ℝ≥0) : LeadCondition fun a => logLeNatAbs (w a) := fun a a' ha ha' => by
  simp only [map_mul]
  exact mulBoundInProof_5 ((map_ne_zero w).2 ha) ((map_ne_zero w).2 ha')

def lead (b : Valuation Ω ℝ≥0) (x : PlaceImpl Ω F) (a : F) : ℝ := logLeNatAbs (b (x.val (a / x.aevalIff_4 ^ x.valuationIdentity a)))

theorem leadIdentity_5 (b : Valuation Ω ℝ≥0) {x : PlaceImpl Ω F} {a : F} (h : x.valuationIdentity a = 0) :
    lead b x a = logLeNatAbs (b (x.val a)) := by simp [lead, h]

variable [IrreducibleSubmoduleCondition Ω F]

theorem aevalIffNeValuationIdentity (hC : CardInjectiveSupportMonomialPrimes) (x : PlaceImpl Ω F) {a : F} (ha : a ≠ 0) :
    a / x.aevalIff_4 ^ x.valuationIdentity a ≠ 0 ∧ x.valuationIdentity (a / x.aevalIff_4 ^ x.valuationIdentity a) = 0 ∧ x.val (a / x.aevalIff_4 ^ x.valuationIdentity a) ≠ 0 := by
  have hp := x.aevalIffNeZero hC.ratFunc_3
  have h1 : a / x.aevalIff_4 ^ x.valuationIdentity a ≠ 0 := div_ne_zero ha (zpow_ne_zero _ hp)
  have h2 : x.valuationIdentity (a / x.aevalIff_4 ^ x.valuationIdentity a) = 0 := by
    rw [x.valuationIdentityIdentity_2 hC.unfoldVAdd ha (zpow_ne_zero _ hp), x.valuationIdentityIdentity hC.unfoldVAdd hp, x.evalIdentity_6 hC.ratFunc_3]
    ring
  exact ⟨h1, h2, (x.valuationIdentityIff_2 hC h1 (Or.inr h2.ge)).2 h2⟩

theorem leadInProof_3 (hC : CardInjectiveSupportMonomialPrimes) (b : Valuation Ω ℝ≥0) (x : PlaceImpl Ω F) : LeadCondition (lead b x) := fun a a' ha ha' => by
  obtain ⟨-, h2, h3⟩ := aevalIffNeValuationIdentity hC x ha
  obtain ⟨-, h2', h3Impl⟩ := aevalIffNeValuationIdentity hC x ha'
  have hp := x.aevalIffNeZero hC.ratFunc_3
  unfold lead
  rw [hC.unfoldVAdd Ω F x a a' ha ha', zpow_add₀ hp, mul_div_mul_comm,
    x.algebraMapInProof_2 hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (Or.inr h2.ge) (Or.inr h2'.ge), map_mul]
  exact mulBoundInProof_5 ((map_ne_zero b).2 h3) ((map_ne_zero b).2 h3Impl)

end Arithmetic.Parshin.Inter
