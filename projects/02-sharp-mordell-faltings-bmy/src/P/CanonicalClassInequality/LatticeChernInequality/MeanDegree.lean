import P.CanonicalClassInequality.LatticeChernInequality.DisjointUnion
import P.CanonicalClassInequality.LatticeChernInequality.Frames

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem meanDegree_2 : BaseSubCondition_4 := by
  intro hB hS hE L Ω K _ _ _ _ _ t x ht hx Y _ _ Λ ν U hI hpos
  obtain ⟨hA, hIn⟩ := hI
  have hM := hB.2.mean L Ω t ht
  have hD := hB.2.degree L Ω t ht Y Y Y
  have hr : finrank Ω U ≠ 0 := by
    intro h0
    have hvImpl : ∀ b : FieldPointAbsoluteValueStrictData L t, integralIdentity Ω (ν b) (algebraMapIdentity U) = 1 := by
      intro b
      have : IsEmpty (Fin (finrank Ω U)) := by rw [h0]; infer_instance
      simp [integralIdentity]
    have h1 : integralIdentity_2 ν U = 0 := by
      simp only [integralIdentity_2, hvImpl, valueEqZero_15]
      exact hM.vInProof.aevalIff
    linarith
  have hNeInProof : U ≠ ⊥ := by
    rintro rfl
    exact hr (finrank_bot Ω Y)
  have hCompletionIdentityEqUnfold : (0 : ℝ) < finrank Ω U := by exact_mod_cast Nat.pos_of_ne_zero hr
  have hq : 0 < integralIdentity_2 ν U / finrank Ω U := div_pos hpos hCompletionIdentityEqUnfold
  obtain ⟨v, hvU, hv0Impl, hValuationPolynomial⟩ := hD.small ν U (integralIdentity_2 ν U / finrank Ω U / 2) hA hNeInProof (by linarith)
  obtain ⟨hDslopeIdentity, -⟩ := hD.line ν U v hA hvU hv0Impl
  obtain ⟨a, ha0, hab⟩ :=
    hS L Ω t ht (fun b => logLeNatAbs (ν b v)) hDslopeIdentity (by unfold arithmeticInProof_9 at hValuationPolynomial; linarith)
  refine ⟨a • v, smul_ne_zero ha0 hv0Impl, fun V hV => ?_⟩
  obtain ⟨b, hb⟩ := hE L Ω t ht (V.comap (algebraMap Ω K)) (fun c => hV c)
  refine hIn b V (fun c hc => hb c hc) (a • v) (U.smul_mem a hvU) ?_
  rw [symEq (hA.1 b) a hvU]
  have key : 0 ≤ logLeNatAbs (b.1 a) + logLeNatAbs (ν b v) := hab b
  by_cases h0 : ν b v = 0
  · simp [h0]
  have ha' : b.1 a ≠ 0 := (Valuation.ne_zero_iff _).2 ha0
  rw [← mulBoundInProof_5 ha' h0] at key
  rw [← not_lt]
  intro hlt
  have : 0 < Real.log ((b.1 a * ν b v : ℝ≥0) : ℝ) := Real.log_pos (by exact_mod_cast hlt)
  simp only [logLeNatAbs] at key
  linarith

end Arithmetic.Parshin.LatticeChernInequality
