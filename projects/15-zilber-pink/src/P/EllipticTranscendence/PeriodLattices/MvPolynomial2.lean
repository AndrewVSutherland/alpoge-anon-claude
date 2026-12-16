import Mathlib
import P.EllipticTranscendence.PeriodLattices.IsCMConditionCondition
import P.EllipticTranscendence.PeriodLattices.ArithmeticAbelianHeights

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.C

namespace MaxSynthPendingDepthAddLeftCancelTheory

theorem unfoldIsCMConditionNe (hJImpl : JInvariantUnlikelyIntersections.J.IsCMCondition_4) {n : ℕ} {x : Fin n → ℂ} {i k : Fin n} (h : IsCMCondition_2 x i k) :
    IsCMCondition_5 x i k ∨ (i ≠ k ∧ IsCMCondition_5 x i i ∧ IsCMCondition_5 x k k) := by
  unfold IsCMCondition_2 at h
  by_cases hik : i = k
  · left
    unfold IsCMCondition_5
    rw [if_pos hik] at h ⊢
    exact h
  · rw [if_neg hik] at h
    obtain ⟨N, hN⟩ := h
    by_cases hc : IsCMImpl (x i)
    · right
      refine ⟨hik, ?_, ?_⟩
      · unfold IsCMCondition_5
        rw [if_pos rfl]
        exact hc
      · unfold IsCMCondition_5
        rw [if_pos rfl]
        exact (hJImpl N _ _ hN).1 hc
    · left
      unfold IsCMCondition_5
      rw [if_neg hik]
      exact ⟨hc, N, hN⟩

def mvPolynomialInProof_7 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K))
    (t : Fin n × Fin n × Fin n × Fin n) : Set (Fin n → ℂ) :=
  {x | x ∈ mvPolynomialAeval_3 p ∧ s(t.1, t.2.1) ≠ s(t.2.2.1, t.2.2.2) ∧ IsCMCondition_5 x t.1 t.2.1 ∧
    IsCMCondition_5 x t.2.2.1 t.2.2.2}

theorem gbInProof_2 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    {p : Ideal (MvPolynomial (Fin n) K)} (h : IsCMAlgebraMapCondition_2 p) (T : Finset (Fin n)) :
    IsCMAlgebraMapCondition T p :=
  ⟨fun i _ c hc => h.1 i c hc, fun i _ k _ N hik => h.2 i k N hik⟩

theorem eqIffNe {n : ℕ} {a b : Fin n} (h : a ≠ b) : s(a, a) ≠ s(b, b) := by
  intro he
  rw [Sym2.eq_iff] at he
  rcases he with ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact h h1

end MaxSynthPendingDepthAddLeftCancelTheory

open MaxSynthPendingDepthAddLeftCancelTheory in
theorem mvPolynomialLeOfEq (hC : SubringPullCondition) (hJImpl : JInvariantUnlikelyIntersections.J.IsCMCondition_4) : MinpolyCondition := by
  intro A B hA hU K _ _ _ n p hp hdim hNS
  have hfin : ∀ t : Fin n × Fin n × Fin n × Fin n, (mvPolynomialInProof_7 p t).Finite := by
    intro t
    by_cases hNeInProof : s(t.1, t.2.1) ≠ s(t.2.2.1, t.2.2.2)
    · exact (hC A B hA hU K n p hp (le_of_eq hdim) t.1 t.2.1 t.2.2.1 t.2.2.2 hNeInProof
        (gbInProof_2 hNS _)).subset (fun x hx => ⟨hx.1, hx.2.2.1, hx.2.2.2⟩)
    · exact Set.finite_empty.subset (fun x hx => (hNeInProof hx.2.1).elim)
  refine (Set.finite_iUnion hfin).subset ?_
  rintro x ⟨hx, i, k, i', k', hNeInProof, h1, h2⟩
  rw [Set.mem_iUnion]
  rcases unfoldIsCMConditionNe hJImpl h1 with g1 | ⟨hik, ga, gb⟩
  · rcases unfoldIsCMConditionNe hJImpl h2 with g2 | ⟨hik', placeMaxMembership, gb'⟩
    · exact ⟨(i, k, i', k'), hx, hNeInProof, g1, g2⟩
    · exact ⟨(i', i', k', k'), hx, eqIffNe hik', placeMaxMembership, gb'⟩
  · exact ⟨(i, i, k, k), hx, eqIffNe hik, ga, gb⟩

theorem gbInProof : IsCMConditionCondition_3 := fun hC hJImpl => mvPolynomialLeOfEq hC hJImpl

theorem hyNPos_10 (hC : SubringPullCondition) : MinpolyCondition := mvPolynomialLeOfEq hC JInvariantUnlikelyIntersections.J.hyNPos_4

end JInvariantUnlikelyIntersections.C
