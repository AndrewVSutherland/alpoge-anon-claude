module
public import P.SmallPlaneModels.ChartEquations.Arithmetic

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [submoduleInProof_4 k L]

theorem adjoinEqTop_22 {x y : L} (P : valuationSubringInProof k L) {a b : k}
    (hx : P.valuationIdentity (x - algebraMap k L a) = 1) (hy : P.1 (y - algebraMap k L b) < 1)
    (hsep : ∀ Q : valuationSubringInProof k L, Q.1 (x - algebraMap k L a) < 1 → Q.1 (y - algebraMap k L b) < 1 → Q = P) :
    adjoin k {x, y} = ⊤ := by
  set M := adjoin k {x, y}
  have hAevalEqRange : x ∈ M := subset_adjoin k _ (Set.mem_insert x {y})
  have toExtInProof_19 : y ∈ M := subset_adjoin k _ (Set.mem_insert_of_mem x rfl)
  have hM : M ≠ ⊥ := fun h => by
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 (h ▸ hAevalEqRange)
    rw [← hc, ← map_sub, P.algebraMapEqZero] at hx
    exact zero_ne_one hx
  have := submoduleInProof_4.intermediateFieldGt M hM
  let m := EncPrimrecCondition.natDegreeNeEval (k := k) M.val
  have hφ : ∀ f : M, m.φ f = f := fun _ => rfl
  have hSLeUniv : ∀ Q, m.finrankBound Q = m.finrankBound P → Q = P := fun Q hQ => by
    have key : ∀ (z : L) (hz : z ∈ M) (c : k), P.1 (z - algebraMap k L c) < 1 →
        Q.1 (z - algebraMap k L c) < 1 := fun z hz c h => by
      have e : z - algebraMap k L c = m.φ (⟨z, hz⟩ - algebraMap k M c) := rfl
      rw [e, finrankBoundIff_5, hQ, ← finrankBoundIff_5, ← e] at *
      exact h
    refine hsep Q (key x hAevalEqRange a ?_) (key y toExtInProof_19 b hy)
    rw [← P.valuationIdentityPos (fun h => by simp [h, valuationSubringInProof.valuationIdentity] at hx), hx]
    exact one_pos
  have hx' : x - algebraMap k L a = m.φ (⟨x, hAevalEqRange⟩ - algebraMap k M a) := rfl
  have he : m.e P = 1 := by
    have := m.valuationIdentityEqComapDistinct P (⟨x, hAevalEqRange⟩ - algebraMap k M a)
    rw [← hx', hx] at this
    exact Int.eq_one_of_mul_eq_one_right (m.valuePos P).le this.symm
  have hs : (m.sMembership (m.finrankBound P)).toFinset = {P} :=
    Finset.ext fun Q => by simpa using ⟨hSLeUniv Q, fun h => h ▸ rfl⟩
  have hdegImpl := sMembershipIdentity m (m.finrankBound P)
  rw [hs, Finset.sum_singleton, he] at hdegImpl
  have hsurj := (m.surjectiveIff_3).1 (by exact_mod_cast hdegImpl.symm)
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨w, rfl⟩ := hsurj z
  exact w.2

end Arithmetic.CurveReduction
