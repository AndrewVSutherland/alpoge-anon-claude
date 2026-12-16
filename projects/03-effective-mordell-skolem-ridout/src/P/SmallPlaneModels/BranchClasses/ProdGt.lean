module
public import P.SmallPlaneModels.BranchClasses.SubmoduleEqAdd

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [submoduleInProof_4 k F]

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
theorem mulMemAdd_28 {x : F} {n j : ℕ} {f g : F} (hf : f ∈ submoduleInProof_62 k x n) (hg : g ∈ submoduleInProof_62 k x j) :
    f * g ∈ submoduleInProof_62 k x (n + j) := by
  unfold submoduleInProof_62 at *
  rw [Nat.cast_add, add_smul]
  exact mulMemAdd_2 hf hg

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
theorem prodMemAdd {x : F} {n j m : ℕ} {f : Fin m → F} {η : F}
    (hf : ∀ s, f s ∈ submoduleInProof_62 k x n) (hη : η ∈ submoduleInProof_62 k x j) :
    (∏ s, f s) * η ∈ submoduleInProof_62 k x (n * m + j) := by
  induction m with
  | zero => simpa using hη
  | succ m ih =>
    rw [Fin.prod_univ_succ, mul_assoc, show n * (m + 1) + j = n + (n * m + j) by ring]
    exact mulMemAdd_28 (hf 0) (ih fun s => hf s.succ)

theorem prodGt_46 {x : F} (hx : CoeffSubfieldCondition k x) (hg : 2 ≤ genusImpl k F) {n j : ℕ}
    (hn : 2 ≤ n) (hj : n + 2 ≤ j) {ι κ : Type} {f : ι → F} {η : κ → F}
    (hf : submoduleInProof_62 k x n ≤ Submodule.span k (Set.range f))
    (hη : submoduleInProof_62 k x j ≤ Submodule.span k (Set.range η)) (m : ℕ) :
    submoduleInProof_62 k x (n * m + j) ≤
      Submodule.span k (Set.range fun q : (Fin m → ι) × κ => (∏ s, f (q.1 s)) * η q.2) := by
  induction m with
  | zero =>
    rw [mul_zero, zero_add]
    refine hη.trans (Submodule.span_mono ?_)
    rintro _ ⟨c, rfl⟩
    exact ⟨(Fin.elim0, c), by simp⟩
  | succ m ih =>
    have hle : n + 2 ≤ n * m + j := hj.trans (Nat.le_add_left _ _)
    rw [show n * (m + 1) + j = n + (n * m + j) by ring, ← submoduleEqAdd_5 hx hn hle hg,
      Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have hab := Submodule.mul_mem_mul (hf ha) (ih hb)
    rw [Submodule.span_mul_span] at hab
    refine Submodule.span_mono ?_ hab
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨q, rfl⟩, rfl⟩
    refine ⟨(Fin.cons i q.1, q.2), ?_⟩
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_assoc]

end Arithmetic.CurveReduction
