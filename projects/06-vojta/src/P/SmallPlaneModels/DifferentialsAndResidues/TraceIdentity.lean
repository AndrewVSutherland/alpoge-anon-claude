module
public import P.SmallPlaneModels.DifferentialsAndResidues.PolynomialIdentity

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V IntermediateField
open scoped WithZero

namespace FunctionFieldDifferentials

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [submoduleInProof_4 k F]

section SubringResidueFieldUnitData

variable (p : ℕ) [Fact p.Prime] [CharP F p]

omit [Fact p.Prime] [IsAlgClosed k] [submoduleInProof_4 k F] in
private theorem cIdentity_36 {L : Type} [Field L] [CharP L p] {y h : L}
    {c : Fin p → L} (hu : ∃! c : Fin p → L, h = ∑ i : Fin p, c i ^ p * y ^ (i : ℕ))
    (hc : h = ∑ i : Fin p, c i ^ p * y ^ (i : ℕ)) : subLt p y h = c := by
  unfold subLt
  split_ifs
  exact hu.unique hu.exists.choose_spec hc

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
private theorem traceIdentity_36 {K L : Type} [Field K] [Field L] [Algebra K L]
    [Algebra.IsSeparable K L] [CharP K p] (a : L) :
    Algebra.trace K L (a ^ p) = Algebra.trace K L a ^ p := by
  by_cases hfin : FiniteDimensional K L
  · have : CharP (AlgebraicClosure K) p :=
      charP_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective p
    apply (algebraMap K (AlgebraicClosure K)).injective
    rw [trace_eq_sum_embeddings (E := AlgebraicClosure K), (algebraMap K _).map_pow,
      trace_eq_sum_embeddings (E := AlgebraicClosure K), sum_pow_char]
    simp_rw [map_pow]
  · have hb : ¬∃ s : Finset L, Nonempty (Module.Basis s K L) :=
      fun ⟨_, ⟨b⟩⟩ => hfin (Module.Basis.finiteDimensional_of_finite b)
    simp only [Algebra.trace_eq_zero_of_not_exists_basis K hb, LinearMap.zero_apply,
      zero_pow (Fact.out : p.Prime).ne_zero]

theorem traceIdentity_27 {x : F} (hx : CoeffSubfieldCondition k x) [submoduleInProof_4 k k⟮x⟯] (w : k⟮x⟯)
    (hwK : CoeffSubfieldCondition k w) (withZeroInProof : CoeffSubfieldCondition k (w : F)) (h : F) :
    Algebra.trace k⟮x⟯ F (subLtOut p (w : F) h) = subLtOut p w (Algebra.trace k⟮x⟯ F h) := by
  have := hx.2
  have : CharP k⟮x⟯ p := (algebraMap k⟮x⟯ F).charP (algebraMap k⟮x⟯ F).injective p
  obtain ⟨c, hc, -⟩ := sumIdentity_45 p withZeroInProof h
  have hcx : subLt p (w : F) h = c :=
    cIdentity_36 p (sumIdentity_45 p withZeroInProof h) hc
  have htrImpl : Algebra.trace k⟮x⟯ F h = ∑ i : Fin p, Algebra.trace k⟮x⟯ F (c i) ^ p * w ^ (i : ℕ) := by
    conv_lhs => rw [hc]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hxi : (w : F) ^ (i : ℕ) = algebraMap k⟮x⟯ F (w ^ (i : ℕ)) := by
      rw [map_pow]
      rfl
    rw [hxi, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, traceIdentity_36, mul_comm]
  have hu := sumIdentity_45 p hwK (Algebra.trace k⟮x⟯ F h)
  unfold subLtOut
  rw [cIdentity_36 p hu htrImpl, hcx]

end SubringResidueFieldUnitData

end FunctionFieldDifferentials
