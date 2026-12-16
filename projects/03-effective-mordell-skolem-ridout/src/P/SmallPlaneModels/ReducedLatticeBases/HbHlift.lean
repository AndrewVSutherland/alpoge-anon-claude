module
public import P.SmallPlaneModels.ReducedLatticeBases.ArithmeticCondition

@[expose] public section

namespace Arithmetic.CurveReduction.MatrixPosDefCondition_2

open NumberField Module

variable {K : Type*} [Field K] {E : Type*} [AddCommGroup E] [Module K E]

private theorem toFunNonneg_2 [NumberField K] (N : NumberFieldToFunInfinitePlaceData K E) (w : InfinitePlace K)
    (s : E) :
    0 ≤ N.toFun w s := by
  have h := N.add_le w s (-s)
  rw [add_neg_cancel, ← zero_smul K s, N.smul, ← neg_one_smul K s, N.smul] at h
  have hw : w (-1 : K) = 1 := by
    change w.1 (-1) = 1
    rw [AbsoluteValue.map_neg, map_one]
  rw [map_zero, zero_mul, hw, one_mul] at h
  linarith

private theorem linearIndependentLeSubmodule_2 {ι : Type*} {f : E} (hf : f ≠ 0) (v : ι → E)
    (b' : Basis ι K (E ⧸ Submodule.span K {f}))
    (hvImpl : ∀ a, (Submodule.span K {f}).mkQ (v a) = b' a) :
    LinearIndependent K (fun o : Option ι => o.elim f v) ∧
      ⊤ ≤ Submodule.span K (Set.range fun o : Option ι => o.elim f v) := by
  have hcomp : (Submodule.span K {f}).mkQ ∘ v = b' := funext hvImpl
  refine ⟨linearIndependent_option.2 ⟨?_, fun hmem => hf ?_⟩, ?_⟩
  · exact LinearIndependent.of_comp _ (hcomp ▸ b'.linearIndependent :)
  · change f ∈ Submodule.span K (Set.range v) at hmem
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hmem
    have hc0 : c = 0 := by
      refine linearIndependent_iff.1 b'.linearIndependent c ?_
      have h := congrArg (Submodule.span K {f}).mkQ hc
      simp only [Finsupp.sum, map_sum, map_smul, hvImpl] at h
      rw [Finsupp.linearCombination_apply, Finsupp.sum, h, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_span_singleton_self f
    simpa [hc0] using hc.symm
  · rw [top_le_iff, Option.range_eq, Submodule.span_insert]
    change K ∙ f ⊔ Submodule.span K (Set.range v) = ⊤
    rw [← Submodule.map_mkQ_eq_top, Submodule.map_span, ← Set.range_comp, hcomp, b'.span_eq]

theorem hbHlift : NumberFieldSubmoduleCondition_7 := by
  intro K _ _ E _ _ _ _ N M f κ N' ι b' hκ hfM hf hN hb'
  have hlift : ∀ a, ∃ s ∈ M, (Submodule.span K {f}).mkQ s = b' a := fun a => by
    simpa [submoduleSpanInProof_6] using hb' a
  choose s hOneLeSM hsq using hlift
  choose t ht using hN
  choose α hα using fun a => hκ fun w => t w (s a)
  obtain ⟨v, gramSchmidtNormedInProof_2⟩ : ∃ v : ι → E, v = fun a => s a - (α a : K) • f := ⟨_, rfl⟩
  have polynomialAeval_26 : ∀ a, (Submodule.span K {f}).mkQ (v a) = b' a := fun a => by
    rw [← hsq a]
    simp [gramSchmidtNormedInProof_2, (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_span_singleton_self f)]
  obtain ⟨hli, hspImpl⟩ := linearIndependentLeSubmodule_2 hf v b' polynomialAeval_26
  refine ⟨Basis.mk hli hspImpl, by simp, fun a => by simpa using polynomialAeval_26 a, fun o => ?_, fun a w => ?_⟩
  · cases o with
    | none => simpa using hfM
    | some a =>
      have hAlgebraMapSmulIdentity : (α a : K) • f = α a • f := algebraMap_smul K (α a) f
      simp only [Basis.mk_apply, Option.elim_some, gramSchmidtNormedInProof_2, hAlgebraMapSmulIdentity]
      exact M.sub_mem (hOneLeSM a) (M.smul_mem (α a) hfM)
  · have hsplit : v a = (s a - t w (s a) • f) + (t w (s a) - α a) • f := by
      rw [sub_smul, sub_add_sub_cancel, gramSchmidtNormedInProof_2]
    simp only [Basis.mk_apply, Option.elim_some]
    calc N.toFun w (v a)
        ≤ N.toFun w (s a - t w (s a) • f) + w (t w (s a) - α a) * N.toFun w f := by
          rw [hsplit, ← N.smul]
          exact N.add_le _ _ _
      _ ≤ 2 * N'.toFun w (b' a) + κ * N.toFun w f := by
          rw [← hsq a]
          exact add_le_add (ht w (s a))
            (mul_le_mul_of_nonneg_right (hα a w) (toFunNonneg_2 N w f))

end Arithmetic.CurveReduction.MatrixPosDefCondition_2
