import P.CurvesOverFunctionFields.SlopeInequality.Inter
import P.CurvesOverFunctionFields.SlopeInequality.AddMonoidHomMk

namespace Arithmetic.FunctionFieldCurves.SlopeInequality

open Module TensorProduct
open scoped NNReal Classical

theorem singleInProof_23 : ArithmeticValuationCondition_8 := by
  intro hC hD k F _ _ _ _ X hg Q o y d a a' A hS hB m m' s hs
  set E : EqnLocallyOpensToBaseData k F := .single o m + .single y m' with hBallIdentity_2
  set E' : EqnLocallyOpensToBaseData k F := .single o (m + 1) + .single y (m' + 2) with matrixDep_18
  have hEE : ∀ P, E' P = E P + (if o = P then 1 else 0) + (if y = P then 2 else 0) := by
    intro P
    simp only [hBallIdentity_2, matrixDep_18, Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> ring
  have hif : ∀ P, (0 : ℤ) ≤ if o = P then 1 else 0 := fun P => by split_ifs <;> norm_num
  have hHmono_5 : ∀ P, (0 : ℤ) ≤ if y = P then 2 else 0 := fun P => by split_ifs <;> norm_num
  have hmono : pImpl k E ≤ pImpl k E' := withZeroExpLeExpLe hC.placeCondition (Finsupp.le_def.2 fun P => by
    have := hEE P; have := hif P; have := hHmono_5 P; omega)
  have hderImpl : ∀ u ∈ pImpl k E, a u ∈ pImpl k E' := by
    intro u hu
    rw [hC.placeCondition] at hu ⊢
    intro P
    have hz := P.evalIdentity_6 hC.ratFunc_3
    obtain ⟨h1, h2, -⟩ := (hD k F X P P.aevalIff_4 hz).1 d a hS.1
    have numInProof_6 := hEE P
    by_cases hAlgebraicNumbersDivisibility : P = y
    · have hay : P.oneLeFinrank (-1) (a P.aevalIff_4) := by
        rw [hAlgebraicNumbersDivisibility]; exact Or.inr (by rw [hS.2.1])
      have hg1 := h1 (-1) (by norm_num) hay _ u (hu P)
      rw [if_pos hAlgebraicNumbersDivisibility.symm] at numInProof_6
      have := hif P
      exact P.leTransInProof (by omega) hg1
    · have hyP : y ≠ P := fun h => hAlgebraicNumbersDivisibility h.symm
      have ha0 : P.oneLeFinrank 0 (a P.aevalIff_4) := hS.2.2 P hAlgebraicNumbersDivisibility
      rw [if_neg hyP] at numInProof_6
      by_cases hXDistinct : o = P
      · have := h1 0 (by norm_num) ha0 _ u (hu P)
        rw [if_pos hXDistinct] at numInProof_6
        exact P.leTransInProof (by omega) this
      · have hE0 : E P = 0 := by simp [hBallIdentity_2, hXDistinct, hyP]
        rw [if_neg hXDistinct, hE0] at numInProof_6
        have hu0 := hu P
        rw [hE0, neg_zero] at hu0
        rw [numInProof_6, add_zero, add_zero, neg_zero]
        exact h2 ha0 u hu0
  refine submoduleISupInduction (p := fun s => ∃ s' ∈ box (pImpl k E') (pImpl k E'), Q.ι s' = A (Q.ι s)) ?_ ?_ hs
  · intro u hu q hq
    refine ⟨a u ⊗ₜ[k] q + u ⊗ₜ[k] a q,
      Submodule.add_mem _ (boxMembership (hderImpl u hu) (hmono hq)) (boxMembership (hmono hu) (hderImpl q hq)), ?_⟩
    rw [map_add, FrameDerivationCondition_2.algebraMapIdentity_38, FrameDerivationCondition_2.algebraMapIdentity_38, FrameDerivationCondition_2.algebraMapIdentity_38, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      hB.1, hB.2.1, hB.2.2]
    ring
  · rintro s t ⟨s', hs', e1⟩ ⟨t', ht', e2⟩
    exact ⟨s' + t', Submodule.add_mem _ hs' ht', by rw [map_add, map_add, map_add, e1, e2]⟩

end Arithmetic.FunctionFieldCurves.SlopeInequality
