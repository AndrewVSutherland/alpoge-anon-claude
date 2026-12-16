import P.AbcPolynomialMethod.GeneralPosition.ValConditionCondition

noncomputable section
namespace Arithmetic.G
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits

theorem keyVal_3 (h : ∀ T : FinDecDepRulesData, T.ArithmeticBoundConditionCondition → ValCondition_31 T) : ComputableMonotoneCondition := by
  intro T hT
  by_contra hNeInProof
  have key : ∀ i : ℕ, ∃ (J : ℝ) (y : T.V → T.ι → ℤ) (M : ℤ),
      ((i : ℕ) : ℝ) ≤ J ∧ T.Val i J y ∧ M ≠ 0 ∧ intLogHeight M ≤ T.k * J ∧ ¬ PrimeValCondition T J y M := by
    intro i
    have hi : ¬ T.ValuationConditionConjCondition i i := fun hh => hNeInProof ⟨i, i, hh⟩
    simp only [FinDecDepRulesData.ValuationConditionConjCondition, not_forall, exists_prop] at hi
    obtain ⟨J, hJImpl, y, hy, M, hM, hlpImpl, hc⟩ := hi
    exact ⟨J, y, M, hJImpl, hy, hM, hlpImpl, hc⟩
  choose J y M hJImpl using key
  obtain ⟨i, hi⟩ := h T hT J y M fun i => ⟨(hJImpl i).1, (hJImpl i).2.1, (hJImpl i).2.2.1, (hJImpl i).2.2.2.1⟩
  exact (hJImpl i).2.2.2.2 hi

theorem keyVal_2 (hD : DepSubmoduleCondition PrimePowerModules.matrixInProof_219) (hL : DepMatrixCondition_7 PrimePowerModules.matrixInProof_219) (hA : ArithmeticCondition_145 PrimePowerModules.matrixInProof_219)
    (hR : DepSmallCondition PrimePowerModules.matrixInProof_219) (hB : ValConditionCondition_2 PrimePowerModules.matrixInProof_219) : ComputableMonotoneCondition :=
  keyVal_3 (hB hL (hA hD) hR)

theorem keyVal (hP : ∀ R : UltrafilterFilterAtTopUniformOnData, 0 < R.n → Nonempty (PrimePowerModules.MatrixIndepConditionFilterPrimesData PrimePowerModules.matrixInProof_219 R))
    (hD : DepSubmoduleCondition PrimePowerModules.matrixInProof_219) (hW : ArithmeticCondition_154 PrimePowerModules.matrixInProof_219) (hA : ArithmeticCondition_145 PrimePowerModules.matrixInProof_219)
    (hR : DepSmallCondition PrimePowerModules.matrixInProof_219) (hB : ValConditionCondition_2 PrimePowerModules.matrixInProof_219) : ComputableMonotoneCondition :=
  keyVal_2 hD (hW hP) hA hR hB

end Arithmetic.G
