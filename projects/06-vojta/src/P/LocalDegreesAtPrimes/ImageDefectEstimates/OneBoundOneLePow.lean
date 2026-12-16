import P.LocalDegreesAtPrimes.ImageDefectEstimates.SubDegCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory
open ArithmeticProofFramework NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod ArithmeticProofFramework.BinaryForms

variable {A : SubmoduleMaskElimMaskData} {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k)

private theorem lamInProof_20 : A.B.toGaussianGeometry.IsStepGenerated (RedDisjointEmptyLeftTheory.lam E.z E.R) := by
  rw [RedDisjointEmptyLeftTheory.lam, piSubspace, ← Finset.inf_univ_eq_iInf]
  exact SubmoduleSystem.GeneratedBy.infGtPow _ fun i _ => ((E.fin i.1).2 _).comap _

private theorem natCastNatAbsCastLeLe (v : Fin k) (i j : Fin 2) : |E.existsIsUnitFactorial v i j| ≤ E.H := by
  have le : (E.existsIsUnitFactorial v i j).natAbs ≤ maxEntryNatAbs (E.existsIsUnitFactorial v) :=
    Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.existsIsUnitFactorial v p.1 p.2).natAbs) (Finset.mem_univ (i, j))
  rw [Int.abs_eq_natAbs]
  exact_mod_cast le.trans (E.bound v)

private theorem oneBound_4 (hR : 1 ≤ E.sumR) : 1 ≤ E.H := by
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 hR)
  refine Nat.one_le_iff_ne_zero.2 fun h => ?_
  have zero : E.existsIsUnitFactorial v = 0 := by
    ext i j
    simpa [h] using natCastNatAbsCastLeLe E v i j
  simpa [zero] using E.one v

private theorem univSupLePow_2 (e : ℕ) : maxEntryNatAbs (RedDisjointEmptyLeftTheory.co E.existsIsUnitFactorial E.R e) ≤ (2 * E.H) ^ (e - 1) := by
  refine Finset.sup_le fun ⟨⟨v, i⟩, j⟩ _ => ?_
  have adj : ∀ a b, |(E.existsIsUnitFactorial v).adjugate a b| ≤ E.H := fun a b => by
    rw [Matrix.adjugate_fin_two]
    fin_cases a <;> fin_cases b <;> simpa using natCastNatAbsCastLeLe E v _ _
  have int : |RedDisjointEmptyLeftTheory.co E.existsIsUnitFactorial E.R e ⟨v, i⟩ j| ≤ (2 * E.H) ^ (e - 1) := by
    rw [RedDisjointEmptyLeftTheory.co, Matrix.mul_apply]
    by_cases h : (i : ℕ) < e
    · rw [Finset.sum_eq_single ⟨i, h⟩ (fun a _ ha => by simp [trunc, Fin.val_ne_iff.2 ha.symm]) (by simp)]
      simpa [trunc] using RedDisjointEmptyLeftTheory.coeffCoeffOne adj e _ j
    · rw [Finset.sum_eq_zero fun a _ => by simp [trunc, (a.2.trans_le (not_lt.1 h)).ne'], abs_zero]
      positivity
  zify
  simpa using int

theorem oneBoundOneLePow (comap : MatrixSubCondition_3) (lam : DegLamCondition) : PrimesLogCondition_2 := by
  intro A k E e s hR he
  have hH := oneBound_4 E hR
  have hN : 1 ≤ (2 * E.H) ^ (e - 1) := Nat.one_le_pow _ _ (by omega)
  have law := comap A (RedDisjointEmptyLeftTheory.co E.existsIsUnitFactorial E.R e) (RedDisjointEmptyLeftTheory.lam E.z E.R) ((2 * E.H) ^ (e - 1)) s
    (lamInProof_20 E) hN (univSupLePow_2 E e)
  rw [lam A E, ← RedDisjointEmptyLeftTheory.lamIdentity_7 E.toData E.cast E.one e, Fintype.card_fin, RedDisjointEmptyLeftTheory.cardEqSum_2,
    ← BinaryForms.Data.sumR] at law
  have evalDistinct := A.dg.nonpos _ (SubmoduleSystem.GeneratedBy.map (intMatrixCast A.F (RedDisjointEmptyLeftTheory.evalDistinctElim (RedDisjointEmptyLeftTheory.co E.existsIsUnitFactorial E.R e)))
    (SubmoduleSystem.GeneratedBy.directSumSubmodules (SubmoduleSystem.GeneratedBy.top _) (lamInProof_20 E)))
  have hsRange := RedDisjointEmptyLeftTheory.logBound_9 (e := e) (R := E.sumR) (H := E.H) (m := E.sumR) (by omega) le_rfl hR hH
  rw [RedDisjointEmptyLeftTheory.powLeAdd, Real.log_pow] at hsRange
  push_cast at law hsRange
  rw [Real.log_pow] at law
  linarith

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory
