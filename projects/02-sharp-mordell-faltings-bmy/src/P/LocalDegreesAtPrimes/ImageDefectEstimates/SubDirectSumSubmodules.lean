import P.LocalDegreesAtPrimes.ImageDefectEstimates.SubDegCondition

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory
open ArithmeticProofFramework NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod ArithmeticProofFramework.BinaryForms

namespace MatrixSubCondition_3

variable (A : SubmoduleMaskElimMaskData)

theorem mulEqOne_17 {ι κ : Type} [Fintype ι] [DecidableEq κ] (e : ι ≃ κ) :
    reindexMatrix A.F e * reindexMatrix A.F e.symm = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm j) (fun k _ hk => by simp [reindexMatrix, Ne.symm hk])
    (by simp)]
  simp [reindexMatrix, Matrix.one_apply, eq_comm]

theorem subEqTop_19 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) :
    (⊤ : A.M.Sub ι).map (reindexMatrix A.F e) = ⊤ :=
  SubmoduleSystem.Sub.subEqTop_5 (mulEqOne_17 A e)

theorem degIdentity_9 {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    A.dg.deg (⊤ : A.M.Sub ι) = A.dg.deg (⊤ : A.M.Sub κ) := by
  classical
  rw [← subEqTop_19 A e, A.dg.reindex e ⊤ (SubmoduleSystem.GeneratedBy.top ι)]

theorem degIdentity_5 (ι : Type) [Fintype ι] :
    A.dg.deg (⊤ : A.M.Sub (ι ⊕ Unit)) = A.dg.deg (⊤ : A.M.Sub ι) := by
  rw [← SubmoduleSystem.Sub.subEqTop_11, A.dg.directSumSubmodules _ _ (SubmoduleSystem.GeneratedBy.top ι) (SubmoduleSystem.GeneratedBy.top Unit)]
  have unit : A.dg.deg (⊤ : A.M.Sub Unit) = 0 := A.degEqZero_2
  rw [unit, add_zero]

theorem degEqZero_7 (n : ℕ) : A.dg.deg (⊤ : A.M.Sub (Fin n)) = 0 := by
  induction n with
  | zero =>
    rw [← degIdentity_5, degIdentity_9 A (Equiv.emptySum (Fin 0) Unit)]
    exact A.degEqZero_2
  | succ n ih =>
    rw [← degIdentity_9 A ((Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv n).symm),
      degIdentity_5, ih]

theorem degEqZero_2 (ι : Type) [Fintype ι] : A.dg.deg (⊤ : A.M.Sub ι) = 0 := by
  classical
  rw [degIdentity_9 A (Fintype.equivFin ι), degEqZero_7]

theorem summableGtLog {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) {S : A.M.Sub ι}
    (hS : A.B.toGaussianGeometry.IsStepGenerated S) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * (A.B.relGrpOver ℓ t S).toReal :=
  (ENNReal.summable_toReal (A.dg.summable t S hS)).congr fun ℓ => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]

theorem natAbsLeN {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {t : Matrix κ ι ℤ} {N : ℕ}
    (hN : 1 ≤ N) (ht : maxEntryNatAbs t ≤ N) (k : κ) (j : ι ⊕ κ) : (RedDisjointEmptyLeftTheory.evalDistinctElim t k j).natAbs ≤ N := by
  rcases j with i | j
  · exact (Finset.le_sup (f := fun p : κ × ι => (t p.1 p.2).natAbs) (Finset.mem_univ (k, i))).trans ht
  · by_cases h : k = j
    · simpa [RedDisjointEmptyLeftTheory.evalDistinctElim, Matrix.one_apply, h] using hN
    · simp [RedDisjointEmptyLeftTheory.evalDistinctElim, h]

end MatrixSubCondition_3

open MatrixSubCondition_3 in
theorem subDirectSumSubmodules_2 (volume : MatrixSubCondition) (graph : MatrixSubCondition_5) : MatrixSubCondition_3 := by
  intro A ι κ _ _ _ _ t Λ N s hΛ hN ht
  have hS : A.B.toGaussianGeometry.IsStepGenerated ((⊤ : A.M.Sub ι).directSum Λ) := SubmoduleSystem.GeneratedBy.directSumSubmodules (SubmoduleSystem.GeneratedBy.top ι) hΛ
  have integralIdentity := volume A (RedDisjointEmptyLeftTheory.evalDistinctElim t) _ N hS (by omega) (natAbsLeN hN ht)
  have cut := graph A t Λ hΛ
  have ker : ((⊤ : A.M.Sub ι).directSum Λ) ⊓ SubmoduleSystem.Sub.comap (intMatrixCast A.F (RedDisjointEmptyLeftTheory.evalDistinctElim t)) ⊥ =
      RedDisjointEmptyLeftTheory.evalDistinctEqComapSubmodule (intMatrixCast A.F t) Λ := by
    rw [RedDisjointEmptyLeftTheory.oneApplyEq]
  have split : A.dg.deg ((⊤ : A.M.Sub ι).directSum Λ) = A.dg.deg Λ := by
    rw [A.dg.directSumSubmodules _ _ (SubmoduleSystem.GeneratedBy.top ι) hΛ, degEqZero_2, zero_add]
  have rank : FiniteMassSubmoduleSystem.rank (((⊤ : A.M.Sub ι).directSum Λ).map (intMatrixCast A.F (RedDisjointEmptyLeftTheory.evalDistinctElim t))) ≤ Fintype.card κ :=
    (FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe le_top).trans_eq (by rw [FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, A.eNNRealLeMetric, mul_one])
  have scale := mul_le_mul_of_nonneg_right rank (Real.log_nonneg (by exact_mod_cast hN : (1 : ℝ) ≤ N))
  have tau : ∑ ℓ ∈ s, Real.log ℓ * (A.B.relGrpOver ℓ (RedDisjointEmptyLeftTheory.evalDistinctElim t) ((⊤ : A.M.Sub ι).directSum Λ)).toReal ≤
      A.B.rankLeMinpoly (RedDisjointEmptyLeftTheory.evalDistinctElim t) ((⊤ : A.M.Sub ι).directSum Λ) :=
    (summableGtLog A _ hS).sum_le_tsum s fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have sizes : Fintype.card (ι ⊕ κ) + Fintype.card κ = Fintype.card ι + 2 * Fintype.card κ := by
    rw [Fintype.card_sum]; ring
  have mono : lamBinEntropy (Fintype.card ι + Fintype.card κ) ≤ lamBinEntropy (Fintype.card ι + 2 * Fintype.card κ) := monotoneInProof_4 (by omega)
  rw [ker, split, sizes] at integralIdentity
  linarith

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory
