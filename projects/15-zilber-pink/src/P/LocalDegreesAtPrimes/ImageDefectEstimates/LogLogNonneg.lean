import P.LocalDegreesAtPrimes.ImageDefectEstimates.ArithmeticAllDegreesFormCondition
import P.LocalDegreesAtPrimes.ImageDefectEstimates.InjInjective
import P.LocalDegreesAtPrimes.ImageDefectEstimates.SubIdentity
import P.LocalDegreesAtPrimes.ImageDefectEstimates.FinTransEq
import P.LocalDegreesAtPrimes.ImageDefectEstimates.IntFin

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryEstimates SubmoduleSystem.Sub

namespace PrimesIntegralIdentityCondition_6

section Graph
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem comapSubmoduleIdentity_55 (t : Matrix κ ι K) (Λ : M.Sub κ) :
    RedDisjointEmptyLeftTheory.evalDistinctEqComapSubmodule t Λ = (Λ.comap t).map (Matrix.fromRows (1 : Matrix ι ι K) t) := by
  refine aEqB fun x => ?_
  rw [RedDisjointEmptyLeftTheory.comapSubmoduleIffInr]
  simp only [specIffTop, submoduleSystemIffArithmeticAction, arithmeticActionEqElim, arithmeticActionEqEval]
  constructor
  · rintro ⟨hx, e⟩
    refine ⟨fun i => x (.inl i), e ▸ hx, ?_⟩
    funext j
    cases j with
    | inl i => rfl
    | inr k => exact congrFun e k
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy, rfl⟩

end Graph

variable (A : SubmoduleMaskElimMaskData) (q : Nat.Primes) {n : A.X q}

theorem subEqZero_5 {ι : Type} [Fintype ι] (n : A.X q) : A.B.grpOverPrimes q (⊥ : A.M.Sub ι) n = 0 := by
  rw [NumberFieldPrimesPlaceDegData.grpOverPrimes, SubBigOperatorsTheory.ElimConditionValuationCondition.PrimesMatrixCondition_3.subEqBot, ClosedSubmoduleSystem.subEqZero_2 n.pt.2]

theorem subEqZero_4 {ι : Type} [Fintype ι] (hn : (A.natDegreeNeEval_2 q).integralIdentity n = 0) : A.B.grpOverPrimes q (⊤ : A.M.Sub ι) n = 0 := by
  have integralIdentity : (A.natDegreeNeEval_2 q).T.toLatticeSystem.logIndex n.pt.1 = 0 := hn
  rw [NumberFieldPrimesPlaceDegData.grpOverPrimes, SubBigOperatorsTheory.ElimConditionValuationCondition.PrimesMatrixCondition_3.subIdentity_2, ClosedSubmoduleSystem.cardIdentity_6 n.pt.2, integralIdentity, mul_zero]

theorem directSumSubmodulesEqAdd_4 {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ) (n : A.X q) :
    A.B.grpOverPrimes q (S.directSum S' : A.M.Sub (ι ⊕ κ)) n = A.B.grpOverPrimes q S n + A.B.grpOverPrimes q S' n := by
  rw [NumberFieldPrimesPlaceDegData.grpOverPrimes, A.B.subInProof_17, ClosedSubmoduleSystem.directSumSubmodulesEqAdd_3 (A.B.hGrpOverIdentity q S).1 (A.B.hGrpOverIdentity q S').1 n.pt.2]
  rfl

theorem closedEq_2 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι ℤ}
    {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) (n : A.X q) :
    A.B.grpOverPrimes q (S.map (intMatrixCast A.F t)) n = A.B.grpOverPrimes q S n := by
  rw [NumberFieldPrimesPlaceDegData.grpOverPrimes, PadicValIntENNRealTheory.PrimesPadicValIntCondition.grpOverIdentity_8 A q h S, ClosedSubmoduleSystem.limUnderEqInfCommEq h (A.B.hGrpOverIdentity q S).1 n.pt.2]
  rfl

theorem actArithmeticActionEq {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : A.M.Sub ι) {T : A.M.Sub κ}
    (h : ∀ x, x ∈ T.1 ↔ (fun i => x (e i)) ∈ S.1) (n : A.X q) : A.B.grpOverPrimes q T n = A.B.grpOverPrimes q S n := by
  classical
  have act : ∀ x : ι → A.M.W, arithmeticAction A.M.W (reindexMatrix A.F e) x = fun k => x (e.symm k) :=
    arithmeticActionIdentity_10 e.symm _ (fun k => by simp [reindexMatrix]) fun k i hi => by
      simp only [reindexMatrix, ite_eq_right_iff, one_ne_zero, imp_false]
      exact fun he => hi (by rw [← he, Equiv.symm_apply_apply])
  have eq : T = S.map (intMatrixCast A.F (reindexMatrix ℤ e)) := by
    rw [applyIteCastEq]
    refine aEqB fun x => (h x).trans ?_
    constructor
    · exact fun hx => ⟨_, hx, by simp [act]⟩
    · rintro ⟨y, hy, rfl⟩
      simpa [act] using hy
  rw [eq, closedEq_2 A q (matrixEqOne_36 e)]

theorem valueEqZero_702 {ι : Type} [Fintype ι] [IsEmpty ι] (S : A.M.Sub ι) (n : A.X q) : A.B.grpOverPrimes q S n = 0 := by
  have eq : S = ⊥ := aEqB fun x => by
    rw [Subsingleton.elim x 0]
    exact ⟨fun _ => (⊥ : A.M.Sub ι).1.zero_mem, fun _ => S.1.zero_mem⟩
  rw [eq, subEqZero_5]

theorem subEqSum_3 {ι : Type} [Fintype ι] (n : A.X q) (J : Type) [Fintype J] :
    ∀ S : J → A.M.Sub ι, A.B.grpOverPrimes q (SubmoduleSystem.Sub.pi S : A.M.Sub (ι × J)) n = ∑ j, A.B.grpOverPrimes q (S j) n := by
  refine Fintype.induction_empty_option
    (P := fun J _ => ∀ S : J → A.M.Sub ι, A.B.grpOverPrimes q (SubmoduleSystem.Sub.pi S : A.M.Sub (ι × J)) n = ∑ j, A.B.grpOverPrimes q (S j) n)
    ?_ ?_ ?_ J
  · intro J J' _ e ih S
    let := Fintype.ofEquiv J' e.symm
    rw [← e.sum_comp, ← ih _]
    refine actArithmeticActionEq A q ((Equiv.refl ι).prodCongr e) _ (fun x => ?_) n
    rw [submoduleSystemIff, submoduleSystemIff]
    exact (e.forall_congr_right (q := fun j => (fun i => x (i, j)) ∈ (S j).1)).symm
  · exact fun S => (valueEqZero_702 A q _ n).trans Finset.sum_empty.symm
  · intro J _ ih S
    rw [Fintype.sum_option, ← ih, ← directSumSubmodulesEqAdd_4]
    let e : ι ⊕ ι × J ≃ ι × Option J :=
      { toFun := Sum.elim (fun i => (i, none)) fun p => (p.1, some p.2)
        invFun := fun p => p.2.elim (.inl p.1) fun j => .inr (p.1, j)
        left_inv := by rintro (i | p) <;> rfl
        right_inv := by rintro ⟨i, _ | j⟩ <;> rfl }
    refine actArithmeticActionEq A q e _ (fun x => ?_) n
    rw [submoduleSystemIff, directSumSubmodulesIffInl, submoduleSystemIff, Option.forall]
    rfl

theorem sumIdentity_69 {ι : Type} [Fintype ι] (U : ι → A.M.Sub Unit) (n : A.X q) :
    A.B.grpOverPrimes q (BinaryForms.piSubspace U) n = ∑ j, A.B.grpOverPrimes q (U j) n := by
  rw [← subEqSum_3 A q n ι U]
  refine actArithmeticActionEq A q (Equiv.uniqueProd ι Unit) _ (fun x => ?_) n
  rw [submoduleSystemIff, BinaryForms.iffEquivIdentity]
  rfl

variable {A q} {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k)

theorem lamEqSum_2 (hn : (A.natDegreeNeEval_2 q).integralIdentity n = 0) :
    A.B.grpOverPrimes q (RedDisjointEmptyLeftTheory.lam E.z E.R) n = ∑ v, (A.natDegreeNeEval_2 q).b (E.z v) n := by
  rw [RedDisjointEmptyLeftTheory.lam, sumIdentity_69 A q (fun i : RedDisjointEmptyLeftTheory.TruncCarrier E.R => (E.z i.1).step ((E.R i.1 : ℝ) - (i.2 : ℕ))),
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [PadicValIntENNRealTheory.PrimesIsCoprimeCondition_2.iocIdentity_3 q (E.int v) hn,
    PadicValIntENNRealTheory.PrimesIsCoprimeCondition_2.iocEqRange_2 (E.R v) fun a => A.B.grpOverPrimes q ((E.z v).step a) n, Finset.sum_range]

theorem lamInProof_20 : A.B.toGaussianGeometry.IsStepGenerated (RedDisjointEmptyLeftTheory.lam E.z E.R) := by
  rw [RedDisjointEmptyLeftTheory.lam, BinaryForms.piSubspace, ← Finset.inf_univ_eq_iInf]
  exact SubmoduleSystem.GeneratedBy.infGtPow _ fun i _ => ((E.fin i.1).2 _).comap _

theorem subBound_12 (hn : (A.natDegreeNeEval_2 q).integralIdentity n = 0) {e : ℕ} (he : 2 * E.sumR ≤ e) :
    ∑ v, (A.natDegreeNeEval_2 q).b (E.z v) n - (A.B.relGrpOver q (RedDisjointEmptyLeftTheory.evalDistinctElim (RedDisjointEmptyLeftTheory.co E.existsIsUnitFactorial E.R e))
      ((⊤ : A.M.Sub (Fin e)).directSum (RedDisjointEmptyLeftTheory.lam E.z E.R))).toReal ≤ A.B.grpOverPrimes q (E.sections e) n := by
  classical
  set co := RedDisjointEmptyLeftTheory.co E.existsIsUnitFactorial E.R e
  set Λ := RedDisjointEmptyLeftTheory.lam E.z E.R
  set S : A.M.Sub (Fin e ⊕ RedDisjointEmptyLeftTheory.TruncCarrier E.R) := (⊤ : A.M.Sub (Fin e)).directSum Λ
  set t := RedDisjointEmptyLeftTheory.evalDistinctElim co
  have word : A.B.toGaussianGeometry.IsStepGenerated S :=
    SubmoduleSystem.GeneratedBy.directSumSubmodules (SubmoduleSystem.GeneratedBy.top _) (lamInProof_20 E)
  have fin : A.B.relGrpOver q t S ≠ ∞ := PadicValIntENNRealTheory.PrimesSupportMonomialCondition.matrixDistinct A q (A.dg.summable t S word)
  have hK : (A.natDegreeNeEval_2 q).T.IsPure ((A.B.grpOver q S) ⊓ SubmoduleSystem.Sub.comap t ⊥) := by
    rw [← SubBigOperatorsTheory.ElimConditionValuationCondition.PrimesMatrixCondition_3.submoduleSystemIdentity_4]
    exact (A.B.hGrpOverIdentity q _).1
  have law := ClosedSubmoduleSystem.submoduleSystemBound_2 t (A.B.hGrpOverIdentity q S).1 hK (A.B.hGrpOverIdentity q (S.map (intMatrixCast A.F t))).1
    (SubBigOperatorsTheory.ElimConditionValuationCondition.PrimesMatrixCondition_3.grpOverBound_5 A q t S) fin n.pt.2
  rw [← SubBigOperatorsTheory.ElimConditionValuationCondition.PrimesMatrixCondition_3.submoduleSystemIdentity_4] at law
  change A.B.grpOverPrimes q S n ≤ A.B.grpOverPrimes q _ n + A.B.grpOverPrimes q (S.map (intMatrixCast A.F t)) n + (A.B.relGrpOver q t S).toReal at law
  have evalDistinct : S.map (intMatrixCast A.F t) = ⊤ := by
    rw [RedDisjointEmptyLeftTheory.oneApplyEq]
    exact RedDisjointEmptyLeftTheory.subEqTop_14 _ _ (RedDisjointEmptyLeftTheory.subEqTop_12 E.toData E.cast E.one he)
  have split : Matrix.fromCols (1 : Matrix (Fin e) (Fin e) ℤ) (0 : Matrix (Fin e) (RedDisjointEmptyLeftTheory.TruncCarrier E.R) ℤ) *
      Matrix.fromRows (1 : Matrix (Fin e) (Fin e) ℤ) co = 1 := by
    rw [Matrix.fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero]
  have cast : intMatrixCast A.F (Matrix.fromRows (1 : Matrix (Fin e) (Fin e) ℤ) co) =
      Matrix.fromRows 1 (intMatrixCast A.F co) := by
    ext (i | i) j <;> simp [intMatrixCast, Matrix.one_apply]
  have ker : S ⊓ SubmoduleSystem.Sub.comap (intMatrixCast A.F t) ⊥ = (E.sections e).map (intMatrixCast A.F (Matrix.fromRows (1 : Matrix (Fin e) (Fin e) ℤ) co)) := by
    rw [RedDisjointEmptyLeftTheory.oneApplyEq, cast, RedDisjointEmptyLeftTheory.lamIdentity_7 E.toData E.cast E.one e]
    exact comapSubmoduleIdentity_55 _ _
  rw [ker, closedEq_2 A q split, evalDistinct, subEqZero_4 A q hn, add_zero] at law
  rw [directSumSubmodulesEqAdd_4, subEqZero_4 A q hn, zero_add, lamEqSum_2 E hn] at law
  linarith

end PrimesIntegralIdentityCondition_6

open PrimesIntegralIdentityCondition_6 in
theorem logLogNonneg : PrimesIntegralIdentityCondition_6 := by
  intro A k E q n hn
  have hL : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have hneg : ∀ v, -A.logInProof_2 q n (E.z v) = -A.D (E.z v) + Real.log q * (A.natDegreeNeEval_2 q).b (E.z v) n := fun v => by
    rw [SubmoduleMaskElimMaskData.logInProof_2]
    ring
  simp only [hneg, Finset.sum_add_distrib, ← Finset.mul_sum]
  rcases Nat.eq_zero_or_pos E.sumR with hR | hR
  · have hValueEqZero_16 : ∀ v, E.R v = 0 := fun v =>
      Nat.eq_zero_of_le_zero (hR ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
    have hD : ∀ v, A.D (E.z v) = 0 := fun v => by
      have := SubBigOperatorsTheory.DegLamCondition.iocIdentity_5 A (E.z v) (E.int v)
      rw [hValueEqZero_16 v] at this
      simpa using this
    have hb : ∀ v, (A.natDegreeNeEval_2 q).b (E.z v) n = 0 := fun v => by
      have := PadicValIntENNRealTheory.PrimesIsCoprimeCondition_2.iocIdentity_3 q (E.int v) hn
      rw [hValueEqZero_16 v] at this
      simpa using this
    simp only [hD, hb, neg_zero, Finset.sum_const_zero, mul_zero, add_zero, hR, Nat.cast_zero]
    rw [degLog, hR, mul_zero, SubBigOperatorsTheory.DegLamCondition.degEqZero_3, valueEqZero_702 A q]
    simp
  · have gam := SubBigOperatorsTheory.arithmeticAllDegreesForm_18 A E (2 * E.sumR) {q} hR (by omega)
    rw [Finset.sum_singleton] at gam
    have twist := subBound_12 E hn (le_refl (2 * E.sumR))
    have differentiableOnEqExp := PadicValIntENNRealTheory.LogDegCondition_2.logNonneg_19 E.H E.sumR hR
    have hsq : 0 ≤ (E.sumR : ℝ) ^ 2 := sq_nonneg _
    have factorialBound := mul_nonneg hsq differentiableOnEqExp
    have mapDomainEqDegree := mul_le_mul_of_nonneg_left twist hL
    rw [degLog]
    nlinarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
