import P.LocalDegreesAtPrimes.ImageDefectBasics.SubDegCondition

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.ElimConditionValuationCondition
open ArithmeticProofFramework NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

def addLeCard (A : SubmoduleMaskElimMaskData) {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (t : Matrix κ ι ℤ) : ℝ :=
  A.dg.deg S - A.dg.deg (S ⊓ SubmoduleSystem.Sub.comap (intMatrixCast A.F t) (⊥ : A.M.Sub κ)) - A.dg.deg
      (S.map (intMatrixCast A.F t)) +
    A.B.rankLeMinpoly t S

def PrimesMatrixCondition_3 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ)
      (S : A.M.Sub ι),
    A.B.grpOver ℓ (⊤ : A.M.Sub ι) = (A.natDegreeNeEval_2 ℓ).T.o.pow ι ∧ A.B.grpOver ℓ (⊥ : A.M.Sub ι) = ⊥ ∧
    A.B.grpOver ℓ (S ⊓ SubmoduleSystem.Sub.comap (intMatrixCast A.F t) (⊥ : A.M.Sub κ)) = A.B.grpOver ℓ S ⊓ SubmoduleSystem.Sub.comap t ⊥ ∧
    (A.B.grpOver ℓ S).map t ≤ A.B.grpOver ℓ (S.map (intMatrixCast A.F t))

def PrimesMatrixCondition_11 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
      (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) (S : A.M.Sub ι),
    A.B.relGrpOver ℓ (s * t) S + A.B.relGrpOver ℓ t (S ⊓ SubmoduleSystem.Sub.comap (intMatrixCast A.F (s * t)) (⊥ : A.M.Sub μ)) =
      A.B.relGrpOver ℓ s (S.map (intMatrixCast A.F t)) + A.B.relGrpOver ℓ t S

def PrimesMatrixCondition_5 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (q : ℤ) (t : Matrix κ ι ℤ)
      (S : A.M.Sub ι),
    q ≠ 0 → A.B.relGrpOver ℓ (q • t) S =
      A.B.relGrpOver ℓ t S + ENNReal.ofReal (padicValInt ℓ q * FiniteMassSubmoduleSystem.rank (S.map (intMatrixCast A.F t)))

def PrimesMatrixCondition_8 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
      (t : Matrix κ ι ℤ)
    (s : Matrix ι κ ℤ) (S : A.M.Sub ι), s * t = 1 → A.B.relGrpOver ℓ t S = 0

def PrimesMatrixCondition_7 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t t' : Matrix κ ι ℤ)
      (S : A.M.Sub ι),
    S ≤ SubmoduleSystem.Sub.comap (intMatrixCast A.F t - intMatrixCast A.F t') (⊥ : A.M.Sub κ) → A.B.relGrpOver ℓ t S =
        A.B.relGrpOver ℓ t' S

def DegSubCondition : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) {ι : Type} [Fintype ι], A.dg.deg (⊥ : A.M.Sub ι) = 0 ∧ A.dg.deg (⊤ : A.M.Sub ι) = 0

def MatrixSubCondition_7 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (s : Matrix μ κ ℤ)
      (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι), A.B.toGaussianGeometry.IsStepGenerated S →
    addLeCard A S (s * t) + addLeCard A (S ⊓ SubmoduleSystem.Sub.comap (intMatrixCast A.F (s * t)) (⊥ : A.M.Sub μ)) t =
      addLeCard A S t + addLeCard A (S.map (intMatrixCast A.F t)) s

def MatrixSubCondition_4 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] (g : Matrix κ ι ℤ)
      (s : Matrix ι κ ℤ) (c : ℤ)
    (q : ℕ) (S : A.M.Sub ι), A.B.toGaussianGeometry.IsStepGenerated S → c ≠ 0 → s * g = c • 1 →
        (∀ k i, (g k i).natAbs ≤ q) →
    addLeCard A S g ≤ FiniteMassSubmoduleSystem.rank S * Real.log q + logRowSupportCost g

def SubMatrixCondition_2 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) {ι κ : Type} [Fintype ι] [Fintype κ] (X : A.M.Sub (ι ⊕ κ)), A.B.toGaussianGeometry.IsStepGenerated X →
    addLeCard A X (projLeftMatrix ι κ) ≤ Fintype.card (ι ⊕ κ) * Real.log 2

def SubMatrixCondition : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) {ι κ : Type} [Fintype ι] [Fintype κ] (K : A.M.Sub ι) (q : ℤ),
      A.B.toGaussianGeometry.IsStepGenerated K → q ≠ 0 →
    addLeCard A K (q • inclRightMatrix κ ι) = FiniteMassSubmoduleSystem.rank K * Real.log |(q : ℝ)|

def MatrixSubCondition_6 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) {ι κ : Type} [Fintype ι] [Fintype κ] (t t' : Matrix κ ι ℤ) (S : A.M.Sub ι),
    S ≤ SubmoduleSystem.Sub.comap (intMatrixCast A.F t - intMatrixCast A.F t') (⊥ : A.M.Sub κ) → addLeCard A S t = addLeCard A S t'

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.ElimConditionValuationCondition

end

end

section

open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.ElimConditionValuationCondition
open ArithmeticProofFramework Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace PrimesMatrixCondition_11
variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] [Fintype μ] in
theorem mulIdentity_45 (R : Type) [CommRing R] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    intMatrixCast R (s * t) = intMatrixCast R s * intMatrixCast R t :=
  Matrix.map_mul (f := Int.castRingHom R)

theorem linearMapIdentity_2 (A : SubmoduleMaskElimMaskData) (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (S ⊓ SubmoduleSystem.Sub.comap (intMatrixCast A.F (s * t)) (⊥ : A.M.Sub μ)).map (intMatrixCast A.F t) =
      S.map (intMatrixCast A.F t) ⊓ SubmoduleSystem.Sub.comap (intMatrixCast A.F s) ⊥ := by
  rw [mulIdentity_45, ← SubmoduleSystem.Sub.comapEqV, SubmoduleSystem.Sub.comapSubmoduleIdentity_2]

end PrimesMatrixCondition_11

open PrimesMatrixCondition_11 in
theorem grpOverSubmoduleSystem (grpOver : PrimesMatrixCondition_3) : PrimesMatrixCondition_11 := by
  intro A ℓ ι κ μ _ _ _ s t S
  have hXY := (grpOver A ℓ t S).2.2.2
  have hK : A.B.grpOver ℓ (S.map (intMatrixCast A.F t)) ⊓ SubmoduleSystem.Sub.comap s ⊥ ⊓ (A.B.grpOver ℓ S).map t =
      (A.B.grpOver ℓ S ⊓ SubmoduleSystem.Sub.comap (s * t) ⊥).map t := by
    rw [← SubmoduleSystem.Sub.comapEqV, SubmoduleSystem.Sub.comapSubmoduleIdentity_2, inf_right_comm, inf_eq_right.2 hXY]
  have h₁ : A.B.relGrpOver ℓ (s * t) S = A.B.relGrpOver ℓ s (S.map (intMatrixCast A.F t)) +
      (A.B.pl ℓ).T.rel ((A.B.grpOver ℓ (S.map (intMatrixCast A.F t))).map s) (((A.B.grpOver ℓ S).map t).map s) := by
    rw [NumberFieldPrimesPlaceDegData.relGrpOver, mulIdentity_45, ← SubmoduleSystem.Sub.hIdentity, ← SubmoduleSystem.Sub.hIdentity]
    exact (A.B.pl ℓ).T.rel_add (SubmoduleSystem.Sub.monoIdentity s hXY) (grpOver A ℓ s (S.map (intMatrixCast A.F t))).2.2.2
  have h₂ := (A.B.pl ℓ).T.relIdentity_8 s hXY
  rw [← (A.B.pl ℓ).T.rel_inf (_ ⊓ _), hK] at h₂
  have h₃ : A.B.relGrpOver ℓ t (S ⊓ SubmoduleSystem.Sub.comap (intMatrixCast A.F (s * t)) (⊥ : A.M.Sub μ)) =
      (A.B.pl ℓ).T.rel (A.B.grpOver ℓ (S.map (intMatrixCast A.F t)) ⊓ SubmoduleSystem.Sub.comap s ⊥)
        ((A.B.grpOver ℓ S ⊓ SubmoduleSystem.Sub.comap (s * t) ⊥).map t) := by
    rw [NumberFieldPrimesPlaceDegData.relGrpOver, linearMapIdentity_2, (grpOver A ℓ s (S.map (intMatrixCast A.F t))).2.2.1,
        (grpOver A ℓ (s * t) S).2.2.1]
  rw [h₁, h₃, add_assoc, ← h₂]
  rfl

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.ElimConditionValuationCondition

end

end

section

open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.ElimConditionValuationCondition
open ArithmeticProofFramework NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod SubmoduleSystem SubmoduleSystem.Sub

namespace PrimesMatrixCondition_5
variable (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem relEqENNReal_14 (t : Matrix κ ι ℤ) (S : A.M.Sub ι)
    (hkerImpl : A.B.grpOver ℓ (S ⊓ comap (intMatrixCast A.F t) (⊥ : A.M.Sub κ)) = A.B.grpOver ℓ S ⊓ comap t ⊥)
    {ϑ : ℝ} (h : 0 ≤ ϑ) :
    (A.natDegreeNeEval_2 ℓ).T.rel ((A.B.grpOver ℓ S).map t) ((A.natDegreeNeEval_2 ℓ).T.scale ϑ ((A.B.grpOver ℓ S).map t)) =
      ENNReal.ofReal (ϑ * FiniteMassSubmoduleSystem.rank (S.map (intMatrixCast A.F t))) := by
  have e := EvalIdentityCastNeZeroCondition.relEqENNReal_11 t (A.B.hGrpOverIdentity ℓ S).1 (hkerImpl ▸ (A.B.hGrpOverIdentity ℓ _).1) h
  rw [← hkerImpl, (A.B.hGrpOverIdentity ℓ S).2, (A.B.hGrpOverIdentity ℓ _).2, FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (intMatrixCast A.F t) S, mul_add,
    ENNReal.ofReal_add (mul_nonneg h (FiniteMassSubmoduleSystem.valueNonneg_5 _)) (mul_nonneg h (FiniteMassSubmoduleSystem.valueNonneg_5 _))] at e
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 e

end PrimesMatrixCondition_5

theorem matrixGrpOver (grpOver : PrimesMatrixCondition_3) : PrimesMatrixCondition_5 := by
  intro A ℓ ι κ _ _ q t S hq
  classical
  have e : intMatrixCast A.F (q • t) = (q : A.F) • intMatrixCast A.F t := by
    ext
    simp [intMatrixCast]
  have hC := (A.natDegreeNeEval_2 ℓ).T.map_mem_C t _ (A.B.hGrpOverIdentity ℓ S).1.1
  have e' : (A.B.grpOver ℓ S).map (q • t) = (A.natDegreeNeEval_2 ℓ).T.scale (padicValInt ℓ q) ((A.B.grpOver ℓ S).map t) := by
    rw [← A.B.normLeN ℓ _ hC q hq, Sub.hIdentity, Matrix.smul_mul, Matrix.one_mul]
  rw [NumberFieldPrimesPlaceDegData.relGrpOver, e, smulMemMapSmulEq (Int.cast_ne_zero.2 hq).isUnit,
    (A.natDegreeNeEval_2 ℓ).T.rel_add (matrixLeS q t _) (grpOver A ℓ t S).2.2.2, e',
    PrimesMatrixCondition_5.relEqENNReal_14 A ℓ t S (grpOver A ℓ t S).2.2.1 (Nat.cast_nonneg _), NumberFieldPrimesPlaceDegData.relGrpOver]

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.ElimConditionValuationCondition

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.ElimConditionValuationCondition
open ArithmeticProofFramework NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod SubmoduleSystem SubmoduleSystem.Sub

theorem castRingHomMatrix (grpOver : PrimesMatrixCondition_3) : PrimesMatrixCondition_8 := by
  intro A ℓ ι κ _ _ _ t s S h
  classical
  have hc : intMatrixCast A.F s * intMatrixCast A.F t = 1 := by
    change s.map (Int.castRingHom A.F) * t.map (Int.castRingHom A.F) = 1
    rw [← Matrix.map_mul, h]
    exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have e : 1 - intMatrixCast A.F t * intMatrixCast A.F s = intMatrixCast A.F (1 - t * s) := by
    ext i j
    simp [intMatrixCast, Matrix.mul_apply, Matrix.one_apply]
  have himgImpl : S.map (intMatrixCast A.F t) = (⊤ ⊓ S.comap (intMatrixCast A.F s)) ⊓ Sub.comap
      (intMatrixCast A.F (1 - t * s)) ⊥ := by
    rw [comapSubmoduleIdentity_13 hc, top_inf_eq, inf_comm, e]
  have hEqInProof_34 : A.B.grpOver ℓ (S.map (intMatrixCast A.F t)) ≤ (A.B.grpOver ℓ S).map t := by
    rw [himgImpl, (grpOver A ℓ (1 - t * s) _).2.2.1, A.B.grpOverIdentity, comapSubmoduleIdentity_13 h]
    exact le_inf inf_le_right (inf_le_left.trans inf_le_right)
  exact (A.natDegreeNeEval_2 ℓ).T.rel_eq_zero_of_le hEqInProof_34

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.ElimConditionValuationCondition

end

end

section

open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.ElimConditionValuationCondition
open ArithmeticProofFramework NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace PrimesMatrixCondition_7

theorem subIdentity_48 (R : Type) [CommRing R] {ι κ : Type} (t t' : Matrix κ ι ℤ) :
    intMatrixCast R (t - t') = intMatrixCast R t - intMatrixCast R t' :=
  Matrix.map_sub _ Int.cast_sub _ _

theorem grpOverLeSubmoduleSystem (grpOver : PrimesMatrixCondition_3) (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι]
    [Fintype κ]
    {t t' : Matrix κ ι ℤ} {S : A.M.Sub ι}
    (h : S ≤ SubmoduleSystem.Sub.comap (intMatrixCast A.F t - intMatrixCast A.F t') (⊥ : A.M.Sub κ)) :
    A.B.grpOver ℓ S ≤ SubmoduleSystem.Sub.comap (t - t') ⊥ := by
  rw [← subIdentity_48] at h
  have hkerImpl := (grpOver A ℓ (t - t') S).2.2.1
  rw [inf_eq_left.2 h] at hkerImpl
  rw [hkerImpl]
  exact inf_le_right

end PrimesMatrixCondition_7

theorem grpOver_4 (grpOver : PrimesMatrixCondition_3) : PrimesMatrixCondition_7 := by
  intro A ℓ ι κ _ _ t t' S h
  rw [NumberFieldPrimesPlaceDegData.relGrpOver, NumberFieldPrimesPlaceDegData.relGrpOver, MatrixDegreeCalculus.coeInjectiveImageCongrEq h,
    MatrixDegreeCalculus.coeInjectiveImageCongrEq (PrimesMatrixCondition_7.grpOverLeSubmoduleSystem grpOver A ℓ h)]

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.ElimConditionValuationCondition

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.ElimConditionValuationCondition
open ArithmeticProofFramework NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod ArithmeticProofFramework.BinaryForms

namespace DegSubCondition

variable (A : SubmoduleMaskElimMaskData)

private theorem mulEqOne_17 {ι κ : Type} [Fintype ι] [DecidableEq κ] (e : ι ≃ κ) :
    reindexMatrix A.F e * reindexMatrix A.F e.symm = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm j) (fun k _ hk => by simp [reindexMatrix, Ne.symm hk])
    (by simp)]
  simp [reindexMatrix, Matrix.one_apply, eq_comm]

theorem degIdentity_10 {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    A.dg.deg (⊥ : A.M.Sub ι) = A.dg.deg (⊥ : A.M.Sub κ) := by
  classical
  rw [← SubmoduleSystem.Sub.subEqBot_2 (reindexMatrix A.F e), A.dg.reindex e ⊥ (SubmoduleSystem.GeneratedBy.bot ι)]

theorem degIdentity_9 {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    A.dg.deg (⊤ : A.M.Sub ι) = A.dg.deg (⊤ : A.M.Sub κ) := by
  classical
  rw [← SubmoduleSystem.Sub.subEqTop_5 (mulEqOne_17 A e), A.dg.reindex e ⊤ (SubmoduleSystem.GeneratedBy.top ι)]

theorem degIdentity_12 (ι : Type) [Fintype ι] :
    A.dg.deg (⊥ : A.M.Sub (ι ⊕ Unit)) = A.dg.deg (⊥ : A.M.Sub ι) := by
  rw [← SubmoduleSystem.Sub.subEqBot_12, A.dg.directSumSubmodules _ _ (SubmoduleSystem.GeneratedBy.bot ι) (SubmoduleSystem.GeneratedBy.bot Unit)]
  have unit : A.dg.deg (⊥ : A.M.Sub Unit) = 0 := A.degEqZero
  rw [unit, add_zero]

theorem degIdentity_5 (ι : Type) [Fintype ι] :
    A.dg.deg (⊤ : A.M.Sub (ι ⊕ Unit)) = A.dg.deg (⊤ : A.M.Sub ι) := by
  rw [← SubmoduleSystem.Sub.subEqTop_11, A.dg.directSumSubmodules _ _ (SubmoduleSystem.GeneratedBy.top ι) (SubmoduleSystem.GeneratedBy.top Unit)]
  have unit : A.dg.deg (⊤ : A.M.Sub Unit) = 0 := A.degEqZero_2
  rw [unit, add_zero]

theorem degIdentity_15 (n : ℕ) :
    A.dg.deg (⊥ : A.M.Sub (Fin n)) = 0 ∧ A.dg.deg (⊤ : A.M.Sub (Fin n)) = 0 := by
  induction n with
  | zero =>
    rw [← degIdentity_12, degIdentity_10 A (Equiv.emptySum (Fin 0) Unit), ← degIdentity_5,
      degIdentity_9 A (Equiv.emptySum (Fin 0) Unit)]
    exact ⟨A.degEqZero, A.degEqZero_2⟩
  | succ n ih =>
    let e := (Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv n).symm
    rw [← degIdentity_10 A e, degIdentity_12, ← degIdentity_9 A e, degIdentity_5]
    exact ih

end DegSubCondition

theorem degIdentityEquivFin : DegSubCondition := fun A ι _ => by
  rw [DegSubCondition.degIdentity_10 A (Fintype.equivFin ι),
      DegSubCondition.degIdentity_9 A (Fintype.equivFin ι)]
  exact DegSubCondition.degIdentity_15 A _

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.ElimConditionValuationCondition

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.ElimConditionValuationCondition
open ArithmeticProofFramework NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace MatrixSubCondition_7

variable {A : SubmoduleMaskElimMaskData} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] [Fintype μ] in
theorem mulIdentity_45 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : intMatrixCast A.F (s * t) =
    intMatrixCast A.F s * intMatrixCast A.F t :=
  Matrix.map_mul (f := Int.castRingHom A.F)

theorem submoduleSystemIdentity_8 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    S ⊓ SubmoduleSystem.Sub.comap (intMatrixCast A.F (s * t)) (⊥ : A.M.Sub μ) ⊓ SubmoduleSystem.Sub.comap (intMatrixCast A.F t)
        (⊥ : A.M.Sub κ) =
      S ⊓ SubmoduleSystem.Sub.comap (intMatrixCast A.F t) (⊥ : A.M.Sub κ) := by
  rw [mulIdentity_45, ← SubmoduleSystem.Sub.comapEqV, inf_assoc, ← SubmoduleSystem.Sub.comapSubmoduleIdentity_3, inf_bot_eq]

theorem submoduleSystemEqMatrix_2 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (S ⊓ SubmoduleSystem.Sub.comap (intMatrixCast A.F (s * t)) (⊥ : A.M.Sub μ)).map (intMatrixCast A.F t) =
      S.map (intMatrixCast A.F t) ⊓ SubmoduleSystem.Sub.comap (intMatrixCast A.F s) (⊥ : A.M.Sub μ) := by
  rw [mulIdentity_45, ← SubmoduleSystem.Sub.comapEqV, SubmoduleSystem.Sub.comapSubmoduleIdentity_2]

theorem matrixIdentity_514 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    S.map (intMatrixCast A.F (s * t)) = (S.map (intMatrixCast A.F t)).map (intMatrixCast A.F s) := by
  rw [mulIdentity_45, SubmoduleSystem.Sub.hIdentity]

theorem primesENNRealIdentity_5 {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.B.primesENNReal t S ≠ ∞) :
    A.B.rankLeMinpoly t S = (A.B.primesENNReal t S).toReal := by
  rw [NumberFieldPrimesPlaceDegData.primesENNReal, ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top h), NumberFieldPrimesPlaceDegData.rankLeMinpoly]
  refine tsum_congr fun ℓ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]

theorem addEqPrimes {ι' κ' : Type} [Fintype ι'] [Fintype κ'] {S : A.M.Sub ι} {S' : A.M.Sub ι'}
    (hS : A.B.toGaussianGeometry.IsStepGenerated S) (hS' : A.B.toGaussianGeometry.IsStepGenerated S') (t : Matrix κ ι ℤ)
    (t' : Matrix κ' ι' ℤ) :
    A.B.rankLeMinpoly t S + A.B.rankLeMinpoly t' S' =
      (∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) *
          (A.B.relGrpOver ℓ t S + A.B.relGrpOver ℓ t' S')).toReal := by
  have h := A.dg.summable t S hS
  have h' := A.dg.summable t' S' hS'
  rw [primesENNRealIdentity_5 h, primesENNRealIdentity_5 h', ← ENNReal.toReal_add h h', NumberFieldPrimesPlaceDegData.primesENNReal, NumberFieldPrimesPlaceDegData.primesENNReal,
    ← ENNReal.tsum_add]
  simp only [mul_add]

theorem divisorsBound (mul : PrimesMatrixCondition_11) {S : A.M.Sub ι} (hS : A.B.toGaussianGeometry.IsStepGenerated S) (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) :
    A.B.rankLeMinpoly (s * t) S + A.B.rankLeMinpoly t (S ⊓ SubmoduleSystem.Sub.comap (intMatrixCast A.F (s * t)) (⊥ : A.M.Sub μ)) =
      A.B.rankLeMinpoly s (S.map (intMatrixCast A.F t)) + A.B.rankLeMinpoly t S := by
  have hK : A.B.toGaussianGeometry.IsStepGenerated (S ⊓ SubmoduleSystem.Sub.comap (intMatrixCast A.F (s * t)) (⊥ : A.M.Sub μ)) :=
    SubmoduleSystem.GeneratedBy.inf hS (SubmoduleSystem.GeneratedBy.comap _ (SubmoduleSystem.GeneratedBy.bot μ))
  rw [addEqPrimes hS hK, addEqPrimes (SubmoduleSystem.GeneratedBy.map _ hS) hS]
  exact congrArg (fun f : Nat.Primes → ℝ≥0∞ =>
      (∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ).toReal)
    (funext fun ℓ => mul A ℓ s t S)

end MatrixSubCondition_7

theorem divisorsBoundMatrixIdentity (mul : PrimesMatrixCondition_11) : MatrixSubCondition_7 := by
  intro A ι κ μ _ _ _ s t S hS
  have := MatrixSubCondition_7.divisorsBound mul hS s t
  simp only [addLeCard, MatrixSubCondition_7.submoduleSystemIdentity_8, MatrixSubCondition_7.submoduleSystemEqMatrix_2, MatrixSubCondition_7.matrixIdentity_514]
  linarith

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.ElimConditionValuationCondition

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.ElimConditionValuationCondition
open ArithmeticProofFramework NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

theorem unfoldTsumCongrMap : PrimesMatrixCondition_7 → MatrixSubCondition_6 := by
  intro congr A ι κ _ _ t t' S h
  have hUnfoldIdentity : A.B.rankLeMinpoly t S = A.B.rankLeMinpoly t' S := by
    unfold NumberFieldPrimesPlaceDegData.rankLeMinpoly
    exact tsum_congr fun ℓ => by rw [congr A ℓ t t' S h]
  unfold addLeCard
  rw [MatrixDegreeCalculus.ker_congr h, MatrixDegreeCalculus.coeInjectiveImageCongrEq h, hUnfoldIdentity]

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.ElimConditionValuationCondition

end
