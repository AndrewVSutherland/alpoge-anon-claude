import P.LocalDegreesAtPrimes.ImageDefectSums.PrimesStepCondition
import P.LocalDegreesAtPrimes.ImageDefectBasics.RangeMatrixCondition
import P.LocalDegreesAtPrimes.ImageDefectBasics.SubDegCondition
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SupportMonomialEq
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.ExistsIdealMvPolynomial

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace InjectiveSupportMonomialCondition

theorem detEqOne_9 (N : ℤ) : (PrimesMassTheory.existsIdealMvPolynomial N).det = 1 := by
  simp [PrimesMassTheory.existsIdealMvPolynomial, Matrix.det_fin_two_of]

theorem hBoundInProof_2 {N : ℤ} {H : ℕ} (hN : |N| ≤ H) (hH : 1 ≤ H) :
    maxEntryNatAbs (PrimesMassTheory.existsIdealMvPolynomial N) ≤ H := by
  unfold maxEntryNatAbs
  refine Finset.sup_le fun p _ => ?_
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [PrimesMassTheory.existsIdealMvPolynomial]
  all_goals first | exact hH | (rw [Int.abs_eq_natAbs] at hN; exact_mod_cast hN)

theorem pairwiseNeMul {F : Type} [Field F] [CharZero F] {k : ℕ} {N : Fin k → ℤ}
    (hN : Function.Injective N) :
    Pairwise fun v w => intMatrixCast F (PrimesMassTheory.existsIdealMvPolynomial (N v)) 0 0 * intMatrixCast F
        (PrimesMassTheory.existsIdealMvPolynomial (N w)) 0 1 ≠
      intMatrixCast F (PrimesMassTheory.existsIdealMvPolynomial (N v)) 0 1 * intMatrixCast F (PrimesMassTheory.existsIdealMvPolynomial (N w)) 0 0 := by
  intro v w hvw h
  simp [PrimesMassTheory.existsIdealMvPolynomial, intMatrixCast] at h
  exact hvw (hN h).symm

end InjectiveSupportMonomialCondition

open InjectiveSupportMonomialCondition in
theorem detCastDet : InjectiveSupportMonomialCondition := by
  intro A k R H N z hN hle hH hz
  exact ⟨{ E := { g := fun v => intMatrixCast A.F (PrimesMassTheory.existsIdealMvPolynomial (N v))
                  det := fun v => by rw [← Int.cast_det, detEqOne_9, Int.cast_one]; exact one_ne_zero
                  pairwise_point_ne := pairwiseNeMul hN
                  z := z
                  R := fun _ => R
                  int := fun v => (hz v).2
                  existsIsUnitFactorial := fun v => PrimesMassTheory.existsIdealMvPolynomial (N v)
                  cast := fun _ => rfl
                  one := fun v => detEqOne_9 (N v)
                  fin := fun v => (hz v).1
                  H := H
                  bound := fun v => hBoundInProof_2 (hle v) hH }
           existsIsUnitFactorial := fun _ => rfl
           lab := fun _ => rfl
           range := fun _ => rfl
           diteEqLeftConstEq := rfl
           inj := hN
           le := hle }⟩

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates

end

end

section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod ArithmeticProofFramework.BinaryForms

namespace RangeMatrixCondition

theorem iocIffSub {R j : ℕ} {a : ℝ} : a ∈ Set.Ioc ((R : ℝ) - j - 1) (R - j) ↔ ⌈a⌉ =
    (R : ℤ) - j := by
  rw [Int.ceil_eq_iff, Set.mem_Ioc]
  push_cast
  rfl

theorem stepEqRange_2 (A : SubmoduleMaskElimMaskData) {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k) {p : A.F × A.F} (hp : E.subalgebraMvPolynomial p) (a : ℝ) :
    A.asIdealEqP ((E.ringHomBound p).step a) = ∑ j ∈ Finset.range (2 * E.sumR),
      (Set.Ioc ((E.sumR : ℝ) - j - 1) (E.sumR - j)).indicator
        (fun _ => A.asIdealEqP ((E.sections (j + 1)).map (monomialRow p (j + 1)))) a := by
  rw [E.stepEqComapDistinct hp]
  simp only [Set.indicator_apply, iocIffSub]
  have hidx : E.sectionCoeffCountAt a = ((E.sumR : ℤ) - ⌈a⌉ + 1).toNat := rfl
  generalize E.sectionCoeffCountAt a = e at hidx ⊢
  by_cases h1 : (E.sumR : ℤ) < ⌈a⌉
  · obtain rfl : e = 0 := by omega
    rw [Finset.sum_eq_zero fun j _ => ite_eq_right (by omega), SubmoduleSystem.Sub.sIdentity_2 (E.sections 0) ⊥,
        SubmoduleSystem.Sub.subEqBot_2,
      A.degEqZero]
  by_cases h2 : ⌈a⌉ ≤ -(E.sumR : ℤ)
  · rw [Finset.sum_eq_zero fun j hj => ite_eq_right (by simp at hj; omega),
        E.topIdentity_12 hp (by omega), A.degEqZero_2]
  · obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
    rw [Finset.sum_eq_single_of_mem j (by simp; omega) fun i _ hi => ite_eq_right (by omega),
        ite_eq_left (by omega)]

end RangeMatrixCondition

open RangeMatrixCondition in
theorem integralFinsetSumIntegrable : RangeMatrixCondition := by
  intro A k E p hp
  rw [SubmoduleMaskElimMaskData.D, funext (stepEqRange_2 A E hp), integral_finsetSum _ fun j _ =>
    (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const measure_Ioc_lt_top.ne)]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ => ?_)
  rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc, smul_eq_mul]
  norm_num

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory
open ArithmeticProofFramework Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

theorem submoduleSystemSub_10 : SubDegCondition_2 := by
  intro A S
  rw [SubmoduleSystem.Sub.sIdentity_2 S ⊥]
  have hsum : A.dg.deg (⊥ : A.M.Sub (Unit ⊕ Fin 0)) =
      A.dg.deg (⊥ : A.M.Sub Unit) + A.dg.deg (⊥ : A.M.Sub (Fin 0)) := by
    rw [← A.dg.directSumSubmodules ⊥ ⊥ (SubmoduleSystem.GeneratedBy.bot _) (SubmoduleSystem.GeneratedBy.bot _), SubmoduleSystem.Sub.subEqBot_12]
  have permInProof_11 : A.dg.deg (⊥ : A.M.Sub (Unit ⊕ Fin 0)) = A.dg.deg (⊥ : A.M.Sub Unit) := by
    rw [← A.dg.reindex (Equiv.sumEmpty Unit (Fin 0)).symm ⊥ (SubmoduleSystem.GeneratedBy.bot _), SubmoduleSystem.Sub.subEqBot_2]
  linarith

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory
open ArithmeticProofFramework NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod ArithmeticProofFramework.BinaryForms Polynomial

namespace DegLogCondition

variable {K : Type} [Field K]

def toFunTail (e : ℕ) : Fin (e + 1) ≃ Unit ⊕ Fin e where
  toFun i := Fin.cases (Sum.inl ()) Sum.inr i
  invFun := Sum.elim (fun _ => 0) Fin.succ
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv x := by rcases x with _ | j <;> simp

theorem matrixEqOne_82 (e : ℕ) : reindexMatrix K (toFunTail e).symm * reindexMatrix K
    (toFunTail e) = 1 := by
  ext i j
  simp [Matrix.mul_apply, reindexMatrix, Matrix.one_apply, eq_comm]

theorem matrixEqOne_41 (e : ℕ) : reindexMatrix K (toFunTail e) * reindexMatrix K
    (toFunTail e).symm = 1 := by
  ext i j
  simp [Matrix.mul_apply, reindexMatrix, Matrix.one_apply, eq_comm]

theorem matrixEqSupportMonomial_3 (e : ℕ) :
    intMatrixCast K (projLeftMatrix Unit (Fin e)) * reindexMatrix K (toFunTail e) = monomialRow ((0 : K), 1) (e + 1) := by
  ext u i
  cases i using Fin.cases <;> simp [Matrix.mul_apply, projLeftMatrix, reindexMatrix, toFunTail, monomialRow, intMatrixCast]

theorem matrixEqSupportMonomial (e : ℕ) :
    reindexMatrix K (toFunTail e).symm * intMatrixCast K (inclRightMatrix Unit (Fin e)) = linearMulMatrix (1 : K) 0 e := by
  ext i j
  simp [Matrix.mul_apply, inclRightMatrix, reindexMatrix, toFunTail, linearMulMatrix, intMatrixCast, Fin.ext_iff, eq_comm]
  split_ifs <;> simp_all

theorem matrixEqCoeff_4 (a : K) (n : ℕ) (i j : Fin n) :
    symPowMatrix (matrixInProof_261 a) n i j = ((X + C a) ^ (j : ℕ)).coeff i := by
  simp [symPowMatrix, rowPolynomial, matrixInProof_261]

theorem matrixEqOne_56 (a : K) (n : ℕ) :
    symPowMatrix (matrixInProof_261 a) n * symPowMatrix (matrixInProof_261 (-a)) n = 1 := by
  rw [← matrixIdentity_16, ← matrixEqOne_3 n]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixInProof_261]

theorem matrixEqOne_77 (a : K) (n : ℕ) :
    symPowMatrix (matrixInProof_261 (-a)) n * symPowMatrix (matrixInProof_261 a) n = 1 := by
  simpa using matrixEqOne_56 (-a) n

theorem addIdentity_104 (a : K) (e : ℕ) :
    symPowMatrix (matrixInProof_261 a) (e + 1) * linearMulMatrix (1 : K) 0 e = linearMulMatrix 1 a e * symPowMatrix (matrixInProof_261 a) e := by
  ext i j
  have hdegImpl : ((X + C a) ^ (j : ℕ)).natDegree < e := by
    rw [natDegree_pow, natDegree_X_add_C]
    simp
  have lhs : (symPowMatrix (matrixInProof_261 a) (e + 1) * linearMulMatrix (1 : K) 0 e) i j =
      ((X + C a) ^ ((j : ℕ) + 1)).coeff i := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j.succ]
    · simp [matrixEqCoeff_4, linearMulMatrix]
    · intro k _ hk
      have : (k : ℕ) ≠ j + 1 := fun h => hk (Fin.ext (by simpa using h))
      simp [linearMulMatrix, this]
    · simp
  rw [lhs, pow_succ', Matrix.mul_apply]
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' ((X + C a) ^ (j : ℕ)) hdegImpl, Finset.mul_sum,
                finsetSum_coeff]
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [matrixEqCoeff_4, matrixIdentity_30, polyMulMatrix, mul_left_comm, coeff_C_mul, mul_comm]
  simp

end DegLogCondition

open DegLogCondition

theorem matrixFinCases : DegLogCondition := by
  intro A k E s hs e
  have hσ : ∀ n, mvPolynomialFractionRing (symPowMatrix (matrixInProof_261 s) n) = symPowMatrix (matrixInProof_261 (s : A.F)) n := by
    intro n
    rw [mvPolynomialFractionRing, matrixIdentity_35]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matrixInProof_261]
  have hSubmoduleSystemIdentity_6 : ∀ n, A.B.toGaussianGeometry.IsStepGenerated (E.sections n) :=
      fun n => (E.submoduleSystem_2 (fun v => (E.fin v).2) n n).2
  have hAddEqSubmoduleSystem : A.B.toGaussianGeometry.IsStepGenerated (subInProof_80 E s (e + 1)) := SubmoduleSystem.GeneratedBy.map _ (hSubmoduleSystemIdentity_6 _)
  have hMatrixIdentity_99 : A.B.toGaussianGeometry.IsStepGenerated ((subInProof_80 E s (e + 1)).map (reindexMatrix A.F (toFunTail e))) :=
    SubmoduleSystem.GeneratedBy.map _ hAddEqSubmoduleSystem
  have hCutEqMin := A.dg.cut _ hMatrixIdentity_99
  have hreImpl := A.dg.reindex (toFunTail e) _ hAddEqSubmoduleSystem
  have hUnfoldIdentity : 0 ≤ A.B.rankLeMinpoly (projLeftMatrix Unit (Fin e))
      ((subInProof_80 E s (e + 1)).map (reindexMatrix A.F (toFunTail e))) :=
    tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have himageInProof : ((subInProof_80 E s (e + 1)).map (reindexMatrix A.F (toFunTail e))).map
      (intMatrixCast A.F (projLeftMatrix Unit (Fin e))) =
      (E.sections (e + 1)).map (monomialRow ((s : A.F), 1) (e + 1)) := by
    rw [subInProof_80, hσ, SubmoduleSystem.Sub.hIdentity, SubmoduleSystem.Sub.hIdentity, matrixEqSupportMonomial_3, matrixIdentity_38]
    simp [matrixInProof_261]
  have hoff : E.subalgebraMvPolynomial (-(s : A.F), -1) := by
    refine ⟨fun h => by simpa using congrArg Prod.snd h, fun v => ?_⟩
    have h := hs.2 v
    simp only [BinaryForms.Data.natDegreeNeEval] at h ⊢
    intro h'
    exact h (by linear_combination -h')
  have hflatImpl : ((subInProof_80 E s (e + 1)).map (reindexMatrix A.F (toFunTail e))).comap
      (intMatrixCast A.F (inclRightMatrix Unit (Fin e))) =
      subInProof_80 E s e := by
    rw [SubmoduleSystem.Sub.comapSubmoduleIdentity (matrixEqOne_41 e) (matrixEqOne_82 e), SubmoduleSystem.Sub.comapEqV,
      matrixEqSupportMonomial, subInProof_80, subInProof_80, hσ, hσ,
      SubmoduleSystem.Sub.comapSubmoduleIdentity (matrixEqOne_56 _ _) (matrixEqOne_77 _ _),
      SubmoduleSystem.Sub.comapSubmoduleIdentity (matrixEqOne_56 _ _) (matrixEqOne_77 _ _),
      SubmoduleSystem.Sub.comapEqV, addIdentity_104, ← SubmoduleSystem.Sub.comapEqV, BinaryForms.Data.comapSubmoduleIdentity_5 _ hoff]
  have hcard : ((Fintype.card (Unit ⊕ Fin e) : ℕ) : ℝ) = e + 1 := by simp [add_comm]
  rw [hreImpl, himageInProof, hflatImpl, hcard] at hCutEqMin
  unfold SubmoduleMaskElimMaskData.asIdealEqP
  linarith

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory
open ArithmeticProofFramework NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod ArithmeticProofFramework.BinaryForms

namespace SubDegCondition_3

variable {F : Type} [Field F] [NumberField F]

theorem mulEqOne_77 {R : Type} [CommRing R] (s : R) : matrixInProof_261 s * matrixInProof_261 (-s) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixInProof_261, Matrix.mul_apply, Fin.sum_univ_two]

theorem injectiveMulVec_8 {R : Type} [CommRing R] (s : R) (e : ℕ) :
    Function.Injective (symPowMatrix (matrixInProof_261 s) e).mulVec := by
  have h : symPowMatrix (matrixInProof_261 (-s)) e * symPowMatrix (matrixInProof_261 s) e = 1 := by
    rw [← matrixIdentity_16, mulEqOne_77, matrixEqOne_3]
  intro v w hvw
  have := congrArg (symPowMatrix (matrixInProof_261 (-s)) e).mulVec hvw
  simpa only [Matrix.mulVec_mulVec, h, Matrix.one_mulVec] using this

theorem houseBound_32 (s : 𝓞 F) (p n q : ℕ) :
    house (((s ^ p * (n : 𝓞 F) * 1 ^ q : 𝓞 F)) : F) ≤ n * house (s : F) ^ p := by
  have : ((s ^ p * (n : 𝓞 F) * 1 ^ q : 𝓞 F) : F) = (n : F) * (s : F) ^ p := by
    push_cast
    ring
  rw [this, house_nat_mul]
  gcongr
  exact (house_pow _ _).le

theorem logBound_357 (s : 𝓞 F) (e : ℕ) (k i : Fin e) :
    varLocalHeight (symPowMatrix (matrixInProof_261 s) e k i) ≤ e * (Real.log 2 + varLocalHeight s) := by
  set m : ℝ := max 1 (house (s : F)) with hm
  have hm1 : 1 ≤ m := le_max_left _ _
  have hNormLeX : symPowMatrix (matrixInProof_261 s) e k i =
      s ^ ((i : ℕ) - k) * ((i : ℕ).choose k : 𝓞 F) * 1 ^ (e - 1 - i) :=
    FromColsSubTheory.matrixEqPow_7 s 1 k i
  have hch : ((i : ℕ).choose k : ℝ) ≤ 2 ^ e := by
    have h1 := Nat.choose_le_two_pow (i : ℕ) k
    have h2 : 2 ^ (i : ℕ) ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) i.2.le
    exact_mod_cast h1.trans h2
  have hpowImpl : house (s : F) ^ ((i : ℕ) - k) ≤ m ^ e :=
    (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ hm1 (by omega))
  have hB : 1 ≤ 2 ^ e * m ^ e := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (one_le_pow₀ hm1)
  have hle : max 1 (house ((symPowMatrix (matrixInProof_261 s) e k i : 𝓞 F) : F)) ≤ 2 ^ e * m ^ e := by
    refine max_le hB ?_
    rw [hNormLeX]
    refine (houseBound_32 s _ _ _).trans ?_
    exact mul_le_mul hch hpowImpl (pow_nonneg (house_nonneg _) _) (by positivity)
  have differentiableOnEqExp := Real.log_le_log (by positivity) hle
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at differentiableOnEqExp
  unfold varLocalHeight
  rw [← hm]
  linarith

end SubDegCondition_3

theorem logLogBound : SubDegCondition_3 := by
  intro A s e S hS
  have h := A.dg.matrixSub_7 (symPowMatrix (matrixInProof_261 s) e) S (e * (Real.log 2 + varLocalHeight s)) hS
    (SubDegCondition_3.injectiveMulVec_8 s e) (SubDegCondition_3.logBound_357 s e)
  rwa [Fintype.card_fin] at h

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory
open ArithmeticProofFramework Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace MatrixSubCondition_5

theorem matrixIdentity_379 (K : Type) [Field K] (ι κ : Type) [DecidableEq ι] :
    intMatrixCast K (projLeftMatrix ι κ) = Matrix.fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K) := by
  ext i (j | j) <;> simp [projLeftMatrix, Matrix.one_apply, eq_comm]

theorem logBound_161 (m : ℕ) : m * Real.log 2 ≤ lamBinEntropy m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [lamBinEntropy]
  · refine mul_le_mul_of_nonneg_left (Real.log_le_log two_pos ?_) (Nat.cast_nonneg m)
    have : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
    linarith

end MatrixSubCondition_5

open MatrixSubCondition_5 in
theorem submoduleSystemInf_2 : MatrixSubCondition_5 := by
  intro A ι κ _ _ _ _ t Λ hΛ
  set X := RedDisjointEmptyLeftTheory.evalDistinctEqComapSubmodule (intMatrixCast A.F t) Λ
  have hX : A.B.toGaussianGeometry.IsStepGenerated X :=
    SubmoduleSystem.GeneratedBy.inf (SubmoduleSystem.GeneratedBy.directSumSubmodules (SubmoduleSystem.GeneratedBy.top ι) hΛ) (SubmoduleSystem.GeneratedBy.comap _ (SubmoduleSystem.GeneratedBy.bot κ))
  have cut := A.dg.cut X hX
  have hmapImpl : X.map (intMatrixCast A.F (projLeftMatrix ι κ)) = Λ.comap (intMatrixCast A.F t) := by
    rw [matrixIdentity_379]; exact RedDisjointEmptyLeftTheory.fromColsEqComapSubmodule _ _
  have hbot : A.dg.deg (X.comap (intMatrixCast A.F (inclRightMatrix ι κ)) : A.M.Sub κ) ≤ 0 :=
    A.dg.nonpos _ (SubmoduleSystem.GeneratedBy.comap _ hX)
  have hUnfoldIdentity : 0 ≤ A.B.rankLeMinpoly (projLeftMatrix ι κ) X :=
    tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
        ENNReal.toReal_nonneg
  have hmgImpl := logBound_161 (Fintype.card ι + Fintype.card κ)
  rw [hmapImpl, Fintype.card_sum] at cut
  push_cast at hmgImpl cut
  linarith

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory

end

end
