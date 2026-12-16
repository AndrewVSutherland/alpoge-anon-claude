module
public import P.SmallPlaneModels.FunctionFieldReduction.AlgebraMapEqOne2

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction

open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial
open scoped Polynomial.Bivariate

namespace NumberFieldFinrankCondition

variable {k L cardFactorial FrameCondition : Type} [Field k] [Field L] [Algebra k L] [Field cardFactorial] [Field FrameCondition] [Algebra cardFactorial FrameCondition]
  {R : NumberFieldFinrankCondition k L cardFactorial FrameCondition}

theorem isUnitInProof_62 {a : R.valuationSubringInProof_11} (ha : R.integerInProof_4 a ≠ 0) : IsUnit a := by
  have hle : R.valuationValueGroup (algebraMap k L a) ≤ 1 := iffValuationLeOneIff.1 a.2
  have hlt : ¬ R.valuationValueGroup (algebraMap k L a) < 1 := by
    rw [← algebraMapIff_18 a.2, integerIdentity]
    exact ha
  have h1 : R.valuationValueGroup (algebraMap k L a) = 1 := le_antisymm hle (not_lt.1 hlt)
  have ha0 : (a : k) ≠ 0 := fun h => by
    rw [h, map_zero, map_zero] at h1
    exact zero_ne_one h1
  have hinv : (a : k)⁻¹ ∈ R.valuationSubringInProof_11 := by
    rw [ValuationSubring.mem_comap, iffValuationLeOneIff, map_inv₀, map_inv₀, h1, inv_one]
  exact IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ ha0))

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra F k] [Algebra K L] [Algebra F L]
  [IsScalarTower F K L] [IsScalarTower F k L]

theorem aevalEqEval_21 {P : F[X][Y]} (hP : ∀ j i, algebraMap F L ((P.coeff j).coeff i) ∈ R.W) :
    ∃ P' : R.valuationSubringInProof_11[X][Y], P'.map (mapRingHom (algebraMap R.valuationSubringInProof_11 k)) = P.map (mapRingHom (algebraMap F k)) := by
  refine mapRingHomEqA fun j i => ?_
  rw [coeff_map, coe_mapRingHom, coeff_map, ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
  exact hP j i

omit [Algebra F L] [IsScalarTower F k L] in
theorem mapRingHomEqAlgebraMap {P : F[X][Y]} {P' : R.valuationSubringInProof_11[X][Y]}
    (h : P'.map (mapRingHom (algebraMap R.valuationSubringInProof_11 k)) = P.map (mapRingHom (algebraMap F k))) (j i : ℕ) :
    ((P'.map (mapRingHom R.integerInProof_4)).coeff j).coeff i = R.cardFactorial_5 (algebraMap F k ((P.coeff j).coeff i)) := by
  have e := congrArg (fun Q : k[X][Y] => (Q.coeff j).coeff i) h
  simp only [coeff_map, coe_mapRingHom] at e
  rw [coeff_map, coe_mapRingHom, coeff_map, ← e]
  exact (integerIdentity _).symm

theorem algebraMapEqAevalAeval_3 {P : F[X][Y]} {P' : R.valuationSubringInProof_11[X][Y]}
    (h : P'.map (mapRingHom (algebraMap R.valuationSubringInProof_11 k)) = P.map (mapRingHom (algebraMap F k))) (x y : K) :
    algebraMap K L (aevalAeval x y P) = aevalAeval (algebraMap K L x) (algebraMap K L y) P' := by
  rw [algebraMapEqAevalAeval, ← aevalAevalEqAlgebraMap_2 (B := k), ← h, aevalAevalEqAlgebraMap_2]

end NumberFieldFinrankCondition

end Arithmetic.CurveReduction
