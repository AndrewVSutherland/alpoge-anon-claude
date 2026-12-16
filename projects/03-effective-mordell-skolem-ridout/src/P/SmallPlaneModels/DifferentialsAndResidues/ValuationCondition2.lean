module
public import P.SmallPlaneModels.DifferentialsAndResidues.ValuationCondition
public import P.SmallPlaneModels.ChartEquations.ValuationIdentityEqZero
public import P.SmallPlaneModels.DifferentialsAndResidues.WithZeroBound

@[expose] public section

noncomputable section
namespace Arithmetic.CurveReduction
open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial TruncatedWittVectorCarrier
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (TruncatedWittVectorCarrier p k) A] [CharP K p] [IsAlgClosed k] [submoduleInProof_4 k K]

namespace MonicMonicAevalEqZeroAevalAevalData
variable {M : RedCoordAlgebraMapRedData p k K A} {E : α → A} {c : MonicMonicAevalEqZeroAevalAevalData M E} {P : valuationSubringInProof k K}

theorem valueEqZero_476 (c : MonicMonicAevalEqZeroAevalAevalData M E) : ∃ φ : M.Lift, φ.logHeightLeFinrank_3 c.x = 0 :=
  M.valueEqZero_203 (d := derivationRatFunc k (M.red c.x)) (by rw [oneIdentity_3 c.mvPolynomialInProof_17]; exact one_ne_zero)

theorem ValuationCondition.existsLift_3 (h : c.ValuationCondition P) : ∃ φ : M.Lift, M.RelIndexCondition E P φ := by
  obtain ⟨φ, hφ⟩ := c.valueEqZero_476
  exact ⟨φ, h.countSizeCoeff (by rw [hφ, map_zero]; exact zero_le)⟩

omit [CharP K p] in
theorem ValuationCondition.redEqZero_2 (h : c.ValuationCondition P) : supportValuationSubring k (M.red c.x) P = 0 := by
  rw [supportValuationSubringEq c.mvPolynomialInProof_17]
  exact MvPolynomialSubtypeCondition.valuationIdentityEqZero_3 h (c.monic.map _) c.aevalAevalEqZero c.intermediateFieldEqTop

omit [CharP K p] in
theorem ValuationCondition.redEqWithZero (hx : CoeffSubfieldCondition k M.algebraMapIdentity) (h : c.ValuationCondition P) :
    P.1 (derivationRatFunc k M.algebraMapIdentity (M.red c.x)) = WithZero.exp (supportValuationSubring k M.algebraMapIdentity P) := by
  have hf : derivationRatFunc k M.algebraMapIdentity (M.red c.x) ≠ 0 := (iffMulIdentityOneIdentity hx).1 c.mvPolynomialInProof_17
  have h1 := DFunLike.congr_fun (addIdentity_43 hx c.mvPolynomialInProof_17) P
  rw [Finsupp.add_apply, valuationIdentityIdentity_3, h.redEqZero_2] at h1
  rw [valuationSubringInProof.subtypeIdentity P hf]
  congr 1
  omega

theorem ValuationCondition.aevalAevalCoord (hx : CoeffSubfieldCondition k M.algebraMapIdentity) (h : c.ValuationCondition P) : M.SubalgebraRedCondition E P :=
  ⟨c.x, h.singleMemAntidiagonalTupleMem, h.redEqWithZero hx⟩

omit [CharP K p] [IsAlgClosed k] [submoduleInProof_4 k K] in
theorem valuationCondition_57 (hx : P.1 (M.red c.x) ≤ 1) {U : k[X][Y]} {n : K}
    (h : aevalAeval (M.red c.x) (M.red c.y) (derivative (natDegreeMapLeArithmetic c.G) * U) = n) (hn : P.1 n = 1) :
    c.ValuationCondition P := by
  have hy := oneBound_18 P (c.monic.map _) c.aevalAevalEqZero hx
  have hD := aevalAevalLeOne P hx hy (derivative (natDegreeMapLeArithmetic c.G))
  have hU := aevalAevalLeOne P hx hy U
  have hle : P.1 n ≤ P.1 (aevalAeval (M.red c.x) (M.red c.y) (derivative (natDegreeMapLeArithmetic c.G))) := by
    rw [← h, map_mul, map_mul]
    exact mul_le_of_le_one_right' hU
  unfold ValuationCondition MvPolynomialSubtypeCondition
  rw [hn] at hle
  exact ⟨hx, le_antisymm hD hle⟩

end MonicMonicAevalEqZeroAevalAevalData
end Arithmetic.CurveReduction
