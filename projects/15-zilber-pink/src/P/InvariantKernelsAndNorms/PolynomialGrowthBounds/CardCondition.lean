import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.SpanIsWeightedHomogeneous
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.ExLeTrans

set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.Ab.H
export PureShimura.AevalIdentityDenseConditionCondition (PowLePowRightOneLeTwoCondition CardCondition RangeFinrankCondition SubmoduleMvPolynomialCondition subringInProof_5 MvPolynomialCardCondition CardConditionSpanBoundCondition CastTraceCondition ContainsSpecialLinearCardCondition_2 PosDefSubmoduleCondition BtImpl ModelEmbZetaZetaData MvPolynomialMemEvalIsPrimeData IntermediateFieldAevalIffCondition IsHomogeneousAdjoinCondition SubmonoidEndIntermediateField ContainsSpecialLinearSubmonoidEnd FamImpl NumberFieldGeneralPositionCondition DetSubmonoidEndCondition AddSubgroupFamCondition AddSubgroupLinearIndependent)
open Matrix Complex PureShimura.L PureShimura.InvariantKernel PureShimura.AutomorphicForms.P PureShimura.FixedLocusForms.Bc
open W (TrdegOverCondition_2 matrixInProof_6 aevalIff_2 IsStarProjectionCondition PrimeMatrixCondition DenMatrixCondition matrixInProof_7 SecNilIsNilpotentSecData submoduleAddSubmonoid subgroupRingAut subgroupInProof_4 CardCondition PowLePowRightOneLeTwoCondition)
open AutomorphicForms (adjoinEqA)
open SiegelModularVarieties (Pt matrixSymplecticGroup PrimesPminLogPminData)
open NormedSpace (exp)
section
variable {κ κ' : Type} {β β' : ℝ} {x : κ → ℂ} {x' : κ' → ℂ}
theorem cardCondition_8 (h : CardCondition β x) (k : ℕ) (l : k * β ≤ β') (n : x' ≠ 0) (e : ∀ i, ∃ j, x' i = x j ^ k) : CardCondition β' x' :=
  let ⟨s, s0, a⟩ := h.2
  ⟨n, s ^ k, pow_ne_zero _ s0, fun i => (e i).elim fun j q => by rw [q, ← mul_pow]; exact AevalIdentityDenseConditionCondition.P.mono (AevalIdentityDenseConditionCondition.P.pow (a j) k) l⟩
theorem cardCondition_5 (h : CardCondition β x) (l : β ≤ β') {x' : κ → ℂ} {c c' : ℂ} (c0 : c ≠ 0) (c1 : c' ≠ 0) (e : ∀ i, c * x i = c' * x' i) : CardCondition β' x' :=
  let ⟨s, s0, a⟩ := h.2
  ⟨fun z => h.1 (funext fun i => (mul_eq_zero.1 ((e i).trans (by simp [z]))).resolve_left c0), s / c * c',
    mul_ne_zero (div_ne_zero s0 c0) c1, fun i => by rw [mul_assoc, ← e, ← mul_assoc, div_mul_cancel₀ _ c0]; exact AevalIdentityDenseConditionCondition.P.mono (a i) l⟩
end
variable {D H : Dt} {l l' : FlipCondition D.n ℚ} {y z : MatrixMvPolynomialCondition D.n ℝ} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {γ : memPts D.n}
  {t : FlipCondition D.n ℚ} {B B' : ℕ}

end PureShimura.FixedLocusForms.Ab.H
