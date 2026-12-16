import P.InvariantKernelsAndNorms.TraceFormEmbeddings.ToLinAlgEquivMulVecInjective
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.TraceFormEmbeddings.Den
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.ForallImpCoe3
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.Bc
open Matrix PureShimura.L PureShimura.GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory PureShimura.InvariantKernel PureShimura.InvariantKernel.A
open W (TrdegOverCondition_2 matrixInProof_6 aevalIff_2 IsStarProjectionCondition PrimeMatrixCondition DenMatrixCondition matrixInProof_7 SecNilIsNilpotentSecData submoduleAddSubmonoid)
section
variable {a b c N M : ℕ} {α α' : Matrix (Fin a) (Fin b) ℚ} {β : Matrix (Fin b) (Fin c) ℚ}
end
variable {D₀ D : Dt} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {N X : ℕ}
theorem matrixEqPow_8 (s₀ : IsStarProjectionCondition D₀) {s : FlipCondition D₀.n ℚ} (h : ∀ ω ∈ TrdegOverCondition_2 D₀, ω * s = s * ω) : PureShimuraBounds.SizeBounds.matrixInProof_7 ((PureShimuraBounds.SizeBounds.subringInProof_5 D₀).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 s)) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 3) PureShimuraBounds.SizeBounds.subringInProof_5 fun (c : ℕ) => ∀ D ι N X, PrimeMatrixCondition D₀ D ι N X →
    ∃ t, t * ι = ι * s ∧ (∀ ω ∈ TrdegOverCondition_2 D, ω * t = t * ω) ∧ DenMatrixCondition ((N + 2) ^ c) t := .up (.langSilvermanConjectureArithmetic (ext s₀ h) fun R b z => PureShimuraBounds.W.idealMvPowerSeries.baseCondition b s₀ (PureShimuraBounds.SizeBounds.submoduleIff_6.1 z.1).2.1 h (PureShimuraBounds.SizeBounds.OptMemAlgebraicClosureIffTheory.den b z.2))
theorem memDetGcongr : MvPolynomialTopCondition_92 := fun _ => ⟨6, fun D X _ _ k B α y T a h => by
  have i := memDet a k h
  have l : T * (X * B) ^ 2 * B ≤ (X + B + T + 2) ^ 6 := by
    rw [show ∀ S : ℕ, S ^ 6 = S * (S * S) ^ 2 * S from fun S => by ring]
    gcongr <;> omega
  have constantZeroImpl : 0 < B := h.elim fun _ k => k.1.trans_le k.2.1
  refine ⟨⟨⟨(isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ (secEqProd a).e), (secEqProd a).h⟩, a.2.2.2⟩, subsemiringDep_3 a, impDenIdentity i ?_,
    fun t => mulLeMulOfNonnegRightCastLe (aevalIff_32 a i t) ((Nat.le_mul_of_pos_right _ constantZeroImpl).trans l), fun t => impGcongrSubset (aevalIff_21 a h i t) l,
    fun e j => ⟨fun t => by simpa using aevalIff_32 a j t, fun t => by simpa [e] using aevalIff_21 a h j t⟩⟩
  exact (Nat.mul_le_mul (by omega) (by omega)).trans ((pow_two (X + B + 2)).ge.trans (Nat.pow_le_pow_right (by omega) (by omega)))⟩
end PureShimura.FixedLocusForms.Bc
