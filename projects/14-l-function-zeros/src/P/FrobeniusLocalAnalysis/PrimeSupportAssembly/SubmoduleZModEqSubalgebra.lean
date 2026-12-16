module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.Vright
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.SubmoduleMatrixGtSpan
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.SubmoduleEqvEqZero

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ArtinLSeries

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace IsGaloisScTheory

variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B} {K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl : ℕ}

theorem submoduleZModEqSubalgebra (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl) (X : R.cardCharZero → MixedSampleSpace → expIdentity subalgebraInProof.w.D subalgebraInProof.q)
    (Xb : Fin subalgebraInProof.I → MixedSampleSpace → expIdentity subalgebraInProof.w.D R.q') (hX : R.HaveISubalgebraCondition X Xb)
    (hT : ∀ k, lamInProof subalgebraInProof.w R.sc' R.matrixInProof_11 R.B' subalgebraInProof.mvPolynomialInProof_5 (logInProof_24 subalgebraInProof.a₀ (R.S k))) (hA : IntegralIdentityLogCondition subalgebraInProof.w R.sc' subalgebraInProof.mvPolynomialInProof_5 subalgebraInProof.q) :
    R.submoduleZMod_17 X = subalgebraInProof_102 R X ⊞₂ subalgebraInProof_116 R X ∧ IsPolarToInvariants (R.submoduleZMod_17 X) ∧ 0 ≤ aevalIdentity_4 R.valuationSubringSubalgebra R.supp := by
  haveI := subalgebraInProof.neZeroInProof
  have hU : IsUniformLocal fun o k => X k o := by
    have h1 : IsUniformLocal (pairVariables (fun o k => X k o) (fun o b => Xb b o)) := hX
    exact ExportDependsOnTheory.submoduleSubmoduleHA h1
  have hN : ∀ k, IsPolarToInvariants (R.ℛ.fractionRingAlgebraMap (logInProof_24 subalgebraInProof.a₀ (R.S k)) subalgebraInProof.q (X k)) := fun k =>
    R.ℛ.topInProof_2 (X k) (hT k) hA (R.artinLSeries_28 hX k)
  have hF : ∀ k, IsFixedByStabilizer (X k) (R.ℛ.fractionRingAlgebraMap (logInProof_24 subalgebraInProof.a₀ (R.S k)) subalgebraInProof.q (X k)) := fun k =>
    R.ℛ.fix (X k) (hT k) hA (R.artinLSeries_28 hX k)
  refine ⟨?_, ?_, ?_⟩
  · exact QuantitativeNeZeroSubmoduleDepthData.spanIdentity_75 (Γ := fun _ => expIdentity subalgebraInProof.w.D subalgebraInProof.q) hU _ hN hF
  · exact SubalgebraGamPrimitiveElementData.matrixConditionSpan_4 subalgebraInProof.w _ _ fun k _ => hN k
  · refine Finset.sum_nonneg fun p _ => mul_nonneg ?_ (R.valuationSubringSubalgebra p).expNonneg
    simp only [Ext.logCard]
    exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

end IsGaloisScTheory

end ArtinLSeries
