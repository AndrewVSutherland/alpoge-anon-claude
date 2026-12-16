import P.SpecialClosureComplexity.HilbertFunctionBounds.TopCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.SpecialClosureComplexity
open Matrix Complex MvPolynomial
open SubgroupZModCondition (isAlgebraicIff MvPolynomialIsHomogeneousCondition_2 Eqv)
open W (aevalIff_2 PrimeMatrixCondition IsStarProjectionCondition RankMatrixCondition PowLePowRightOneLeTwoCondition CardCondition)
open InvariantKernel (PlaceValuationIdentityCondition matrixInProof_8)
open E (snocLast CoreConditionGeneralPosition IntermediateFieldMatrixSubmoduleData IsAlgClosedCondition_2)
open AdelicGaloisAction (SubmoduleSpanCondition)
variable (S : EvenAevalIdentityValuationData)
def MatrixSubringCondition_20 : Prop := ∀ D, PlaceValuationIdentityCondition D → PureShimuraBounds.Y.matrixInProof_7 (PureShimuraBounds.Y.subringInProof_5 D) (PureShimuraBounds.Y.mvPolynomialInProof_3 1) PureShimuraBounds.Y.subringInProof_5 fun (c : ℕ) => ∀ y U (B M : ℕ), D.IntegralIdentityLogCondition U y → D.MatrixSubmoduleCondition U B → (∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U) →
  0 < M → 3 ∣ M → endInProof_3 D (D.subMembership M) U y ((B + M + 2) ^ c)
def MatrixDepGtCondition_2 : Prop := ∀ D, PlaceValuationIdentityCondition D → PureShimuraBounds.Y.matrixInProof_7 ((PureShimuraBounds.EffectiveWitnesses.IsOpenIsConnectedCondition S D).depGt (PureShimuraBounds.Y.subringInProof_5 D)) (PureShimuraBounds.Y.mvPolynomialInProof_3 1) PureShimuraBounds.Y.subringInProof_5 fun (c : ℕ) => ∀ y k η V δ (B B' N d : ℕ) i₀ i₁
  (q : Fin (D.minpolyIdentity V y + 1) → MvPolynomial (Fin ((S.C D).r 3) ⊕ Fin ((S.C D).r 3)) ℤ), (S.C D).subalgebraInProof k y → (S.C D).DerivationMvPolynomialCondition k y η →
  D.SubSubmoduleCondition V y → D.MatrixSubmoduleCondition V B' → D.Hom D δ → MvPolynomialIsHomogeneousCondition_2 N δ → endInProof_3 D (D.subMembership (3 * N ^ 2)) V y d → B' + N + d ≤ B →
  (∀ i, (q i).totalDegree ≤ B ∧ ∀ μ, |(q i).coeff μ| ≤ B) → let X : ℝ := (Module.finrank ℚ k + η + B + 2) ^ c
  ∃ P : MvPolynomial _ ℂ, P ≠ 0 ∧ (P.totalDegree : ℝ) ≤ X ∧ (∀ μ, PowLePowRightOneLeTwoCondition X (P.coeff μ)) ∧ ∀ x ∈ D.submoduleSubmodule V y,
    (S.C D).θ 3 x i₀ ≠ 0 → (S.C D).θ 3 (aevalIff_2 δ x) i₁ ≠ 0 → eval (fun i => aeval (Sum.elim (SiegelModularVarieties.F.totalDegreeEqAeval ((S.C D).θ 3) i₀ x)
      (SiegelModularVarieties.F.totalDegreeEqAeval ((S.C D).θ 3) i₁ (aevalIff_2 δ x))) (q i)) P = 0
end PureShimura.SpecialClosureComplexity
