import P.PadicFrobeniusMethod.WeightSupportedMatrices.SubalgebraDerivationCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius
open Matrix
open Lie (IsUnitCondition)
def SubalgebraStdCondition : Prop := ∀ n l (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l), ChevalleyGroups.Std H → PureShimuraBounds.Y.matrixInProof_7 ((PureShimuraBounds.Y.subringInProof_5 n).depGt ((PureShimuraBounds.Y.subringInProof_5 l).depGt (PureShimuraBounds.Y.subringInProof_5 H))) (PureShimuraBounds.Y.mvPolynomialInProof_3 1) PureShimuraBounds.Y.subringInProof_5 fun (N : ℕ) => 0 < N ∧ (∀ g : FlipCondition n ℂ, IsUnitCondition H.L g → g ^ N ∈ ChevalleyGroups.G H ⊤ ⊤ ∧
  ∀ k ∈ ChevalleyGroups.G H ⊤ (⊤ : Subring ℂ), g * k * g⁻¹ ∈ ChevalleyGroups.G H ⊤ ⊤) ∧
  ∃ cl : FlipCondition n ℂ → Fin N, ∀ g g', IsUnitCondition H.L g → IsUnitCondition H.L g' → cl g = cl g' → g * g'⁻¹ ∈ ChevalleyGroups.G H ⊤ ⊤
def DetMatrixCondition_3 : Prop := ∀ n (L : LieLattice n), (isKillingDistinct L ℚ).det ≠ 0 → PureShimuraBounds.Y.matrixInProof_7 ((PureShimuraBounds.Y.subringInProof_5 n).depGt (PureShimuraBounds.Y.subringInProof_5 L)) (PureShimuraBounds.Y.mvPolynomialInProof_3 1) PureShimuraBounds.Y.subringInProof_5 fun (c : ℕ) => 0 < c ∧ ∀ (K : Type) [Field K] [CharZero K] (h : MatrixMvPolynomialCondition n K) (z : K),
  z ≠ 0 → (∃ s : Finset ℤ, Polynomial.aeval (ad L K h) (∏ i ∈ s, (Polynomial.X - Polynomial.C i : Polynomial ℤ)) = 0) →
  ∃ τ ∈ Submonoid.closure {u | ∃ x, IsNilpotent (ad L K x) ∧ u = IsNilpotent.exp (ad L K x)},
    ∀ (x : MatrixMvPolynomialCondition n K) (i : ℤ), ad L K h *ᵥ x = (i : K) • x → τ *ᵥ x = z ^ (c * i) • x
end PureShimura.PadicFrobenius
