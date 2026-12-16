import P.PadicFrobeniusMethod.LocalFrobeniusData.RelativeInequalityAt
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.SubringIsAdicComplete
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius
open Matrix Dt
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction SingleSubmoduleSpanCoprimeData)
open Lie (IsUnitCondition)
section
variable (p : ℕ) {n l m : ℕ} (H : SingleSubmoduleSpanCoprimeData n l) (μ : Fin l → ℤ) (Λ : ChevalleyGroups.LtImpl l) {A R : Type} [CommRing A] [CommRing R]
variable (a : HasDerivAtCondition n m R)
end
def SubalgebraPrimeCondition (naturalInProof_36 : ℕ) (Sₜ : PureShimuraBounds.Y.EncArrTopEncData) (Q : ∀ (_ : ℕ) {n l : ℕ}, SingleSubmoduleSpanCoprimeData n l → (Fin l → ℤ) → ChevalleyGroups.LtImpl l → ℕ → Prop) : Prop :=
  ChevalleyGroups.StdMatrixCondition (naturalInProof_36 := naturalInProof_36) (Sₜ := Sₜ) fun H c Λ => ∀ (p : ℕ) μ, p.Prime → c < p → (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → Q p H μ Λ c
theorem SubalgebraPrimeCondition.up {exponentiationInProof_2 naturalInProof_36 localPriority : ℕ} {Sₜ exponentiationInProof_3 : PureShimuraBounds.Y.EncArrTopEncData} {Q} (hEqInProof_47 : SubalgebraPrimeCondition (naturalInProof_36 := exponentiationInProof_2) (Sₜ := exponentiationInProof_3) Q) [hRelativeInequalityAtIdentity : PureShimuraBounds.Y.Bd Sₜ exponentiationInProof_3 localPriority]
    [PureShimuraBounds.Y.Le (Nat.add exponentiationInProof_2 localPriority) naturalInProof_36] : SubalgebraPrimeCondition (naturalInProof_36 := naturalInProof_36) (Sₜ := Sₜ) Q := PureShimura.ChevalleyGroups.StdMatrixCondition.up hEqInProof_47
section
variable {p : ℕ} (e : Loc p)
end
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] (e : padicAlgCl D C p)
variable {e}
variable (e)
def SubgroupTopCondition (naturalInProof_36 : ℕ) (Sₜ : PureShimuraBounds.Y.EncArrTopEncData) (Q : ∀ {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime], padicAlgCl D C p → ℕ → Prop) : Prop :=
  ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) (g : subgroupInProof_12 D C), Top.CastAddCondition D → PureShimuraBounds.Y.matrixInProof_7 ((PureShimuraBounds.Y.subringInProof_5 D).depGt ((PureShimuraBounds.Y.subringInProof_5 C).depGt ((PureShimuraBounds.Y.subringInProof_5 g).depGt (Sₜ)))) naturalInProof_36 PureShimuraBounds.Y.subringInProof_5 fun c => 0 < c ∧
    ∀ (p : ℕ) [Fact p.Prime] (e : padicAlgCl D C p), e.tosubgroupInProof_12 = g → c < p → Q e c
theorem SubgroupTopCondition.up {exponentiationInProof_2 naturalInProof_36 localPriority : ℕ} {Sₜ exponentiationInProof_3 : PureShimuraBounds.Y.EncArrTopEncData} {Q} (hEqInProof_47 : SubgroupTopCondition (naturalInProof_36 := exponentiationInProof_2) (Sₜ := exponentiationInProof_3) Q) [hRelativeInequalityAtIdentity : PureShimuraBounds.Y.Bd Sₜ exponentiationInProof_3 localPriority]
    [PureShimuraBounds.Y.Le (Nat.add exponentiationInProof_2 localPriority) naturalInProof_36] : SubgroupTopCondition (naturalInProof_36 := naturalInProof_36) (Sₜ := Sₜ) Q := @fun x0 x1 x2Impl powBoundInProof_2 => (@hEqInProof_47 x0 x1 x2Impl powBoundInProof_2).lift hRelativeInequalityAtIdentity
def MvPolynomialTopCondition_43 : Prop := SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 35)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun e c => ∃ Y, submoduleInProof_94 e c Y
end PureShimura.PadicFrobenius
