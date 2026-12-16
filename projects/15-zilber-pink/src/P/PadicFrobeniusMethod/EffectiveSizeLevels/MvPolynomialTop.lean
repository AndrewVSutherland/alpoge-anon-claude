import P.PadicFrobeniusMethod.WeightSupportedMatrices.MvPowerSeriesIdentity
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.MatrixSubring
import P.PadicFrobeniusMethod.EffectiveSizeLevels.ExponentiationThreshold
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.FrobeniusMatrices
open Matrix
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l p N M : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {Λ : ChevalleyGroups.LtImpl l} {A B : Type} [CommRing A] [CommRing B]
  {g g' f k c G G' Γ Γ' : FlipCondition n A} {Z : MatrixMvPolynomialCondition n A} {φ : A →+* A}
theorem mvPolynomialTop_8 {Q : ∀ (_ : ℕ) {n l : ℕ}, SingleSubmoduleSpanCoprimeData n l → (Fin l → ℤ) → ChevalleyGroups.LtImpl l → ℕ → Prop}
    (h : ∀ p n l (H : SingleSubmoduleSpanCoprimeData n l) μ Λ c, p.Prime → 3 < p →
      (∀ (A : Type) [CommRing A] (I : Ideal A), IsAdicComplete I A → (p : A) ∈ I → TwoFamGenSymData H μ A) → Q p H μ Λ c) : SubalgebraPrimeCondition (naturalInProof_36 := (Nat.mul 30 (PureShimuraBounds.Y.mvPolynomialInProof_3 2))) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) Q :=
  fun n l H s => (matrixSubring_2 s).instMaxInProof fun c a => ⟨a.1, fun Λ p μ hp b w => h p n l H μ Λ c hp (a.2 p μ hp b w).1 (a.2 p μ hp b w).2⟩
end PureShimura.PadicFrobenius.FrobeniusMatrices
