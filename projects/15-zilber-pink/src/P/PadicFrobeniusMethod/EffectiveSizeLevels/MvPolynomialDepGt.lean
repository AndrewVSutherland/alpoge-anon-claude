import P.PadicFrobeniusMethod.FrobeniusDeformations.SMODIsPrecomplete
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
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
variable {n l p m : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {Λ : ChevalleyGroups.LtImpl l} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
  {a : HasDerivAtCondition n m R} {x x' : R →+* A} {Y G G' : FlipCondition n A} {φ : A →+* A} {ψ : B →+* B}
theorem mvPolynomialDepGt_2 {naturalInProof_58 subalgebraInProof_285 : ℕ} {toLocInProof_3 subalgebraInProof_284 : PureShimuraBounds.Y.EncArrTopEncData} {Q Q' : ∀ (_ : ℕ) {n l : ℕ}, SingleSubmoduleSpanCoprimeData n l → (Fin l → ℤ) → ChevalleyGroups.LtImpl l → Prop} (h : SubalgebraPrimeCondition (naturalInProof_36 := naturalInProof_58) (Sₜ := toLocInProof_3) fun p _ _ H μ Λ _ => Q p H μ Λ)
    (h' : SubalgebraPrimeCondition (naturalInProof_36 := subalgebraInProof_285) (Sₜ := subalgebraInProof_284) fun p _ _ H μ Λ _ => Q p H μ Λ → Q' p H μ Λ) : SubalgebraPrimeCondition (naturalInProof_36 := (Nat.mul 30 (Nat.add (Nat.add (PureShimuraBounds.Y.mvPolynomialInProof_3 1) naturalInProof_58) subalgebraInProof_285))) (Sₜ := (toLocInProof_3).depGt (subalgebraInProof_284)) fun p _ _ H μ Λ _ => Q' p H μ Λ := fun n l H s =>
  let (.intro (b := _) c ⟨c0, a⟩) := h n l H s
  let (.intro (b := _) c' ⟨_, b⟩) := h' n l H s
  ⟨c + c', by omega, fun Λ p μ hp e w => b Λ p μ hp (by omega) w (a Λ p μ hp (by omega) w)⟩
end PureShimura.PadicFrobenius.FrobeniusMatrices
