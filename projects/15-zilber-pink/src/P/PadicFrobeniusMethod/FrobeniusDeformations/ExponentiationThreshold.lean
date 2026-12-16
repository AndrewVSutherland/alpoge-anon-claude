import P.PadicFrobeniusMethod.FrobeniusDeformations.StatementEqProofType
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.ExponentiationThreshold
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.X
open Matrix Dt K FrobeniusMatrices IsLocalRing
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank EtaleCoordinates Over MvPolynomialIsHomogeneousCondition_4)
open SubgroupZModCondition (isAlgebraicIff)
abbrev ExponentiationCondition (naturalInProof_36 : ℕ) (Sₜ : PureShimuraBounds.Y.EncArrTopEncData) (P : MulIdentityMvPolynomialCondition) : Prop := SubgroupTopCondition (naturalInProof_36 := naturalInProof_36) (Sₜ := Sₜ) fun e _ => P e
theorem ExponentiationCondition.up {exponentiationInProof_2 naturalInProof_36 localPriority : ℕ} {Sₜ exponentiationInProof_3 : PureShimuraBounds.Y.EncArrTopEncData} {P} (hEqInProof_47 : ExponentiationCondition (naturalInProof_36 := exponentiationInProof_2) (Sₜ := exponentiationInProof_3) P) [hRelativeInequalityAtIdentity : PureShimuraBounds.Y.Bd Sₜ exponentiationInProof_3 localPriority]
    [PureShimuraBounds.Y.Le (Nat.add exponentiationInProof_2 localPriority) naturalInProof_36] : ExponentiationCondition (naturalInProof_36 := naturalInProof_36) (Sₜ := Sₜ) P := PureShimura.PadicFrobenius.SubgroupTopCondition.up hEqInProof_47
theorem ExponentiationCondition.depGt {naturalInProof_58 subalgebraInProof_285 : ℕ} {toLocInProof_3 subalgebraInProof_284 : PureShimuraBounds.Y.EncArrTopEncData} {P Q : MulIdentityMvPolynomialCondition} (a : ExponentiationCondition (naturalInProof_36 := naturalInProof_58) (Sₜ := toLocInProof_3) P) (b : ExponentiationCondition (naturalInProof_36 := subalgebraInProof_285) (Sₜ := subalgebraInProof_284) Q) : ExponentiationCondition (naturalInProof_36 := (Nat.mul 30 (Nat.add (Nat.add (PureShimuraBounds.Y.mvPolynomialInProof_3 1) naturalInProof_58) subalgebraInProof_285))) (Sₜ := (toLocInProof_3).depGt (subalgebraInProof_284)) fun e => P e ∧ Q e := fun D C g s =>
  let (.intro (b := _) c ⟨h, u⟩) := a D C g s; let (.intro (b := _) c' ⟨_, v⟩) := b D C g s
  ⟨c + c', by omega, fun p _ e t l => ⟨u p e t (by omega), v p e t (by omega)⟩⟩
theorem ExponentiationCondition.mono {naturalInProof_58 : ℕ} {toLocInProof_3 : PureShimuraBounds.Y.EncArrTopEncData} {P Q : MulIdentityMvPolynomialCondition} (a : ExponentiationCondition (naturalInProof_36 := naturalInProof_58) (Sₜ := toLocInProof_3) P) (h : ∀ {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] (e : padicAlgCl D C p), P e → Q e) : ExponentiationCondition (naturalInProof_36 := (Nat.mul 30 (Nat.add (PureShimuraBounds.Y.mvPolynomialInProof_3 1) naturalInProof_58))) (Sₜ := toLocInProof_3) Q :=
  fun D C g s => let (.intro (b := _) c ⟨h0, u⟩) := a D C g s; ⟨c, h0, fun p _ e t l => h e (u p e t l)⟩
theorem mvPolynomialTop_13 : ExponentiationCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 1)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {_ _ p _} _ => 3 < p := fun _ _ _ _ => ⟨3, three_pos, fun _ _ _ _ l => l⟩
section
variable {R R' A B : Type} [CommRing R] [CommRing R'] [CommRing A] [CommRing B] {I J : Ideal A} {x y z : R →+* A}
end
variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} {p : ℕ}
variable {L L' M d d' : ℕ} {α β : FlipCondition D.n ℚ} {y y' : MatrixMvPolynomialCondition D.n ℝ} {γ : memPts D.n}
variable [Fact p.Prime] {e : padicAlgCl D 𝒞 p} {a : EtaleCoordinates e.w 𝒞 e.s L} {b : EtaleCoordinates e.w 𝒞 e.s L'} {x x' : a.R →+* e.w.V} {E E' : subringInProof_4 e}
  {η : b.R →+* a.R} {g : GL (Fin e.s.N) a.R} {P Q T : Pt e}
variable (h3 : 3 < p)
include h3
end PureShimura.PadicFrobenius.X
