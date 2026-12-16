import P.TranscendenceValuations.ErgodicHeights.ABox
import P.TranscendenceValuations.ErgodicHeights.StdI

set_option autoImplicit false
noncomputable section
namespace ErgodicHeights.W
open MvPolynomial ValuationHeightToolkit DynamicalSetting

def MatrixAnalyticOnNhdCondition (H : MvPolynomialIsHomogeneousCondition) : Prop := ∀ (W : submoduleInProof_6) (K : W.F), H W K → ∃ (M b : ℕ) (θ : MvPolynomialIsHomogeneousAlgebraic ℂ M (W.d ^ b)) (B : Set (Fin (M + 1) → ℂ)) (U : HomogeneousImpl θ B)
  (c : Fin (M + 1) → W.Ω) (a : W.Ω), 0 < b ∧ A.Std U ∧ A.subgroupInProof U ∧ isAlgClosedIsLocalRing (totalDegreeEqAeval c) = K ∧ ((W.s ^ b) ∘ c = a • fun i => aeval c (θ.F i)) ∧
    ∀ (e : ℕ) (P : MvPolynomial (Fin (M + 1)) ℂ), P.IsHomogeneous e → (aeval c P = 0 ↔ ∀ x ∈ B, eval x P = 0)
def matrixInProof_188 (A : A.NumberFieldFinrankCondition_4) : matrixInProof_38 := fun _ _ x => A.h x
def GeneralTypeIsAlgebraicCondition (H : MvPolynomialIsHomogeneousCondition) : Prop := ∀ (W : submoduleInProof_6) (T : W.F) (τ : ℂ ≃+* ℂ), PderivGtCondition T → ∃ (W' : submoduleInProof_6) (e : W'.Ω →+* W.Ω), W'.d ∈ Submonoid.powers W.d ∧ Set.range e = T ∧
  (∀ c, e (algebraMap ℂ _ (τ c)) = algebraMap ℂ _ c) ∧ ∀ (K K₁ : W.F) (K' K₁' : W'.F), e '' K' = K → e '' K₁' = K₁ →
    (PderivGtCondition K ↔ PderivGtCondition K') ∧ aevalLeMul K = aevalLeMul K' ∧ (H W K ↔ H W' K') ∧ (PderivGtCondition K₁ → (SubalgebraInsertCondition_2 K K₁ ↔ SubalgebraInsertCondition_2 K' K₁') ∧ (subalgebraInProof_8 K K₁ ↔ subalgebraInProof_8 K' K₁')) ∧ ∀ O, OverValuationCondition_2 O →
      OverValuationCondition_2 (W := W') (O.comap e) ∧ (PderivGtCondition K → ∀ j, TrdegOverCondition O K j ↔ TrdegOverCondition (O.comap e) K' j) ∧ ∀ A A' : ErgodicHeights.A.NumberFieldFinrankCondition_4, (∀ n (x : Fin n → ℂ), A'.h (τ ∘ x) = A.h x) →
        MatrixDerivationCondition (matrixInProof_188 A) O → MatrixDerivationCondition (W := W') (matrixInProof_188 A') (O.comap e)
def MatrixSubmoduleConditionCondition (H : MvPolynomialIsHomogeneousCondition) : Prop := (∀ A n, SubmoduleIsSaturatedCondition_2 H (matrixInProof_188 A) n) → SubmoduleSubalgebraCondition_6 H → MatrixAnalyticOnNhdCondition H → A.SubmoduleCondition_4

theorem top (H : MvPolynomialIsHomogeneousCondition) (weierstrassPIdentity : SubmoduleCondition_11) (elimBound_2 : SubmoduleSubalgebraCondition_6 H) (mapDomainEqDegree : SubmoduleSubalgebraCondition_7 H) (g : AddSubgroupMatrixCondition H) (ackBound_5 : ∀ A, EtaleCoordinatesDifferentiableOn (matrixInProof_188 A)) (aclInProof : ∀ A, IsStrictTotalOrderCondition H (matrixInProof_188 A))
    (injectiveIdentity : ∀ A, PolynomialIdentityDistIdentity_3 H (matrixInProof_188 A)) (existsNumberFieldFinrank : modularFormCard) (e : BoxSubmoduleCondition_2) (distIdentity_6 : IsAlgClosedCharZeroCondition_4) (powEqDet : PolynomialIdentityDistIdentity) (uniformBounds_18 : PolynomialIdentityDistIdentity_2) (u : MatrixAnalyticOnNhdCondition H) (finiteTypeEqSpec : MatrixSubmoduleConditionCondition H)
    (existsIsAlgebraic : A.NumberFieldHeightCondition) (hh : A.submoduleInProof_44) (comapIffValuation : A.ValuationSubringIdealCondition_8) (t : A.HImageDisjointAckConditionCondition) : DimConditionCondition_2 ∧ DimConditionCondition :=
  t existsIsAlgebraic hh (finiteTypeEqSpec (fun A => rangeEqIdeal H _ weierstrassPIdentity elimBound_2 mapDomainEqDegree g (polynomialIdentity_2 (injectiveIdentity A) existsNumberFieldFinrank e distIdentity_6 powEqDet uniformBounds_18) (ackBound_5 A) (aclInProof A)) elimBound_2 u) comapIffValuation

end ErgodicHeights.W
