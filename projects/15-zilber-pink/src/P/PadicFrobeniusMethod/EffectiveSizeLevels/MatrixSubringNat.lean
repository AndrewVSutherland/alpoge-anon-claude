import P.PadicFrobeniusMethod.FrobeniusLiftConnections.SubmoduleSubmonoidEnd
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.MatrixSubringCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.XM
import P.PadicFrobeniusMethod.EffectiveSizeLevels.MatrixSubring
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.submoduleInProof_18
open Matrix FrobeniusMatrices Filter
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l m m' p : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {Λ : ChevalleyGroups.LtImpl l} {A B R R' : Type} [CommRing A] [CommRing B] [CommRing R]
  [CommRing R'] {a : HasDerivAtCondition n m R} {a' : HasDerivAtCondition n m' R'} {I J : Ideal A} {x x' x'' : R →+* A} {Y Y' : FlipCondition n A} {π : A}
theorem matrixSubring (ty : MvPolynomialTopCondition_4) (nat : MvPolynomialTopCondition_9) (idealIdentity : MvPolynomialTopCondition_6) : SubalgebraPrimeCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 3)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun p _ _ H μ Λ _ => submoduleSubmonoidEnd p H μ Λ := fun n l H s => by
  obtain ⟨c0, p0, h0⟩ := matrixSubring_2 s
  obtain ⟨c1, -, h1⟩ := ty n l H s
  obtain ⟨c2, -, h2⟩ := nat n l H s
  obtain ⟨c3Impl, -, h3⟩ := idealIdentity n l H s
  exact ⟨c0 + c1 + c2 + c3Impl, by omega, fun Λ p μ hp c w => ⟨⟨hp, (h0 p μ hp (by omega) w).1⟩, (h0 p μ hp (by omega) w).2,
    h1 Λ p μ hp (by omega) w, h2 Λ p μ hp (by omega) w, h3 Λ p μ hp (by omega) w⟩⟩
variable (K : submoduleSubmonoidEnd p H μ Λ) (o : a.SubringLamCondition p H μ Λ) (d : RangeIsAlgClosedCondition p I π)
include K o d
omit K o d
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} [Fact p.Prime] (e : padicAlgCl D C p) {M : ℕ} {c : matrixInProof_3.EtaleCoordinates e.w C e.s M}
omit e in
theorem matrixSubringNat (ty : MvPolynomialTopCondition_4) (nat : MvPolynomialTopCondition_9) (idealIdentity : MvPolynomialTopCondition_6) : MvPolynomialTopCondition_12 := fun D C g _ => (matrixSubring ty nat idealIdentity _ _ g.H g.hH.1).instMaxInProof fun _ h => ⟨h.1, by
  rintro p _ e rfl c M a m
  exact ⟨existsMatrixLift e m, fun φ f => ⟨phiReplace e m f, fun φ' f' A _ ψ x G => phiReplacePad e (h.2 ⊤ p _ Fact.out c (eNNRealLeMul e.tosubmoduleInProof_7)) m f f'⟩⟩⟩
end PureShimura.PadicFrobenius.submoduleInProof_18
