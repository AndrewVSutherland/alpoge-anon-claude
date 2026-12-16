import P.PadicFrobeniusMethod.WeightSupportedMatrices.ToLocS
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.MatrixSubringNat
import P.PadicFrobeniusMethod.EffectiveSizeLevels.SubalgebraAutSubmoduleMatrix
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.submoduleInProof_18
open Matrix FrobeniusMatrices K A
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank EtaleCoordinates)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p d M M' M'' : ℕ} [Fact p.Prime] {e : padicAlgCl D C p} {P Q : Pt e} {α : FlipCondition D.n ℚ} {η : FlipCondition D.n (expAevalIdentity p)}
  {a : EtaleCoordinates e.w C e.s M} {b : EtaleCoordinates e.w C e.s M'} {c c' : EtaleCoordinates e.w C e.s 3} {h h' : FlipCondition e.s.N ℂ} {φ : b.R →+* a.R} {Γ : FlipCondition e.s.N a.R}
theorem mvPolynomialTop_2 (ty : MvPolynomialTopCondition_4) (nat : MvPolynomialTopCondition_9) (idealIdentity : MvPolynomialTopCondition_6) (fb : MvPolynomialTopCondition_2) (auImpl : ChevalleyGroups.MvPolynomialTopCondition_3) (elimBound : SubringCountableCondition) (red : MvPolynomialTopCondition_5) : SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 12)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun e _ => ackIterateSuccApply e := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := matrixSubring ty nat idealIdentity _ _ g.H g.hH.1
  obtain ⟨c2, -, h2⟩ := fb _ _ g.H g.hH.1
  obtain ⟨c3Impl, h3⟩ := subalgebraAutSubmoduleMatrix auImpl g.hH.1
  obtain ⟨ofNatCond, -, h4⟩ := red D C g s
  refine ⟨c1 + c2 + c3Impl + ofNatCond, by omega, ?_⟩
  rintro p _ e rfl l
  obtain ⟨-, r1, r2⟩ := h4 p e rfl (by omega)
  have w := elimBound.2 p e.toLoc
  exact ⟨fun Λ => h1 Λ p _ mvPolynomialIsHomogeneous (by omega) (eNNRealLeMul e.tosubmoduleInProof_7), fun M a m x => (h2 ⊤ p _ mvPolynomialIsHomogeneous (by omega) (eNNRealLeMul e.tosubmoduleInProof_7) _ _ _ (subalgebraSubring m) _ _ x
    w.2.1 w.2.2.2.1).imp_right fun k G u => ⟨(k G u).1, (k G u).2.2⟩, ⟨c3Impl, h3, isUnitFactorial_4 mvPolynomialIsHomogeneous (by omega) w.2.1⟩, elimBound,
    fun P c x h u η m => ⟨(r2 P c x h u).1 η m, (r2 P c x h u).2.2.2.2 η m⟩, fun P Q r => ((r1 P Q).2 r).2.2⟩
variable (E : ackIterateSuccApply e)
include E
end PureShimura.PadicFrobenius.submoduleInProof_18
