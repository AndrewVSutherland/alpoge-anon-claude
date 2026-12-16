import P.PadicFrobeniusMethod.WeightSupportedMatrices.NatMvPowerSeries
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.SubgroupZModModelCondition
import P.PadicFrobeniusMethod.EffectiveInputBounds.NatIdealIdentity2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PowerSeriesExpansions.T
open Matrix PureShimura.PadicFrobenius PureShimura.PadicFrobenius.FrobeniusMatrices submoduleInProof_18 K A MvPowerSeries
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank EtaleCoordinates)
open SubgroupZModCondition (subringInProof SubfieldWittVectorCondition isAlgebraicIff)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p d M M' B : ℕ} [Fact p.Prime] {e : padicAlgCl D C p} {P Q Q' : Pt e} {y y' : MatrixMvPolynomialCondition D.n ℝ} {F F' : subringInProof_4 e}
  {a a' k k' : FlipCondition D.n (expAevalIdentity p)} {α : FlipCondition D.n ℚ} {c c' : EtaleCoordinates e.w C e.s 3} {x x' : c.R →+* e.w.V} {g h h' κ : FlipCondition e.s.N ℂ}
  {j Y : FlipCondition e.s.N e.w.V} {Z : MatrixMvPolynomialCondition e.s.N e.w.V} {z : MatrixMvPolynomialCondition e.s.N ℂ}
section
variable (h3 : 3 < p)
include h3
end
namespace NormedAddCommGroupNormedSpaceAddData
variable (E : NormedAddCommGroupNormedSpaceAddData e)
include E
end NormedAddCommGroupNormedSpaceAddData
variable (ty : MvPolynomialTopCondition_4) (nat : MvPolynomialTopCondition_9) (idealIdentity : MvPolynomialTopCondition_6) (fb : MvPolynomialTopCondition_2) (auImpl : ChevalleyGroups.MvPolynomialTopCondition_3) (elimBound : SubringCountableCondition) (red : PadicFrobenius.MvPolynomialTopCondition_5) (lx : MatrixLieCondition_2)
include ty nat idealIdentity fb auImpl elimBound red lx
theorem mvPolynomialTop_28 : SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 14)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun e _ => NormedAddCommGroupNormedSpaceAddData e := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := mvPolynomialTop_2 ty nat idealIdentity fb auImpl elimBound red D C g s
  obtain ⟨c2, -, h2⟩ := natIdealIdentity_3 ty nat idealIdentity fb auImpl elimBound red D C g s
  exact ⟨c1 + c2, by omega, fun p _ e q l => ⟨h1 p e q (by omega), lx, fun n =>
    ((h2 p e q (by omega)).1 _ _ n).imp_right fun a => a.2.2.2⟩⟩
theorem natIdealIdentity_5 (uniformPoints_7 : MvPolynomialTotalDegreeCondition_11) : MvPolynomialTopCondition_135 := fun D C g s => (mvPolynomialTop_28 ty nat idealIdentity fb auImpl elimBound red lx D C g s).instMaxInProof fun _ h => ⟨h.1,
  fun p _ e q l _ _ _ _ _ _ _ _ L u _ _ co _ _ => (h.2 p e q l).powerSeriesEqTeichmuller uniformPoints_7 L u co⟩
theorem natIdealIdentity_9 : MvPolynomialTopCondition_66 := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := mvPolynomialTop_28 ty nat idealIdentity fb auImpl elimBound red lx D C g s
  obtain ⟨c2, -, h2⟩ := red D C g s
  refine ⟨c1 + c2, by omega, fun p _ e q l => ?_⟩
  have E := h1 p e q (by omega)
  refine ⟨fun P o => ?_, fun M k P y F L r => ⟨fun _ _ => subMembershipIff_4 E.submoduleSubgroup L r, fun Q s _ => existsExistsMatrixDvdMulLeft E.submoduleSubgroup L r s,
    fun _ _ _ _ _ => mulIdentity_733 E.submoduleSubgroup L.2.1 r⟩, fun P h natDegreeEqQ => ?_⟩
  · obtain ⟨P', -, u, -, m, -⟩ := ((h2 p e q (by omega)).1 P o).1
    exact ⟨P'.a, P'.y, P'.E, fun M => ⟨m, 1, oneMemExistsSingle, by rwa [one_mul]⟩⟩
  obtain ⟨i, c, x, j, a, f, u⟩ := id natDegreeEqQ
  have a : DerivationSubmoduleDiagonalCondition e.H ⊤ j := ⟨a, fun _ _ _ => trivial⟩
  refine ⟨fun M k y F ⟨_, _, _, w⟩ => (matrixIff_21 lx (relativeInequalityAtIff u w) (nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 i))
    (aevalIdentity_7 a _).1).2 (kerRange f _), fun z s => ?_⟩
  obtain ⟨Z, rfl, t⟩ := evalEqZero_16 s
  rw [pow_one]
  have t := contDiffAtGtFderiv t p
  obtain ⟨x', Y, -, y, -, f'⟩ := subgroupEquivEval (E.K ⊤) (subalgebraSubring u.1) E.idealSpan x (addMemIsUnitNonsingInvIff (isUnitIffIsUnitDetIsUnitDetOfLeft E.valuationLtOne (powEqZero_4 t) fun _ _ => trivial) a) (mulDivisibility_2 f)
  exact ⟨(E.mk' t i a f u y f').1, fun Q s => ⟨E.natDegreeEqQ t natDegreeEqQ s, fun _ => E.toPIdentity t natDegreeEqQ s⟩⟩
end PureShimura.PowerSeriesExpansions.T
