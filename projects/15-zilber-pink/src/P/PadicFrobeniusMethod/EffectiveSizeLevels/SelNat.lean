import P.PadicFrobeniusMethod.EffectiveSizeLevels.SelNat2
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.MvPolynomialTopCondition2
import P.PadicFrobeniusMethod.EffectiveInputBounds.NatIdealIdentity2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.Y
open Matrix K A
open FrobeniusMatrices (aevalIdentity_7 analyticAtGtDet isUnitOneDiagonal kerRange mulEqSubmodule insertDistinct)
open submoduleInProof_18 hiding adjoinEqTop_5
open matrixInProof_3 (idealEqFinrank)
theorem selNat_2 (ty : MvPolynomialTopCondition_4) (nat : MvPolynomialTopCondition_9) (idealIdentity : MvPolynomialTopCondition_6) (fb : MvPolynomialTopCondition_2) (auImpl : ChevalleyGroups.MvPolynomialTopCondition_3) (elimBound : SubringCountableCondition) (red : MvPolynomialTopCondition_5) : MvPolynomialTopCondition_78 := fun D 𝒞 g selImpl => by
  obtain ⟨c1, -, E⟩ := mvPolynomialTop_2 ty nat idealIdentity fb auImpl elimBound red D 𝒞 g selImpl
  obtain ⟨c2, -, finrankEqProd⟩ := natIdealIdentity_3 ty nat idealIdentity fb auImpl elimBound red D 𝒞 g selImpl
  refine ⟨c1 + c2 + 1, by omega, ?_⟩
  rintro p _ e rfl l M q a measureInProof_2 P P' b x h k x' h' k' Y primeWittVector_2 ⟨F₀, o, w⟩ n ⟨k₁, k1Impl, k2Impl, i, c₁, x₁, u₁, -⟩ t a' f' z
  replace E := E p e rfl (by omega)
  replace finrankEqProd := (finrankEqProd p e rfl (by omega)).1
  have h3 := E.submoduleSubgroup
  obtain ⟨-, c, m, j, s, pMemIdeal⟩ := e.matrixInProof_50.subMembership _ a measureInProof_2
  have totalDegreeIffEval : ∀ {x y F}, a.subringInProof_3 x y F → c.subringInProof_3 (x.comp j.toRingHom) y F := fun o => by
    have := subringSubtype_3 h3 (Dvd.intro _ rfl) pMemIdeal o
    rwa [Units.val_one, matrixEqOne_4, matrixEqOne_4, Matrix.one_mul] at this
  have t' := pull (E.K ⊤) (subalgebraSubring measureInProof_2) (E.K ⊤) (subalgebraSubring m) (η := j.toRingHom) isUnitOneDiagonal (fun i => by
    rw [MvPowerSeriesLiftCondition, inv_one, Matrix.one_mul, Matrix.mul_one, show (1 : FlipCondition _ a.R).map ((subMemSubmodule a).d i) = 0 from Matrix.ext fun k l => by
      rw [map_apply, one_apply]; split_ifs <;> simp, zero_add]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => congrArg₂ (a.d i · • ·) (s j).1.symm (funext fun c => ((s j).2 c).symm)))
    E.pderivEqTotalDegree (t (.id _)).1 (t _)
  rw [matrixEqOne_4, matrixEqOne_4, inv_one, Matrix.one_mul, Matrix.mul_one] at t'
  have T := E.t t'
  have u : RelativeInequalityAt P c _ (e.C (h * k.map e.W.subtype)) := relativeInequalityAt m (by rw [← w]; exact coprimeOneLeftAdjoinIff) primeWittVector_2 (totalDegreeIffEval o)
  obtain ⟨U, r, v⟩ := existsRelativeInequalityAt_2 h3 u (subIff_9.1 T.valuationStrictBound_2) (matrixInProof_23 e (h' * padicIntDistinct e k'))
  have n' : subringInProof_13 P U := resInProof_10 r (by
    rw [show comapIffValuation e (Y.map e.ι) = matrixInProof_23 e (padicIntDistinct e Y) from rfl, ← map_mul (matrixInProof_23 e), Matrix.mul_assoc, ← map_mul (padicIntDistinct e)]
    exact (congrArg (fun z => RelativeInequalityAt P c _ (e.C z)) z).mpr u) v T
  have i1Impl := isUnitDet_2 (adjoinEqTop_4 k1Impl)
  have i2Impl : IsUnit h'.det := isUnit_of_mul_isUnit_left (det_mul h' k₁ ▸ isUnitDet_2 i)
  have e1 := (finrankEqProd _ _ (E.trans (finrankEqProd _ _ n).1 n')).2.2.2.2 _ _ _ _ _ _ u₁ v (((isUnit_iff_isUnit_det _).2 (isUnitDet_2 i)).map (matrixInProof_23 e)) (by
    rw [← FrobeniusMatrices.evalIff_3 (isUnitDet_2 i)]
    refine (Matrix.map_mul (f := e.K.subtype) (L := (h' * k₁)⁻¹) (M := h' * padicIntDistinct e k')) ▸ kerRange ?_ _
    rw [Matrix.mul_inv_rev, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ i2Impl]
    exact mulEqSubmodule (insertDistinct k2Impl i1Impl) (kerRange f' _))
  obtain ⟨y, β, F, e2, kUImpl, o'⟩ := mulMemExistsSingle_2 v
  have q2Impl := q.pow_left 2
  obtain ⟨γ, g1, sp, cg⟩ := mulOneCoprimeMatrix h3 (powBoundCoprimeMatrix h3 (polynomialIdentityIffValuation r e2)) SubmoduleSubalgebraMonoConditionData.reflImpl SubmoduleSubalgebraMonoConditionData.reflImpl kUImpl primeWittVector_2 _
    (Nat.pos_of_ne_zero fun z => (mvPolynomialIsHomogeneous (p := p)).ne_one (by simpa [z] using q2Impl)) q2Impl
  obtain ⟨x'', F', o₂, casesZero⟩ := existsSubring_2 o (matrixInProof_187 sp)
  have curInProof := subringArithmeticAction g1 o'
  have e3Impl := wittVectorIdentity (totalDegreeIffEval o₂) curInProof (rangeIoiDivisorsImage_2.euclideanSpace_2 (fun f => casesZero (j f)) (subIff_9.1 T.valuationStrictBound_2))
  obtain rfl : x'' = e.ι.comp x' := RingHom.ext fun f => by simpa using RingHom.congr_fun e3Impl (j.symm f)
  refine ⟨⟨arithmeticAction γ y, matrixInProof_10 p (algebraMapIffMul γ) * β, _⟩, mulLeftMulIdentity e1 (mulLeftMulIdentity e2 (coprimeOneLeftCoprimeMatrix g1 rfl rfl ?_)), mulMemExistsSingle (kMemExistsSingle h3 (matrixMembership_2 g1)) kUImpl,
    isSymmInProof cg, F', o₂, rfl⟩
  rw [eIdentity_3 h3 dvd_rfl (totalDegreeIffEval o₂) curInProof, Matrix.mul_assoc, Matrix.mul_assoc, ← invEqRightInvMemPtsEq, mulEqOne_15 (subMembershipAddIff g1), Matrix.mul_one]
  rfl
end PureShimura.PadicFrobenius.Y
