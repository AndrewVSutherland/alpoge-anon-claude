import P.PadicFrobeniusMethod.FrobeniusDeformations.XIteCongr
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.XM
import P.PadicFrobeniusMethod.EffectiveSizeLevels.MvPolynomialTop
import P.PadicFrobeniusMethod.EffectiveSizeLevels.MvPolynomialDepGt
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.FrobeniusMatrices
open Matrix MvPowerSeries
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l p m : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {Λ : ChevalleyGroups.LtImpl l} {A R : Type} [CommRing A] [CommRing R] {a : HasDerivAtCondition n m R}
theorem mvPolynomialTop_12 (ty : MvPolynomialTopCondition_4) (fb : MvPolynomialTopCondition_2) (idealIdentity : MvPolynomialTopCondition_6) : SubalgebraPrimeCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 3)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun p _ _ H μ Λ _ => matrixInProof_18 p H μ Λ := PureShimura.PadicFrobenius.SubalgebraPrimeCondition.up (
  mvPolynomialDepGt_2 ty (mvPolynomialDepGt_2 fb (mvPolynomialDepGt_2 idealIdentity (mvPolynomialTop_8 fun _ _ _ _ _ _ _ hp o E idealIdentity fb ty => ⟨⟨hp, o⟩, E, fun m R _ a k =>
    ⟨ty m R a k, fb m R a k, fun A _ I π x h => (idealIdentity m R a k A I π x h).1⟩⟩))))
namespace matrixInProof_18
variable (W : matrixInProof_18 p H μ Λ) (o : a.SubringLamCondition p H μ Λ)
include W
include o
end matrixInProof_18
theorem idealIdentityMove (ty : MvPolynomialTopCondition_4) (fb : MvPolynomialTopCondition_2) (idealIdentity : MvPolynomialTopCondition_6) (psImpl : PrimeLiftCondition) : MvPolynomialTopCondition_14 := PureShimura.PadicFrobenius.XCondition.up ( mvPolynomialDepGt_2 (mvPolynomialTop_12 ty fb idealIdentity) (mvPolynomialTop_8 fun p _ _ _ _ _ _ hp _ _ W _ _ _ a o
    A _ m' φ₀ φ x₀ G₀ G k₀ w r b wn k1Impl c => by
  obtain ⟨s, ⟨f, t⟩, u⟩ := W.move o w.1 w.2.1 (fun a h => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1
    (IsReduced.eq_zero _ ⟨p, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 h)⟩))) b (comapIdentity_4 wn _) k1Impl c
  obtain ⟨z, ⟨f', e1, e2⟩, u'⟩ := W.famEqConstantCoeff o psImpl w wn f
  refine ⟨z, ⟨f'.1, f'.2.1, f'.2.2, e1 ▸ e2 ▸ t⟩, fun y ⟨y1Impl, y2, hRLeY, maxInProof⟩ => ?_⟩
  have := Prod.ext_iff.1 (u (_, _) ⟨famInProof_15 ⟨y1Impl, y2, hRLeY⟩ constantCoeff (mvPowerSeriesIdentity_2 psImpl hp w).symm, maxInProof⟩)
  exact u' y ⟨⟨y1Impl, y2, hRLeY⟩, this⟩))
end PureShimura.PadicFrobenius.FrobeniusMatrices
