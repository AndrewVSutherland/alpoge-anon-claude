import P.PadicFrobeniusMethod.FormalEtaleness.OnePosRingHom
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.FormalEtaleness.MvPowerSeriesConstantCoeff
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.MvPolynomialTotalDegreeCondition_10
open PadicFrobenius
theorem onePosRingHom (el : IdealIsAdicCompleteCondition) (psImpl : PrimeLiftCondition) (w : SubringCountableCondition) : MvPolynomialTopCondition_129 := fun _ => ⟨1, one_pos, fun p e _ _ r m U V π h d n z hz => by
  obtain ⟨⟨-, _, m'⟩, pa, -, l, -, ac, -⟩ := w.2 p e
  have k : RingHom.ker (IsLocalRing.residue e.W) = idealValuationSubring p e.W := IsLocalRing.ker_residue.trans
    (m'.trans (congrArg (fun a => Ideal.span {a}) (Subtype.ext (e.hϖ.trans (map_natCast e.W.subtype p).symm))))
  have hp := e.v.hp.1
  have c : π.comp (MvPolynomial.eval₂Hom U.j U.t) = MvPolynomial.eval₂Hom V.j V.t := by
    rw [MvPolynomial.comp_eval₂Hom, h.1, funext h.2]
  have eVImpl : EtaleIdealCondition p (π.comp (MvPolynomial.eval₂Hom U.j U.t)) := c ▸ V.etaleLam
  obtain ⟨f, F, f1, f2, f3Impl⟩ := mvPowerSeriesIdentity_11 IsLocalRing.residue_surjective k pa.2 (psImpl p 1 e.W _ hp pa l).2.2.1.2 U.etaleLam eVImpl (natDegreeEqQ el hp U.pad U.etaleLam)
    (natDegreeEqQ el hp V.pad) d (fun t => bot_ne_top (Ideal.jacobson_eq_top_iff.1 (top_le_iff.1
      (t.ge.trans (@IsAdicComplete.le_jacobson_bot _ _ _ V.pad.2))))) (z := z)
    (fun c => (congrArg z (MvPolynomial.eval₂Hom_C ..)).trans (RingHom.congr_fun hz c)) r.ringHomDFunLike.1.2 r.ringHomDFunLike.2.2.1 r.ι r.ringHomDFunLike.2.2.2
  exact ⟨f, F, RingHom.ext fun c => (congrArg f (MvPolynomial.eval₂Hom_C ..)).symm.trans (f1 c), f2, f3Impl⟩⟩
end PureShimura.PadicEtaleCharts.MvPolynomialTotalDegreeCondition_10
