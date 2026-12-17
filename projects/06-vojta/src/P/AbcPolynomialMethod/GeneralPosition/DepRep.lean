import P.AbcPolynomialMethod.GeneralPosition.ArithmeticAllDegreesFormCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepFrobeniusTheory
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.PrimePowerModules.WittCellGeometry ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

theorem depRep : DepPrimeCondition_7 := by
  intro ι _ _ dep p _ Ω κ X P D m hch ok hCutEqMin
  obtain ⟨π, e, χ, hd, hENNRealEqBy, hl⟩ := hch p dep
  obtain ⟨ϱ, ν, hν, htrImpl⟩ := hl _ D m.a.T m.a.rep fun I β => m.aevalEqRange hCutEqMin I β
  have hΔ : 0 < P.Δ := pos_of_mul_pos_right (by linarith [ok.factorialBound]) ok.ε_pos.le
  have inlInr : 0 < P.N := pos_of_mul_pos_right (by linarith [ok.variableChangeEq]) ok.ε_pos.le
  have hN : P.N ≤ p := by linarith [ok.hMulBound_2]
  obtain ⟨μ, hμ⟩ := RestrictSupportUnivSpanRightTheory.existsMvPolynomial_2 (K := PrimeFieldClosure p) ν fun β β' =>
    RestrictSupportUnivSpanRightTheory.commuteInProof_9 m.a.rep (hν.integralIdentityMem β) (hν.integralIdentityMem β')
  obtain ⟨b, hb⟩ := RestrictSupportUnivSpanRightTheory.submoduleEqLinearMap (π P.N) {a | finsuppWeight p 1 a < P.N} (hd.surj P.N hN)
    ((hd.ker P.N hN).trans (congrArg (MvPolynomial.restrictSupport _) (Set.ext fun a => (not_lt (b := P.N)).symm)))
  exact ⟨⟨π, e, ϱ, μ, hd, (funext hμ).symm ▸ hν, b, hb⟩, χ, hENNRealEqBy, htrImpl⟩

end Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepFrobeniusTheory
