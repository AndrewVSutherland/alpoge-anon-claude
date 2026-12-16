import P.ShafarevichVarieties.GoodReductionOfForms.ArithmeticAction
import P.ShafarevichVarieties.GoodReductionOfForms.AevalEqBindPderiv
set_option autoImplicit false

namespace SmoothHypersurfaces
open MvPolynomial
theorem submoduleMatrixAckMembership : MvPolynomialIsHomogeneousCondition_3 := fun _ A _ F =>
  ⟨submoduleMatrix_4.ackMembership F, fun g h => submoduleMatrix_4.mul g h F, fun g _ => submoduleMatrix_4.hom g F, fun a g _ => submoduleMatrix_4.linearIndependentGtSubmodule g F a, submoduleMatrix_4.contDiffAtInProof_2 F,
    fun _ _ f => ⟨fun g => submoduleMatrix_4.aevalEquivEqMinpoly g F f, fun Y => submoduleMatrix_4.pderivIdentity_3 Y F f, fun I => Matrix.ext fun q r => submoduleMatrix_4.pderivIdentity F f r.1 r.2 (I q), submoduleMatrix_4.evalIdentity_164 F f, submoduleMatrix_4.isSmoothForm F f⟩,
    fun Y I q => submoduleMatrix_4.co Y F (I q), fun g x j => submoduleMatrix_4.evalIdentity_271 g F (RingHom.id A) x j, fun S g => submoduleMatrix_4.intermediateFieldGt g F S,
    fun _ _ _ D => ⟨submoduleMatrix_4.supportEqUpdate F D, fun _ H α o => H fun z => o ((submoduleMatrix_4.supportEqUpdate F D α).trans (by rw [z, map_zero])), fun g => submoduleMatrix_4.aevalEqPolynomial g F D fun p => submoduleMatrix_4.supportEqUpdate p D,
      fun g => (submoduleMatrix_4.aevalEqPolynomial g.val F D (Δ := coeffIdentity_6 D) fun p => submoduleMatrix_4.supportEqUpdate p D).trans (congrArg _ (by
        rw [arithmeticActionImpl, submoduleMatrix_4.ac, Units.mul_inv_cancel_left]
        rfl))⟩⟩
end SmoothHypersurfaces
