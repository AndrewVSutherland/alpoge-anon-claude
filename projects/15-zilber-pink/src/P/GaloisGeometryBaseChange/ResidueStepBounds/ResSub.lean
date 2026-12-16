module
public import P.GaloisGeometryBaseChange.ResidueStepBounds.AevalIdentityBound
public import P.IntegralSubmoduleSystems.IntegralModelReduction.AevalIdentityEqSuppLog
public import P.GaloisGeometryBaseChange.ResidueStepBounds.StepBound
public import P.GaloisReductionEstimates.RationalPointHeights.ModelCondition
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.LogCardLeAdd
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
public import P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
public import P.Framework.SubmoduleSystems.FiniteMassSystems.MonotoneIdIInfCongr
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.ExactModel

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.RedResTheory
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0 ResidueGeometry

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

namespace DivInvEqMulSubNegEqAddTheory

theorem aevalIdentityEqZero_10 (ν : h.CharZeroInjectiveCondition) (s : Finset (valuationSubringInProof L)) (u : ∀ p : valuationSubringInProof L, (h.A.res p.1.P).M.F) :
    aevalIdentity_3 h ν s u ⊥ = 0 := by
  have hr : ∀ p : valuationSubringInProof L, (h.res p).red (⊥ : h.W.M.Sub Unit) = ⊥ := fun p =>
    CompleteRankLattice.aEqBot (by
      rw [FiniteMassSubmoduleSystem.subCardEq, (h.res p).finrankBoundPolynomialIdentity, FiniteMassSubmoduleSystem.rank_bot])
  simp [aevalIdentity_3, h.subEqZero_8, GeometryPlace.subEqBot, hr, L2Filtration.botEqZero, ClosedSubmoduleSystem.subEqZero_2 (ν.n _).pt.2]

theorem aevalIdentityEqZero_12 (ν : h.CharZeroInjectiveCondition) (s : Finset (valuationSubringInProof L)) (u : ∀ p : valuationSubringInProof L, (h.A.res p.1.P).M.F)
    (spanUniv_33 : ∀ p, (u p).firstMoment = 0) : aevalIdentity_3 h ν s u ⊤ = 0 := by
  have hb : ∀ p : valuationSubringInProof L, (h.surjectiveIffValuation p).T.limUnderAtTop_2 ((h.surjectiveIffValuation p).realize ⊤) (ν.n p).pt.1 = 0 := fun p => by
    have h1 := ClosedSubmoduleSystem.cardIdentity_6 (ι := Unit) (ν.n p).pt.2
    have h2 := ν.integralIdentity p
    simp only [GeometryPlace.integralIdentity] at h2
    have hpowImpl : SubmoduleSystem.Sub.pow Unit (h.surjectiveIffValuation p).T.o = (h.surjectiveIffValuation p).T.o := SubmoduleSystem.Sub.ext fun x => by
      rw [SubmoduleSystem.Sub.aevalMemSubmodule_3]
      exact ⟨fun hx => hx (), fun hx _ => hx⟩
    rw [GeometryPlace.subIdentity_2]
    rw [hpowImpl] at h1
    simpa [h2] using h1
  simp [aevalIdentity_3, h.subEqZero_7, hb, (h.res _).redEqTop, L2Filtration.topEqConst, L2Filtration.matrixEqMul, spanUniv_33]

theorem resEqOne (p : valuationSubringInProof L) : totalRank ((h.A.res p.1.P).M.Sub Unit) = 1 := by
  rw [FiniteMassSubmoduleSystem.matrixEqRange]; exact (h.A.res p.1.P).mass

theorem matrixIdentity_498 {𝔏 : Type} [CompleteRankLattice 𝔏] (hm : totalRank 𝔏 = 1) (x B : L2Filtration 𝔏) :
    conePairing x B.shiftByNegFirstMoment = conePairing x B - x.firstMoment * B.firstMoment := by
  have h1 := L2Filtration.matrixIdentity_23 hm x B.shiftByNegFirstMoment
  have h2 := L2Filtration.matrixIdentity_23 hm x B
  rw [L2Filtration.midEq hm, L2Filtration.valueEqZero_13 hm, mul_zero, sub_zero] at h1
  linarith

theorem matrixIdentity_509 {𝔏 : Type} [CompleteRankLattice 𝔏] (hm : totalRank 𝔏 = 1) (x B : L2Filtration 𝔏) :
    conePairing x.shiftByNegFirstMoment B.shiftByNegFirstMoment = conePairing x B.shiftByNegFirstMoment := by
  have h1 := L2Filtration.matrixIdentity_23 hm x B.shiftByNegFirstMoment
  rw [L2Filtration.midEq hm, L2Filtration.valueEqZero_13 hm, mul_zero, sub_zero] at h1
  exact h1

theorem powEqDist {𝔏 : Type} [CompleteRankLattice 𝔏] (hm : totalRank 𝔏 = 1) (x y : L2Filtration 𝔏) :
    radius (x ⊞₂ y).shiftByNegFirstMoment ^ 2 = conePairing x (x ⊞₂ y).shiftByNegFirstMoment + conePairing y (x ⊞₂ y).shiftByNegFirstMoment := by
  rw [matrixIdentity_498 hm, matrixIdentity_498 hm, L2Filtration.powIdentity_3 hm, AemeasurableMeasurableFstTheory.powEqMatrix_4, L2Filtration.addIdentity,
    matrixIdentity x, matrixIdentity y]
  ring

def aevalEqPolynomial_2 (R : ℝ) : ℝ≥0 := Real.toNNReal (4 * R)⁻¹

theorem mulIdentity_697 {R : ℝ} (hR : 0 < R) : (aevalEqPolynomial_2 R : ℝ) = (4 * R)⁻¹ :=
  Real.coe_toNNReal _ (by positivity)

theorem stepEqBot_10 {𝔏 : Type} [CompleteRankLattice 𝔏] {B : L2Filtration 𝔏} {R : ℝ} (hR : 0 < R) (hB : StepCondition B (R + R)) :
    (aevalEqPolynomial_2 R • B.shiftByNegFirstMoment).step ((-(2 * R) - B.firstMoment) / (4 * R)) = ⊤ ∧
      ∀ a, (-(2 * R) - B.firstMoment) / (4 * R) + 1 < a → (aevalEqPolynomial_2 R • B.shiftByNegFirstMoment).step a = ⊥ := by
  unfold StepCondition at hB
  obtain ⟨hB1, hB2⟩ := hB
  have hNeInProof : aevalEqPolynomial_2 R ≠ 0 := by
    intro h0
    have h1 := mulIdentity_697 hR
    rw [h0, NNReal.coe_zero] at h1
    have h2 : (0 : ℝ) < (4 * R)⁻¹ := by positivity
    linarith
  have hstepImpl : ∀ a, (aevalEqPolynomial_2 R • B.shiftByNegFirstMoment).step a = B.step (a * (4 * R) + B.firstMoment) := fun a => by
    rw [L2Filtration.stepBoundInProof hNeInProof, L2Filtration.shiftByNegFirstMoment, L2Filtration.natAbsEqStep, mulIdentity_697 hR, div_inv_eq_mul, sub_neg_eq_add]
  have h4 : (0 : ℝ) < 4 * R := by positivity
  refine ⟨?_, fun a ha => ?_⟩
  · rw [hstepImpl]
    have he : (-(2 * R) - B.firstMoment) / (4 * R) * (4 * R) + B.firstMoment = -(R + R) := by
      rw [div_mul_cancel₀ _ h4.ne']; ring
    rw [he]; exact hB1
  · rw [hstepImpl]
    apply hB2
    have hm := mul_lt_mul_of_pos_right ha h4
    rw [add_mul, div_mul_cancel₀ _ h4.ne'] at hm
    linarith

def resInProof_13 (y z : h.W.M.F) (R : ℝ) (p : valuationSubringInProof L) : (h.A.res p.1.P).M.F :=
  aevalEqPolynomial_2 R • (h.resInProof p y ⊞₂ h.resInProof p z).shiftByNegFirstMoment

theorem distEqMul_3 (p : valuationSubringInProof L) (y z : h.W.M.F) {R : ℝ} (hR : 0 < R) :
    h.resMatrix p y z R = conePairing (h.resInProof p y) (resInProof_13 h y z R p) + conePairing (h.resInProof p z) (resInProof_13 h y z R p) -
      conePairing (h.resInProof p (y ⊞₂ z)) (resInProof_13 h y z R p) := by
  have hm := resEqOne h p
  unfold SubmoduleMaskElimMaskData.resMatrix resInProof_13
  rw [matrixIdentity_2, matrixIdentity_2, matrixIdentity_2, mulIdentity_697 hR, matrixIdentity_509 hm, powEqDist hm]
  rw [div_eq_mul_inv]; ring

end DivInvEqMulSubNegEqAddTheory

theorem measureInProof_4 : ∃ c : ℝ, ∀ algebraMapInProof ≥ c, h.LogPrimesLogCondition algebraMapInProof := by
  refine ⟨96, fun algebraMapInProof hAlgebraMapLeT => ?_⟩
  intro y z δ R hδ algebraMapInProof_163 xEqZero subringInProof_8 my idealMvPolynomial ν s hs
  have hR : 0 < R := lt_of_lt_of_le hδ algebraMapInProof_163
  have spanUniv_33 : ∀ p, (DivInvEqMulSubNegEqAddTheory.resInProof_13 h y z R p).firstMoment = 0 := fun p => by
    unfold DivInvEqMulSubNegEqAddTheory.resInProof_13
    rw [L2Filtration.mulIdentity_2, L2Filtration.valueEqZero_13 (DivInvEqMulSubNegEqAddTheory.resEqOne h p), mul_zero]
  have isIntegralZMod : StepCondition y R := by unfold StepCondition; exact ⟨my.2.1, my.2.2⟩
  have isIntegralInProof : StepCondition z R := by unfold StepCondition; exact ⟨idealMvPolynomial.2.1, idealMvPolynomial.2.2⟩
  have hSubmoduleIdentity_6 := fun p : valuationSubringInProof L => DivInvEqMulSubNegEqAddTheory.stepEqBot_10 hR
    (StepCondition.box ((SubmoduleMaskElimMaskData.stepConditionRes h p (y := y) (δ := δ) (R := R)).1 isIntegralZMod)
      ((SubmoduleMaskElimMaskData.stepConditionRes h p (y := z) (δ := δ) (R := R)).1 isIntegralInProof))
  have hsup : ∀ S ∈ {S | h.W.IsStepGenerated S}, ∀ S' ∈ {S | h.W.IsStepGenerated S},
      aevalIdentity_3 h ν s (DivInvEqMulSubNegEqAddTheory.resInProof_13 h y z R) S + aevalIdentity_3 h ν s (DivInvEqMulSubNegEqAddTheory.resInProof_13 h y z R) S' - 4 ≤
        aevalIdentity_3 h ν s (DivInvEqMulSubNegEqAddTheory.resInProof_13 h y z R) (S ⊔ S') + aevalIdentity_3 h ν s (DivInvEqMulSubNegEqAddTheory.resInProof_13 h y z R) (S ⊓ S') :=
    fun S hS S' hS' => aevalIdentityBound_5 h ν s (DivInvEqMulSubNegEqAddTheory.resInProof_13 h y z R) hs
      (fun p => (-(2 * R) - (h.resInProof p y ⊞₂ h.resInProof p z).firstMoment) / (4 * R)) (fun p => (hSubmoduleIdentity_6 p).1)
      (fun p a ha => (hSubmoduleIdentity_6 p).2 a ha) spanUniv_33 hS hS'
  have hCardEqBy_15 := ZeroFreeHalfPlane.Field.stepBoundInProof_34 (aevalIdentity_3 h ν s (DivInvEqMulSubNegEqAddTheory.resInProof_13 h y z R)) {S | h.W.IsStepGenerated S}
    (fun a ha b hb => SubmoduleSystem.GeneratedBy.sup ha hb) (fun a ha b hb => SubmoduleSystem.GeneratedBy.inf ha hb)
    (DivInvEqMulSubNegEqAddTheory.aevalIdentityEqZero_10 h ν s _) (DivInvEqMulSubNegEqAddTheory.aevalIdentityEqZero_12 h ν s _ spanUniv_33) (by norm_num : (0 : ℝ) ≤ 4)
    hsup (fun a => xEqZero.2 a) (fun a => subringInProof_8.2 a) hδ algebraMapInProof_163 my idealMvPolynomial
  rw [aevalIdentityEqSuppLog h ν s _ spanUniv_33 xEqZero, aevalIdentityEqSuppLog h ν s _ spanUniv_33 subringInProof_8,
    aevalIdentityEqSuppLog h ν s _ spanUniv_33 (h.piFiniteIccLe xEqZero subringInProof_8)] at hCardEqBy_15
  have hsum : ∑ p ∈ s, h.logCard p * h.resMatrix p y z R =
      ∑ p ∈ s, h.logCard p * conePairing (h.resInProof p y) (DivInvEqMulSubNegEqAddTheory.resInProof_13 h y z R p) +
        ∑ p ∈ s, h.logCard p * conePairing (h.resInProof p z) (DivInvEqMulSubNegEqAddTheory.resInProof_13 h y z R p) -
        ∑ p ∈ s, h.logCard p * conePairing (h.resInProof p (y ⊞₂ z)) (DivInvEqMulSubNegEqAddTheory.resInProof_13 h y z R p) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [DivInvEqMulSubNegEqAddTheory.distEqMul_3 h p y z hR]; ring
  have hl : 0 ≤ R * Real.log (2 * R / δ) :=
    mul_nonneg hR.le (Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith))
  have key : 96 * (R * Real.log (2 * R / δ)) ≤ algebraMapInProof * (R * Real.log (2 * R / δ)) :=
    mul_le_mul_of_nonneg_right hAlgebraMapLeT hl
  rw [hsum]
  nlinarith

end ZeroFreeHalfPlane.Field.RedResTheory
