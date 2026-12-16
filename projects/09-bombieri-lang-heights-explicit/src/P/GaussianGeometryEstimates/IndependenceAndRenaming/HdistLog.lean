import P.GaussianGeometryMethod.DependencyMatrices.BirationalData
import P.GaussianGeometryMethod.DependencyMatrices.MulBound
import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegralFinsetSumMeasureBotUnique
import P.GaussianGeometryEstimates.IndependenceAndRenaming.StepCondition
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SchemeSetting
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply
import P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure
import P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership
import P.Framework.SubmoduleSystems.L2Filtrations.CompStep
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

open scoped NNReal
noncomputable section
namespace Arithmetic.E.RuleSystemTransfer
open ArithmeticProofFramework RadialMetricAction

private theorem negAddRevEq_2 {L : Type*} [CompleteRankLattice L] (u v : L2Filtration L) : u.shiftByNegFirstMoment ⊞₂ v.shiftByNegFirstMoment = (u ⊞₂ v).shiftByNegFirstMoment := by
  rw [L2Filtration.shiftByNegFirstMoment, L2Filtration.shiftByNegFirstMoment, L2Filtration.shiftByNegFirstMoment, L2Filtration.natAbsIdentity_2, RadialMetricAction.boxMidIdentityEq, L2Filtration.natAbsIdentity_2, RadialMetricAction.boxMidIdentityEq,
    L2Filtration.natAbsIdentity, L2Filtration.addIdentity, neg_add_rev]

private theorem powBoundInProof_301 {a v e s k δ : ℝ} (a0 : 0 ≤ a) (v0 : 0 ≤ v) (e0 : 0 ≤ e) (e1 : e ≤ 1) (mvPolynomialInProof : 0 ≤ k)
    (δ0 : 0 ≤ δ) (hv2Impl : v ^ 2 = a ^ 2 + k ^ 2 * e ^ 2 + 2 * (k * s)) (hcs : s ≤ e * a) :
    -a ^ 2 + δ * a + v * a + δ * v ≤ k * s + k ^ 2 / 2 + δ * (2 * a + k) := by
  have mulIdentity_8 : k * s ≤ k * (e * a) := mul_le_mul_of_nonneg_left hcs mvPolynomialInProof
  have h1 : v ^ 2 ≤ (a + k * e) ^ 2 := by nlinarith
  have finsuppStrictBound : 0 ≤ a + k * e := add_nonneg a0 (mul_nonneg mvPolynomialInProof e0)
  have h2 : v ≤ a + k * e := by nlinarith
  have castHomIdentity : k * e ≤ k := mul_le_of_le_one_right mvPolynomialInProof e1
  have he2Impl : k ^ 2 * e ^ 2 ≤ k ^ 2 := mul_le_of_le_one_right (sq_nonneg k) (pow_le_one₀ e0 e1)
  have hOneLeMul_7 : δ * v ≤ δ * (a + k) := mul_le_mul_of_nonneg_left (by linarith) δ0
  nlinarith [sq_nonneg (v - a)]

theorem hdistLog : DepConditionHeightTransferCondition := by
  intro varArithmetic A d C J δ X Y q Λ p x T R k hB hR hk hx hxR hT hΛ hp hJImpl hδ hdist hb hX hY
  show (k : ℝ) * ValuationSubringMvPolynomial.polynomialInProof_2 d q p T ≤ X + Y + C * R * Real.log (2 * R) +
    J * (k * conePairing (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment x.shiftByNegFirstMoment + (k : ℝ) ^ 2 / 2 + δ * (2 * radius x.shiftByNegFirstMoment + k))
  have hX' : -ValuationSubringMvPolynomial.logInProof_2 d q Λ (x ⊞₂ (k : ℝ≥0) • L2Filtration.ofLatticeElement T) ≤ X := hX
  have hY' : ValuationSubringMvPolynomial.logInProof_2 d q Λ x ≤ Y := hY
  have hLogEqHdist : Real.log q * dist p Λ ≤ J * (radius x.shiftByNegFirstMoment + δ) := hdist
  have hb' : Real.log q * (A.pl q).b x Λ + J * radius x.shiftByNegFirstMoment ^ 2 - δ * J * radius x.shiftByNegFirstMoment ≤ Real.log q * (A.pl q).b x p := by
    rw [← matrixEqPow]; exact hb
  have hI : A.IsFiniteStepGenerated ((k : ℝ≥0) • L2Filtration.ofLatticeElement T) := (ArithmeticGaussianGeometry.IsFiniteStepGenerated.adjoinEqTop hT).smul _
  have hIR : BinaryForms.IsIntegerStepWithin ((k : ℝ≥0) • L2Filtration.ofLatticeElement T) R :=
    ((Ultralimits.InfLeSupIsModularLatticeTheory.ceilNonposCastOne T).smul k).mono (by simpa using hk)
  have t3Impl := varArithmetic.exact.t3Impl A d q p hp
  have hind : ValuationSubringMvPolynomial.logInProof_2 d q p ((k : ℝ≥0) • L2Filtration.ofLatticeElement T) = -((k : ℝ) * ValuationSubringMvPolynomial.polynomialInProof_2 d q p T) := by
    rw [t3Impl.1 T (k : ℝ≥0), NNReal.coe_natCast]
  have prodMulDistribHprod : ValuationSubringMvPolynomial.logInProof_2 d q p (x ⊞₂ (k : ℝ≥0) • L2Filtration.ofLatticeElement T) ≤
      ValuationSubringMvPolynomial.logInProof_2 d q p x + ValuationSubringMvPolynomial.logInProof_2 d q p ((k : ℝ≥0) • L2Filtration.ofLatticeElement T) + C * R * Real.log (2 * R) :=
    t3Impl.2 C x ((k : ℝ≥0) • L2Filtration.ofLatticeElement T) R hB hR hx hI hxR hIR
  have hlip : |ValuationSubringMvPolynomial.logInProof_2 d q p (x ⊞₂ (k : ℝ≥0) • L2Filtration.ofLatticeElement T) - ValuationSubringMvPolynomial.logInProof_2 d q Λ (x ⊞₂ (k : ℝ≥0) • L2Filtration.ofLatticeElement T)| ≤
      Real.log q * (radius (x ⊞₂ (k : ℝ≥0) • L2Filtration.ofLatticeElement T).shiftByNegFirstMoment * dist p Λ) :=
    (varArithmetic.exact.t2 A d q p Λ hp hΛ).2.1 _
  have hAbsLeIdentity := (abs_le.1 hlip).1
  have hxp : ValuationSubringMvPolynomial.logInProof_2 d q p x = ValuationSubringMvPolynomial.logInProof_2 d q Λ x + Real.log q * ((A.pl q).b x Λ - (A.pl q).b x p) := by
    unfold ValuationSubringMvPolynomial.logInProof_2; ring
  have e1 : radius (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment ≤ 1 := by
    simpa using FromColsSubTheory.rBound_2 (Ultralimits.InfLeSupIsModularLatticeTheory.ceilNonposCastOne (M := A.M) T)
  have hV : (x ⊞₂ (k : ℝ≥0) • L2Filtration.ofLatticeElement T).shiftByNegFirstMoment = x.shiftByNegFirstMoment ⊞₂ (k : ℝ≥0) • (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment := by
    rw [← negAddRevEq_2, L2Filtration.eqOrNeFieldSimpEq]
  have hv2Impl : radius (x ⊞₂ (k : ℝ≥0) • L2Filtration.ofLatticeElement T).shiftByNegFirstMoment ^ 2 =
      radius x.shiftByNegFirstMoment ^ 2 + (k : ℝ) ^ 2 * radius (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment ^ 2 + 2 * ((k : ℝ) * conePairing (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment x.shiftByNegFirstMoment) := by
    rw [hV, powEqMatrix, valuationIdentity_3, matrixIdentity_2, matrixIdentity x.shiftByNegFirstMoment, NNReal.coe_natCast, mul_pow]
  have hcs : conePairing (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment x.shiftByNegFirstMoment ≤ radius x.shiftByNegFirstMoment * radius (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment :=
    (le_abs_self _).trans ((matrixLeMul _ _).trans_eq (mul_comm _ _))
  set a := radius x.shiftByNegFirstMoment
  set v := radius (x ⊞₂ (k : ℝ≥0) • L2Filtration.ofLatticeElement T).shiftByNegFirstMoment
  set e := radius (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment
  set s := conePairing (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment x.shiftByNegFirstMoment
  have a0 : 0 ≤ a := valueNonneg _
  have v0 : 0 ≤ v := valueNonneg _
  have e0 : 0 ≤ e := valueNonneg _
  have mvPolynomialInProof : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have key := powBoundInProof_301 a0 v0 e0 e1 mvPolynomialInProof hδ hv2Impl (by rw [mul_comm]; exact hcs)
  have hMulLeMulOfNonnegLeftIdentity_17 := mul_le_mul_of_nonneg_left key hJImpl
  have hRangeNotMem := mul_le_mul_of_nonneg_left hLogEqHdist v0
  have hLamIdentity_2 : ValuationSubringMvPolynomial.logInProof_2 d q p x ≤ Y - J * a ^ 2 + δ * J * a := by linarith
  have hVleImpl : -ValuationSubringMvPolynomial.logInProof_2 d q p (x ⊞₂ (k : ℝ≥0) • L2Filtration.ofLatticeElement T) ≤ X + v * (J * (a + δ)) := by linarith
  have argumentInProof_22 : (k : ℝ) * ValuationSubringMvPolynomial.polynomialInProof_2 d q p T ≤
      ValuationSubringMvPolynomial.logInProof_2 d q p x - ValuationSubringMvPolynomial.logInProof_2 d q p (x ⊞₂ (k : ℝ≥0) • L2Filtration.ofLatticeElement T) + C * R * Real.log (2 * R) := by linarith
  linarith

end Arithmetic.E.RuleSystemTransfer
