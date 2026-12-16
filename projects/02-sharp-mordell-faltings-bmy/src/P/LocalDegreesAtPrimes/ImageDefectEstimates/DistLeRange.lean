import P.LocalDegreesAtPrimes.ImageDefectEstimates.DataResCondition

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod ArithmeticProofFramework.BinaryForms

namespace DataResCondition
variable {A : SubmoduleMaskElimMaskData}

theorem redBound (π : A.PrImpl) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.idealMvPowerSeries) (S : A.M.Sub κ) :
    A.B.red π (S.comap (mvPolynomialFractionRing t)) ≤ (A.B.red π S).comap (t.map π.finrankBound) := by
  rw [← SubmoduleSystem.Sub.comapSubmoduleIff_3]
  exact (A.B.pairMatrix π t _).trans ((A.B.red π).monotone (SubmoduleSystem.Sub.comapSubmoduleLeB _ _))

theorem redLeLam (π : A.PrImpl) {k : ℕ} (z : Fin k → A.M.F) (R : Fin k → ℕ) :
    A.B.red π (RedDisjointEmptyLeftTheory.lam z R) ≤ RedDisjointEmptyLeftTheory.lam (fun v => A.resInProof π (z v)) R := by
  refine le_iInf fun j => ((A.B.red π).monotone (iInf_le _ j)).trans ?_
  have h := redBound π (fun (_ : Unit) i => if i = j then (1 : A.idealMvPowerSeries) else 0) ((z j.1).step (R j.1 - j.2))
  have e₁ : mvPolynomialFractionRing (fun (_ : Unit) i => if i = j then (1 : A.idealMvPowerSeries) else 0) = fun _ i => if i = j then 1 else 0 := by
    ext _ i
    by_cases hi : i = j <;> simp [mvPolynomialFractionRing, Matrix.map, hi]
  have e₂ : Matrix.map (fun (_ : Unit) i => if i = j then (1 : A.idealMvPowerSeries) else 0) π.finrankBound =
      fun _ i => if i = j then 1 else 0 := by
    ext _ i
    by_cases hi : i = j <;> simp [Matrix.map, hi]
  rw [e₁, e₂] at h
  convert h using 2 <;> congr 1 <;> funext _ i <;> congr

theorem resBound {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k) {π : A.PrImpl} {E' : BinaryForms.Data (A.finrankBound π).M k} (h : E.ResCondition π E') (e : ℕ) :
    A.B.red π (E.sections e) ≤ E'.sections e := by
  rw [RedDisjointEmptyLeftTheory.lamIdentity_7 E.toData E.cast E.one, RedDisjointEmptyLeftTheory.lamIdentity_7 E' h.1 E.one, h.2.2, funext h.2.1]
  have h₁ := redBound π (intMatrixCast A.idealMvPowerSeries (RedDisjointEmptyLeftTheory.co E.existsIsUnitFactorial E.R e)) (RedDisjointEmptyLeftTheory.lam E.z E.R)
  have e₁ : mvPolynomialFractionRing (intMatrixCast A.idealMvPowerSeries (RedDisjointEmptyLeftTheory.co E.existsIsUnitFactorial E.R e)) = intMatrixCast A.F (RedDisjointEmptyLeftTheory.co E.existsIsUnitFactorial E.R e) := by
    ext i j
    simp [mvPolynomialFractionRing, intMatrixCast]
  have e₂ : (intMatrixCast A.idealMvPowerSeries (RedDisjointEmptyLeftTheory.co E.existsIsUnitFactorial E.R e)).map π.finrankBound = intMatrixCast _ (RedDisjointEmptyLeftTheory.co E.existsIsUnitFactorial E.R e) := by
    ext i j
    simp [intMatrixCast]
  rw [e₁, e₂] at h₁
  exact h₁.trans (SubmoduleSystem.Sub.monotoneSetoid _ (redLeLam π E.z E.R))

theorem relBound_16 {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k) {π : A.PrImpl} {E' : BinaryForms.Data (A.finrankBound π).M k} (h : E.ResCondition π E') (s : A.idealMvPowerSeries)
    (e : ℕ) :
    RealValuedLattice.rel ((E'.sections e).map (monomialRow (π.finrankBound s, 1) e) : (A.finrankBound π).M.Sub Unit)
      (A.polynomialIdentity π ((E.sections e).map (monomialRow ((s : A.F), 1) e))) ≤ FiniteMassSubmoduleSystem.rank (E'.sections e) - FiniteMassSubmoduleSystem.rank (E.sections e) := by
  have low := A.B.pairMatrix π (monomialRow (s, 1) e) (E.sections e)
  rw [BinaryForms.matrixIdentity_69, mvPolynomialFractionRing, BinaryForms.matrixIdentity_69, map_one, map_one] at low
  refine (RealValuedLattice.relBound _ low).trans ?_
  rw [← FiniteMassSubmoduleSystem.relIdentity_4, ← A.B.finrankBoundPolynomialIdentity π (E.sections e), ← FiniteMassSubmoduleSystem.relEqSub (resBound E h e)]
  exact ENNReal.toReal_mono (FiniteMassSubmoduleSystem.relDistinct _ _) (MeasuredSubmoduleSystem.relBound_5 _ _ _ _)

theorem existsMvPolynomialAeval {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k) {π : A.PrImpl} {E' : BinaryForms.Data (A.finrankBound π).M k} (h : E.ResCondition π E') {s : A.idealMvPowerSeries}
    (hs : E'.subalgebraMvPolynomial (π.finrankBound s, 1)) : E.subalgebraMvPolynomial ((s : A.F), 1) := by
  refine ⟨fun h₀ => one_ne_zero (congrArg Prod.snd h₀), fun v h₀ => hs.2 v ?_⟩
  have int : (E.existsIsUnitFactorial v 0 0 : A.idealMvPowerSeries) * s + (E.existsIsUnitFactorial v 0 1 : A.idealMvPowerSeries) = 0 := by
    apply RingOfIntegers.coe_injective
    simpa [BinaryForms.Data.natDegreeNeEval, E.cast v, intMatrixCast] using h₀
  simpa [BinaryForms.Data.natDegreeNeEval, h.1 v, intMatrixCast] using congrArg π.finrankBound int

end DataResCondition

open DataResCondition in
theorem distLeRange : DataResCondition := by
  intro A k E π E' s h hs'
  have hp := existsMvPolynomialAeval E h hs'
  have hCardLeR : E'.sumR = E.sumR := by rw [BinaryForms.Data.sumR, h.2.2, BinaryForms.Data.sumR]
  have hx : StepLogCondition (E'.ringHomBound (π.finrankBound s, 1)) 1 E.sumR :=
    supportMonomialIff.2 (hCardLeR ▸ E'.stepIdentityUnusedVariablesEq hs' ▸ E'.onePointInfty hs'.1)
  have hy : StepLogCondition (A.resInProof π (E.ringHomBound ((s : A.F), 1))) 1 E.sumR :=
    supportMonomialIff.2 (SubmoduleMaskElimMaskData.supportMonomialRes π (E.stepIdentityUnusedVariablesEq hp ▸ E.onePointInfty hp.1))
  have mean : (E'.ringHomBound (π.finrankBound s, 1)).firstMoment = (A.resInProof π (E.ringHomBound ((s : A.F), 1))).firstMoment := by
    rw [SubmoduleMaskElimMaskData.resIdentity_2, ← E.stepIdentityUnusedVariablesEq hp, ← E'.stepIdentityUnusedVariablesEq hs', E.sumIdentity_3 hp.1, E'.sumIdentity_3 hs'.1]
    exact Finset.sum_congr rfl fun v _ => by rw [h.2.1 v]; exact SubmoduleMaskElimMaskData.resIdentity_2 π (E.z v)
  have l1 : ∫ a, RealValuedLattice.rel ((E'.ringHomBound (π.finrankBound s, 1)).step a) ((A.resInProof π (E.ringHomBound ((s : A.F), 1))).step a) ≤
      ∑ j ∈ Finset.range (2 * E.sumR), (FiniteMassSubmoduleSystem.rank (E'.sections (j + 1)) - FiniteMassSubmoduleSystem.rank (E.sections (j + 1))) := by
    rw [integralEqIoc one_pos (r := E.sumR) (fun a => by rw [← hx.1, ← hy.1])
      (fun a ha => RealValuedLattice.relEqZero (by rw [hy.existsComputableEffectiveCase.low a (mul_one (E.sumR : ℝ) ▸ ha)]; exact le_top))
      (fun a ha => RealValuedLattice.relEqZero (by rw [hx.2.2 a (mul_one (E.sumR : ℝ) ▸ ha)]; exact bot_le))]
    simp only [one_mul, mul_one]
    rw [RedDisjointEmptyLeftTheory.iocEqRange _
      fun a => RealValuedLattice.rel ((E'.ringHomBound (π.finrankBound s, 1)).step a) ((A.resInProof π (E.ringHomBound ((s : A.F), 1))).step a)]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [SubmoduleMaskElimMaskData.resEqRed, RedDisjointEmptyLeftTheory.stepEqAdd E.toData hp, ← hCardLeR, RedDisjointEmptyLeftTheory.stepEqAdd E' hs']
    exact relBound_16 E h s _
  have law := (L2Filtration.distLeMeasure hx.existsComputableEffectiveCase hy.existsComputableEffectiveCase).1
  rw [L2Filtration.measureEqRel mean, dist_comm] at law
  nlinarith [mul_le_mul_of_nonneg_left l1 (E.sumR.cast_nonneg (α := ℝ))]

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory
