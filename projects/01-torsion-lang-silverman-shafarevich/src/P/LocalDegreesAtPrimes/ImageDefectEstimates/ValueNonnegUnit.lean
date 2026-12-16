import P.LocalDegreesAtPrimes.ImageDefectEstimates.ArithmeticAllDegreesFormCondition
import P.LocalDegreesAtPrimes.ImageDefectEstimates.InjInjective

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod ArithmeticProofFramework.BinaryForms Arithmetic.AllDegreesForm.GaussianGeometryEstimates

namespace PrimesBelowCondition_2
variable {A : SubmoduleMaskElimMaskData}

private theorem relBound_16 {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k) {π : A.PrImpl} {E' : BinaryForms.Data (A.finrankBound π).M k} (h : E.ResCondition π E')
    (s q : A.idealMvPowerSeries) (e : ℕ) :
    RealValuedLattice.rel ((E'.sections e).map (monomialRow (π.finrankBound s, π.finrankBound q) e) : (A.finrankBound π).M.Sub Unit)
      (A.polynomialIdentity π ((E.sections e).map (monomialRow ((s : A.F), (q : A.F)) e))) ≤ FiniteMassSubmoduleSystem.rank (E'.sections e) - FiniteMassSubmoduleSystem.rank (E.sections e) := by
  have low := A.B.pairMatrix π (monomialRow (s, q) e) (E.sections e)
  rw [BinaryForms.matrixIdentity_69, mvPolynomialFractionRing, BinaryForms.matrixIdentity_69] at low
  refine (RealValuedLattice.relBound _ low).trans ?_
  rw [← FiniteMassSubmoduleSystem.relIdentity_4, ← A.B.finrankBoundPolynomialIdentity π (E.sections e),
    ← FiniteMassSubmoduleSystem.relEqSub (SubBigOperatorsTheory.DataResCondition.resBound E h e)]
  exact ENNReal.toReal_mono (FiniteMassSubmoduleSystem.relDistinct _ _) (MeasuredSubmoduleSystem.relBound_5 _ _ _ _)


private theorem extIffInt {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k) {π : A.PrImpl} {E' : BinaryForms.Data (A.finrankBound π).M k} (h : E.ResCondition π E')
    {s q : A.idealMvPowerSeries} (hs : E'.subalgebraMvPolynomial (π.finrankBound s, π.finrankBound q)) : E.subalgebraMvPolynomial ((s : A.F), (q : A.F)) := by
  refine ⟨fun h₀ => hs.1 ?_, fun v h₀ => hs.2 v ?_⟩
  · have h₁ : s = 0 := RingOfIntegers.coe_injective (by simpa using congrArg Prod.fst h₀)
    have h₂ : q = 0 := RingOfIntegers.coe_injective (by simpa using congrArg Prod.snd h₀)
    simp [h₁, h₂]
  have int : (E.existsIsUnitFactorial v 0 0 : A.idealMvPowerSeries) * s + (E.existsIsUnitFactorial v 0 1 : A.idealMvPowerSeries) * q = 0 := by
    apply RingOfIntegers.coe_injective
    simpa [BinaryForms.Data.natDegreeNeEval, E.cast v, intMatrixCast] using h₀
  simpa [BinaryForms.Data.natDegreeNeEval, h.1 v, intMatrixCast] using congrArg π.finrankBound int

private theorem distLeRange {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k) (π : A.PrImpl) (E' : BinaryForms.Data (A.finrankBound π).M k) (s q : A.idealMvPowerSeries)
    (h : E.ResCondition π E') (hs' : E'.subalgebraMvPolynomial (π.finrankBound s, π.finrankBound q)) :
    dist (A.resInProof π (E.ringHomBound ((s : A.F), (q : A.F)))) (E'.ringHomBound (π.finrankBound s, π.finrankBound q)) ^ 2 ≤
      4 * E.sumR * ∑ j ∈ Finset.range (2 * E.sumR), (FiniteMassSubmoduleSystem.rank (E'.sections (j + 1)) - FiniteMassSubmoduleSystem.rank (E.sections (j + 1))) := by
  have hp := extIffInt E h hs'
  have hCardLeR : E'.sumR = E.sumR := by rw [BinaryForms.Data.sumR, h.2.2, BinaryForms.Data.sumR]
  have hx : StepLogCondition (E'.ringHomBound (π.finrankBound s, π.finrankBound q)) 1 E.sumR :=
    supportMonomialIff.2 (hCardLeR ▸ E'.stepIdentityUnusedVariablesEq hs' ▸ E'.onePointInfty hs'.1)
  have hy : StepLogCondition (A.resInProof π (E.ringHomBound ((s : A.F), (q : A.F)))) 1 E.sumR :=
    supportMonomialIff.2 (SubmoduleMaskElimMaskData.supportMonomialRes π (E.stepIdentityUnusedVariablesEq hp ▸ E.onePointInfty hp.1))
  have mean : (E'.ringHomBound (π.finrankBound s, π.finrankBound q)).firstMoment = (A.resInProof π (E.ringHomBound ((s : A.F), (q : A.F)))).firstMoment := by
    rw [SubmoduleMaskElimMaskData.resIdentity_2, ← E.stepIdentityUnusedVariablesEq hp, ← E'.stepIdentityUnusedVariablesEq hs', E.sumIdentity_3 hp.1, E'.sumIdentity_3 hs'.1]
    exact Finset.sum_congr rfl fun v _ => by rw [h.2.1 v]; exact SubmoduleMaskElimMaskData.resIdentity_2 π (E.z v)
  have l1 : ∫ a, RealValuedLattice.rel ((E'.ringHomBound (π.finrankBound s, π.finrankBound q)).step a)
      ((A.resInProof π (E.ringHomBound ((s : A.F), (q : A.F)))).step a) ≤
      ∑ j ∈ Finset.range (2 * E.sumR), (FiniteMassSubmoduleSystem.rank (E'.sections (j + 1)) - FiniteMassSubmoduleSystem.rank (E.sections (j + 1))) := by
    rw [integralEqIoc one_pos (r := E.sumR) (fun a => by rw [← hx.1, ← hy.1])
      (fun a ha => RealValuedLattice.relEqZero (by rw [hy.existsComputableEffectiveCase.low a (mul_one (E.sumR : ℝ) ▸ ha)]; exact le_top))
      (fun a ha => RealValuedLattice.relEqZero (by rw [hx.2.2 a (mul_one (E.sumR : ℝ) ▸ ha)]; exact bot_le))]
    simp only [one_mul, mul_one]
    rw [RedDisjointEmptyLeftTheory.iocEqRange _ fun a => RealValuedLattice.rel ((E'.ringHomBound (π.finrankBound s, π.finrankBound q)).step a)
      ((A.resInProof π (E.ringHomBound ((s : A.F), (q : A.F)))).step a)]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [SubmoduleMaskElimMaskData.resEqRed, RedDisjointEmptyLeftTheory.stepEqAdd E.toData hp, ← hCardLeR, RedDisjointEmptyLeftTheory.stepEqAdd E' hs']
    exact relBound_16 E h s q _
  have law := (L2Filtration.distLeMeasure hx.existsComputableEffectiveCase hy.existsComputableEffectiveCase).1
  rw [L2Filtration.measureEqRel mean, dist_comm] at law
  nlinarith [mul_le_mul_of_nonneg_left l1 (E.sumR.cast_nonneg (α := ℝ))]

private theorem matrixMatrixIdentityEq {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ} (D : BinaryForms.Data M k) (p : K × K) {c : K}
    (hc : c ≠ 0) (hp : D.subalgebraMvPolynomial p) : D.subalgebraMvPolynomial (c • p) ∧ D.ringHomBound (c • p) = D.ringHomBound p := by
  have off : D.subalgebraMvPolynomial (c • p) := by
    refine ⟨smul_ne_zero hc hp.1, fun v h' => hp.2 v ?_⟩
    simp only [BinaryForms.Data.natDegreeNeEval, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h' ⊢
    have : c * (D.g v 0 0 * p.1 + D.g v 0 1 * p.2) = 0 := by rw [← h']; ring
    exact (mul_eq_zero.1 this).resolve_left hc
  refine ⟨off, ?_⟩
  rw [← D.stepIdentityUnusedVariablesEq off, ← D.stepIdentityUnusedVariablesEq hp]
  exact L2Filtration.ext (funext fun a => (D.saturatedHull (D.sectionCoeffCountAt a)).matrixMatrixIdentityEq p hc)

end PrimesBelowCondition_2
open PrimesBelowCondition_2

theorem valueNonnegUnit_2 : PrimesBelowCondition_2 := by
  intro A k R H N z C
  have rr : (C.E.sumR : ℝ) = k * R := by exact_mod_cast PrimesBelowCondition.rangeInclusionCast C
  refine ⟨PrimesBelowCondition.integralIdentityCoeffIdentity C.E, PrimesBelowCondition.imageSubsetLhs C.E,
    ⟨PrimesBelowCondition.valueNonneg_65 SubBigOperatorsTheory.subNonnegTransGe C.E, PrimesBelowCondition.sumLeDim SubBigOperatorsTheory.subNonnegTransGe C.E⟩,
    ⟨PrimesBelowCondition.valueNonneg_130 C.E, fun t => ?_⟩, fun P s Q σ hP hQ hσ unit => ?_⟩
  · refine (PrimesBelowCondition.logBound_128 SubBigOperatorsTheory.arithmeticAllDegreesForm_18 C.E t).trans ?_
    have hz : ∀ v, C.E.z v = z v := C.lab
    simp only [hz, C.diteEqLeftConstEq, rr, logInProof_6]
    have kroneckerMapEqTrace : (0 : ℝ) ≤ k * R := by positivity
    have L : 0 ≤ Real.log (2 * H * (k * R)) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * (k * R))
    have : 90 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) ≤ 2000 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) L
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * (k * R))
    nlinarith
  obtain ⟨hex, inj⟩ := SubBigOperatorsTheory.pairwiseSubDivisibility A C P hP
  have hE := hex.choose_spec
  have hFinrankBoundEqPair : P.finrankBound (Q : A.idealMvPowerSeries) = (Q : AlgebraicClosureZMod P.1) := by simp [Pair.finrankBound]
  have hc : (Q : AlgebraicClosureZMod P.1) ≠ 0 := by
    have := (hQ.map (WittVector.constantCoeff (p := P.1))).ne_zero
    simpa using this
  have hFinrankBoundEqCoeff_2 : P.finrankBound s = (Q : AlgebraicClosureZMod P.1) * σ.coeff 0 := by
    show WittVector.constantCoeff (P.2 s) = _
    rw [← hσ, map_mul, map_natCast]
    rfl
  have hPowIdentity_337 : (Q : AlgebraicClosureZMod P.1) ^ ((P.1 : ℕ) - 2) * (Q : AlgebraicClosureZMod P.1) = 1 := by
    have := Fact.mk P.1.2
    have hz : (Q : ZMod P.1) ≠ 0 := by
      intro h
      apply hc
      rw [← map_natCast (algebraMap (ZMod P.1) (AlgebraicClosureZMod P.1)), h, map_zero]
    have two := P.1.2.two_le
    rw [← pow_succ, show (P.1 : ℕ) - 2 + 1 = (P.1 : ℕ) - 1 by omega,
      ← map_natCast (algebraMap (ZMod P.1) (AlgebraicClosureZMod P.1)), ← map_pow, ZMod.pow_card_sub_one_eq_one hz, map_one]
  set s' : A.idealMvPowerSeries := ((Q ^ ((P.1 : ℕ) - 2) : ℕ) : A.idealMvPowerSeries) * s with hsInProof_2
  have hFinrankBoundEqCoeff : P.finrankBound s' = σ.coeff 0 := by
    rw [hsInProof_2, map_mul, map_natCast, hFinrankBoundEqCoeff_2, Nat.cast_pow, ← mul_assoc, hPowIdentity_337, one_mul]
  have hTopIdentity_4 : hex.choose.subalgebraMvPolynomial (P.finrankBound s', 1) := by
    refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
    have hu := ((unit v).map (WittVector.constantCoeff (p := P.1))).ne_zero
    rw [map_sub, map_intCast] at hu
    change σ.coeff 0 - _ ≠ 0 at hu
    simpa [BinaryForms.Data.natDegreeNeEval, hE.1 v, C.existsIsUnitFactorial v, PrimesMassTheory.existsIdealMvPolynomial, hFinrankBoundEqCoeff, sub_eq_add_neg] using hu
  have hptImpl : (P.finrankBound s, P.finrankBound (Q : A.idealMvPowerSeries)) = (Q : AlgebraicClosureZMod P.1) • (P.finrankBound s', (1 : AlgebraicClosureZMod P.1)) := by
    rw [hFinrankBoundEqCoeff, hFinrankBoundEqCoeff_2, hFinrankBoundEqPair]
    simp [Prod.smul_mk]
  obtain ⟨hCanonicalHeightsFinrankBound, canonicalHeights_26⟩ := matrixMatrixIdentityEq hex.choose (P.finrankBound s', 1) hc hTopIdentity_4
  rw [← hptImpl] at hCanonicalHeightsFinrankBound canonicalHeights_26
  have d := distLeRange C.E P hex.choose s (Q : A.idealMvPowerSeries) hE hCanonicalHeightsFinrankBound
  have hres : onePointSubfield_2 σ = onePointSubfield_2 (P.2 s') := by
    simp only [onePointSubfield_2]
    rw [← hFinrankBoundEqCoeff]
    rfl
  have powLeDist := SubBigOperatorsTheory.injInjective_2 A C P hex.choose s' hE inj hTopIdentity_4
  rw [hres, powLeDist, ← canonicalHeights_26, PrimesBelowCondition.rangeIdentity_46 C.E hex, ← rr]
  simpa [arithmeticAllDegreesForm_2] using d

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
