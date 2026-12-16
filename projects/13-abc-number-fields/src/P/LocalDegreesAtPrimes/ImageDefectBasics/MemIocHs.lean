import P.LocalDegreesAtPrimes.ImageDefectBasics.ArithmeticAllDegreesFormCondition
import P.LocalDegreesAtPrimes.ImageDefectBasics.InjInjective2
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SupportMonomialEq
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.WithBotHomogenize
import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.Matrix

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod ArithmeticProofFramework.BinaryForms
  Arithmetic.AllDegreesForm.GaussianGeometryEstimates

namespace PrimesBelowCondition_2
variable {A : SubmoduleMaskElimMaskData}

private theorem relBound_16 {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k) {π : A.PrImpl} {E' : BinaryForms.Data (A.finrankBound π).M k}
    (h : E.ResCondition π E')
    (s q : A.idealMvPowerSeries) (e : ℕ) :
    RealValuedLattice.rel ((E'.sections e).map (monomialRow (π.finrankBound s, π.finrankBound q) e) : (A.finrankBound π).M.Sub Unit)
      (A.polynomialIdentity π ((E.sections e).map (monomialRow ((s : A.F), (q : A.F)) e))) ≤
          FiniteMassSubmoduleSystem.rank (E'.sections e) - FiniteMassSubmoduleSystem.rank (E.sections e) := by
  have low := A.B.pairMatrix π (monomialRow (s, q) e) (E.sections e)
  rw [BinaryForms.matrixIdentity_69, mvPolynomialFractionRing, BinaryForms.matrixIdentity_69] at low
  refine (RealValuedLattice.relBound _ low).trans ?_
  rw [← FiniteMassSubmoduleSystem.relIdentity_4, ← A.B.finrankBoundPolynomialIdentity π (E.sections e),
    ← FiniteMassSubmoduleSystem.relEqSub (SubBigOperatorsTheory.DataResCondition.resBound E h e)]
  exact ENNReal.toReal_mono (FiniteMassSubmoduleSystem.relDistinct _ _) (MeasuredSubmoduleSystem.relBound_5 _ _ _ _)

private theorem extIffInt {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k) {π : A.PrImpl} {E' : BinaryForms.Data (A.finrankBound π).M k}
    (h : E.ResCondition π E')
    {s q : A.idealMvPowerSeries} (hs : E'.subalgebraMvPolynomial (π.finrankBound s, π.finrankBound q)) : E.subalgebraMvPolynomial ((s : A.F), (q : A.F)) := by
  refine ⟨fun h₀ => hs.1 ?_, fun v h₀ => hs.2 v ?_⟩
  · have h₁ : s = 0 := RingOfIntegers.coe_injective (by simpa using congrArg Prod.fst h₀)
    have h₂ : q = 0 := RingOfIntegers.coe_injective (by simpa using congrArg Prod.snd h₀)
    simp [h₁, h₂]
  have int : (E.existsIsUnitFactorial v 0 0 : A.idealMvPowerSeries) * s + (E.existsIsUnitFactorial v 0 1 : A.idealMvPowerSeries) * q = 0 := by
    apply RingOfIntegers.coe_injective
    simpa [BinaryForms.Data.natDegreeNeEval, E.cast v, intMatrixCast] using h₀
  simpa [BinaryForms.Data.natDegreeNeEval, h.1 v, intMatrixCast] using congrArg π.finrankBound int

private theorem distLeRange {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k) (π : A.PrImpl) (E' : BinaryForms.Data (A.finrankBound π).M k)
    (s q : A.idealMvPowerSeries)
    (h : E.ResCondition π E') (hs' : E'.subalgebraMvPolynomial (π.finrankBound s, π.finrankBound q)) :
    dist (A.resInProof π (E.ringHomBound ((s : A.F), (q : A.F)))) (E'.ringHomBound (π.finrankBound s, π.finrankBound q)) ^ 2 ≤
      4 * E.sumR * ∑ j ∈ Finset.range (2 * E.sumR),
          (FiniteMassSubmoduleSystem.rank (E'.sections (j + 1)) - FiniteMassSubmoduleSystem.rank (E.sections (j + 1))) := by
  have hp := extIffInt E h hs'
  have hCardLeR : E'.sumR = E.sumR := by rw [BinaryForms.Data.sumR, h.2.2, BinaryForms.Data.sumR]
  have hx : StepLogCondition (E'.ringHomBound (π.finrankBound s, π.finrankBound q)) 1 E.sumR :=
    supportMonomialIff.2 (hCardLeR ▸ E'.stepIdentityUnusedVariablesEq hs' ▸ E'.onePointInfty hs'.1)
  have hy : StepLogCondition (A.resInProof π (E.ringHomBound ((s : A.F), (q : A.F)))) 1 E.sumR :=
    supportMonomialIff.2 (SubmoduleMaskElimMaskData.supportMonomialRes π (E.stepIdentityUnusedVariablesEq hp ▸ E.onePointInfty hp.1))
  have mean : (E'.ringHomBound (π.finrankBound s, π.finrankBound q)).firstMoment =
      (A.resInProof π (E.ringHomBound ((s : A.F), (q : A.F)))).firstMoment := by
    rw [SubmoduleMaskElimMaskData.resIdentity_2, ← E.stepIdentityUnusedVariablesEq hp, ← E'.stepIdentityUnusedVariablesEq hs', E.sumIdentity_3 hp.1, E'.sumIdentity_3 hs'.1]
    exact Finset.sum_congr rfl fun v _ => by rw [h.2.1 v]; exact SubmoduleMaskElimMaskData.resIdentity_2 π (E.z v)
  have l1 : ∫ a, RealValuedLattice.rel ((E'.ringHomBound (π.finrankBound s, π.finrankBound q)).step a)
      ((A.resInProof π (E.ringHomBound ((s : A.F), (q : A.F)))).step a) ≤
      ∑ j ∈ Finset.range (2 * E.sumR), (FiniteMassSubmoduleSystem.rank (E'.sections (j + 1)) - FiniteMassSubmoduleSystem.rank (E.sections (j + 1))) := by
    rw [integralEqIoc one_pos (r := E.sumR) (fun a => by rw [← hx.1, ← hy.1])
      (fun a ha => RealValuedLattice.relEqZero (by rw [hy.existsComputableEffectiveCase.low a (mul_one (E.sumR : ℝ) ▸ ha)]; exact
                                          le_top))
      (fun a ha => RealValuedLattice.relEqZero (by rw [hx.2.2 a (mul_one (E.sumR : ℝ) ▸ ha)]; exact bot_le))]
    simp only [one_mul, mul_one]
    rw [RedDisjointEmptyLeftTheory.iocEqRange _ fun a => RealValuedLattice.rel ((E'.ringHomBound (π.finrankBound s, π.finrankBound q)).step a)
      ((A.resInProof π (E.ringHomBound ((s : A.F), (q : A.F)))).step a)]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [SubmoduleMaskElimMaskData.resEqRed, RedDisjointEmptyLeftTheory.stepEqAdd E.toData hp, ← hCardLeR,
        RedDisjointEmptyLeftTheory.stepEqAdd E' hs']
    exact relBound_16 E h s q _
  have law := (L2Filtration.distLeMeasure hx.existsComputableEffectiveCase hy.existsComputableEffectiveCase).1
  rw [L2Filtration.measureEqRel mean, dist_comm] at law
  nlinarith [mul_le_mul_of_nonneg_left l1 (E.sumR.cast_nonneg (α := ℝ))]

private theorem matrixMatrixIdentityEq {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ}
    (D : BinaryForms.Data M k) (p : K × K) {c : K}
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
    ⟨PrimesBelowCondition.valueNonneg_65 SubBigOperatorsTheory.subNonnegTransGe C.E,
        PrimesBelowCondition.sumLeDim SubBigOperatorsTheory.subNonnegTransGe C.E⟩,
    ⟨PrimesBelowCondition.valueNonneg_130 C.E, fun t => ?_⟩, fun P s Q σ hP hQ hσ unit => ?_⟩
  · refine (PrimesBelowCondition.logBound_128 SubBigOperatorsTheory.arithmeticAllDegreesForm_18 C.E t).trans ?_
    have hz : ∀ v, C.E.z v = z v := C.lab
    simp only [hz, C.diteEqLeftConstEq, rr, logInProof_6]
    have kroneckerMapEqTrace : (0 : ℝ) ≤ k * R := by positivity
    have L : 0 ≤ Real.log (2 * H * (k * R)) := by
      exact_mod_cast Real.log_natCast_nonneg (2 * H * (k * R))
    have : 90 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) ≤
        2000 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) :=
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
      ← map_natCast (algebraMap (ZMod P.1) (AlgebraicClosureZMod P.1)), ← map_pow, ZMod.pow_card_sub_one_eq_one hz,
          map_one]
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

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard

namespace SubmoduleSystemSubCondition_3
variable {A : SubmoduleMaskElimMaskData} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F}

theorem algebraMapIdentity_21 (C : A.MvPolynomialPolynomialConstBallData k R H N z) (v : Fin k) (a b : A.F) : C.E.natDegreeNeEval v (a, b) =
    a - (N v : A.F) * b := by
  simp [BinaryForms.Data.natDegreeNeEval, C.E.cast v, C.existsIsUnitFactorial v, intMatrixCast, PrimesMassTheory.existsIdealMvPolynomial]
  ring

theorem existsMvPolynomialAeval (C : A.MvPolynomialPolynomialConstBallData k R H N z) {s : A.idealMvPowerSeries} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q) :
    C.E.subalgebraMvPolynomial ((s : A.F), (Q : A.F)) := by
  refine ⟨fun h => (Nat.cast_ne_zero.2 hQ.ne') (congrArg Prod.snd h), fun v => ?_⟩
  rw [algebraMapIdentity_21, sub_ne_zero]
  exact fun h => hs v (RingOfIntegers.coe_injective (by simpa using h))

theorem extIffLinearCombination (C : A.MvPolynomialPolynomialConstBallData k R H N z) {a b : A.F} (hp : C.E.subalgebraMvPolynomial (a, b)) : C.E.subalgebraMvPolynomial (-a, -b) := by
  refine ⟨fun h => hp.1 ?_, fun v h => hp.2 v ?_⟩
  · simpa [Prod.ext_iff] using h
  · rw [algebraMapIdentity_21] at h ⊢
    linear_combination -h

theorem mulIdentity_120 (C : A.MvPolynomialPolynomialConstBallData k R H N z) : C.E.sumR = k * R := by simp [BinaryForms.Data.sumR, C.range]

theorem supportMonomialIdentity_22 (s : A.idealMvPowerSeries) (Q e : ℕ) :
    mvPolynomialFractionRing (BinaryForms.monomialRow (s, (Q : A.idealMvPowerSeries)) e) = BinaryForms.monomialRow ((s : A.F), (Q : A.F)) e := by
  rw [mvPolynomialFractionRing, BinaryForms.matrixIdentity_69]
  simp

theorem supportMonomialIdentity_15 (s : A.idealMvPowerSeries) (Q e : ℕ) :
    mvPolynomialFractionRing (BinaryForms.linearMulMatrix (Q : A.idealMvPowerSeries) (-s) e) = BinaryForms.linearMulMatrix (Q : A.F) (-(s : A.F)) e := by
  rw [mvPolynomialFractionRing, BinaryForms.matrixIdentity_130]
  simp

theorem fin (C : A.MvPolynomialPolynomialConstBallData k R H N z) {p : A.F × A.F} (hp : C.E.subalgebraMvPolynomial p) : A.RangeStepCondition (C.E.ringHomBound p) := by
  rw [← C.E.stepIdentityUnusedVariablesEq hp]
  refine ⟨(C.E.rangeGtIsSaturated.image (·.fiber p)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩),
      fun a => ?_⟩
  rw [BinaryForms.Data.stepIdentity_4, C.E.isSaturatedIdentity _ hp.1]
  exact SubmoduleSystem.GeneratedBy.map _ (C.E.submoduleSystem_2 (fun v => (C.E.fin v).2) _ _).1

theorem mulGeValuation (C : A.MvPolynomialPolynomialConstBallData k R H N z) {p : A.F × A.F} (hp : C.E.subalgebraMvPolynomial p) :
    BinaryForms.IsIntegerStepWithin (C.E.ringHomBound p) (k * R) := by
  rw [← C.E.stepIdentityUnusedVariablesEq hp, ← mulIdentity_120 C]
  exact C.E.onePointInfty hp.1

theorem eNNRealLeBall (C : A.MvPolynomialPolynomialConstBallData k R H N z) {p : A.F × A.F} (hp : C.E.subalgebraMvPolynomial p) : (C.E.ringHomBound p).firstMoment = ∑ v,
    (z v).firstMoment := by
  rw [← C.E.stepIdentityUnusedVariablesEq hp, C.E.sumIdentity_3 hp.1]
  simp [C.lab]

theorem idealEqRingHom (C : A.MvPolynomialPolynomialConstBallData k R H N z) {s : A.idealMvPowerSeries} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q)
    (j : ℕ) :
    C.E.sections (j + 1) ⊓ SubmoduleSystem.Sub.comap (mvPolynomialFractionRing (BinaryForms.monomialRow (s, (Q : A.idealMvPowerSeries)) (j + 1))) (⊥ : A.M.Sub Unit) =
      (C.E.sections j).map (mvPolynomialFractionRing (BinaryForms.linearMulMatrix (Q : A.idealMvPowerSeries) (-s) j)) := by
  have hp := existsMvPolynomialAeval C hs hQ
  rw [supportMonomialIdentity_22, supportMonomialIdentity_15, BinaryForms.submoduleSystemSub_2 hp.1, ← C.E.comapSubmoduleIdentity_5 (extIffLinearCombination C hp) j,
      SubmoduleSystem.Sub.comapSubmoduleEqSub,
    inf_comm]

theorem supportMonomialEqStep (C : A.MvPolynomialPolynomialConstBallData k R H N z) {s : A.idealMvPowerSeries} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q)
    (j : ℕ) :
    (C.E.sections (j + 1)).map (mvPolynomialFractionRing (BinaryForms.monomialRow (s, (Q : A.idealMvPowerSeries)) (j + 1))) =
      (arithmeticAllDegreesForm_2 C s Q).step ((k * R : ℕ) - (j : ℝ)) := by
  have hp := existsMvPolynomialAeval C hs hQ
  have idx : C.E.sectionCoeffCountAt ((k * R : ℕ) - (j : ℝ)) = j + 1 := by
    rw [BinaryForms.Data.sectionCoeffCountAt, mulIdentity_120, show ((k * R : ℕ) - j : ℝ) = ((k * R - j : ℤ) : ℝ) by push_cast; ring,
      Int.ceil_intCast]
    omega
  rw [arithmeticAllDegreesForm_2, C.E.stepEqComapDistinct hp, supportMonomialIdentity_22]
  exact congrArg (fun e => (C.E.sections e).map (BinaryForms.monomialRow ((s : A.F), (Q : A.F)) e)) idx.symm

private theorem rangeIdentity_26 (a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, a i = ∑ i ∈ Finset.range n, (n - 1 - i) * a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, ← Finset.sum_add_distrib]
    push_cast
    rw [show (n + 1 - 1 - n : ℝ) = 0 by ring, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem rangeEqPow_10 (C : A.MvPolynomialPolynomialConstBallData k R H N z) {p : A.F × A.F} (hp : C.E.subalgebraMvPolynomial p) :
    ∑ j ∈ Finset.range (2 * (k * R)), (FiniteMassSubmoduleSystem.rank (C.E.sections j) - j * FiniteMassSubmoduleSystem.rank
        ((C.E.ringHomBound p).step ((k * R : ℕ) - (j : ℝ)))) =
      radius (C.E.ringHomBound p) ^ 2 - (k * R : ℝ) ^ 2 := by
  simp only [C.E.rangeIdentity_12 hp.1, C.E.stepIdentityUnusedVariablesEq hp, mulIdentity_120 C]
  rw [(mulGeValuation C hp).powEqFinrank, A.eNNRealLeMetric, mul_one, Finset.sum_sub_distrib, rangeIdentity_26,
      ← Finset.sum_sub_distrib]
  push_cast
  rw [add_sub_cancel_left]
  exact Finset.sum_congr rfl fun i _ => by ring

end SubmoduleSystemSubCondition_3

theorem finInProof_8 : SubmoduleSystemSubCondition_3 := fun _ _ _ _ _ _ C _ _ hs hQ =>
  have hp := SubmoduleSystemSubCondition_3.existsMvPolynomialAeval C hs hQ
  ⟨SubmoduleSystemSubCondition_3.fin C hp, SubmoduleSystemSubCondition_3.mulGeValuation C hp, SubmoduleSystemSubCondition_3.eNNRealLeBall C hp,
    fun j => ⟨SubmoduleSystemSubCondition_3.idealEqRingHom C hs hQ j, SubmoduleSystemSubCondition_3.supportMonomialEqStep C hs hQ j⟩, SubmoduleSystemSubCondition_3.rangeEqPow_10 C hp⟩

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

end

section

open Polynomial Matrix

namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

open ArithmeticProofFramework.BinaryForms

private theorem matrixIdentity_674 {R : Type} [CommRing R] (g : Matrix (Fin 2) (Fin 2) R)
    (α β : R) (e : ℕ) :
    symPowMatrix g (e + 1) * linearMulMatrix α β e =
      linearMulMatrix (α * g 0 0 + β * g 1 0) (α * g 0 1 + β * g 1 1) e * symPowMatrix g e := by
  have hl : C (α * g 0 0 + β * g 1 0) * X + C (α * g 0 1 + β * g 1 1) =
      C α * rowPolynomial g 0 + C β * rowPolynomial g 1 := by
    simp only [rowPolynomial, map_add, map_mul]
    ring
  ext i j
  have hc : (polyMulMatrix (C α * rowPolynomial g 0 + C β * rowPolynomial g 1) e (e + 1) * symPowMatrix g e) i j =
      (polyMulMatrix (C α * rowPolynomial g 0 + C β * rowPolynomial g 1) e (e + 1) *ᵥ
        ValInjValAddNatTheory.prodGt e (rowPolynomial g 0 ^ (j : ℕ) * rowPolynomial g 1 ^ (e - 1 - j))) i := rfl
  have h₁ : e + 1 - 1 - (j + 1) = e - 1 - j := by omega
  have h₂ : e + 1 - 1 - j = e - 1 - j + 1 := by omega
  rw [matrixIdentity_30 (α * g 0 0 + β * g 1 0), hl, hc,
    ValInjValAddNatTheory.matrixEqProdGt _ (ValInjValAddNatTheory.matrixMatrixLtE g j), supportMonomialEqSucc]
  simp only [symPowMatrix, ValInjValAddNatTheory.prodGt, Fin.val_succ, Fin.val_castSucc, h₁, h₂,
      ← coeff_mul_C, ← coeff_add]
  exact congrArg (coeff · i) (by ring)

theorem matrixMatrix_7 : IsCoprimeMatrixCondition := by
  intro R _ s Q hSMemQ
  obtain ⟨u, v, huv⟩ := hSMemQ
  refine ⟨fun e => symPowMatrix !![v, s; -u, Q] e, fun e => symPowMatrix !![Q, -s; u, v] e, fun e =>
      ⟨?_, ?_, ?_⟩⟩
  · have hg : !![v, s; -u, Q] * !![Q, -s; u, v] = (1 : Matrix (Fin 2) (Fin 2) R) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> first | ring1 | linear_combination huv
    rw [← matrixIdentity_16, hg, matrixEqOne_3]
  · rw [matrixIdentity_38]
    simp
  · rw [matrixIdentity_674]
    have h₀ : Q * !![v, s; -u, Q] 0 0 + -s * !![v, s; -u, Q] 1 0 = 1 := by
      simp
      linear_combination huv
    have h₁ : Q * !![v, s; -u, Q] 0 1 + -s * !![v, s; -u, Q] 1 1 = 0 := by
      simp
      ring
    rw [h₀, h₁]

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework RadialMetricAction Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace PrimesIntegralIdentityCondition_7

theorem subEqZero_5 (A : SubmoduleMaskElimMaskData) (q : Nat.Primes) (n : A.X q) : A.B.grpOverPrimes q (⊥ : A.M.Sub Unit) n = 0 := by
  rw [NumberFieldPrimesPlaceDegData.grpOverPrimes, A.B.hGrpOverIdentity_2, (A.natDegreeNeEval_2 q).subEqBot, ClosedSubmoduleSystem.subEqZero_2 n.pt.2]

theorem subEqZero_4 (A : SubmoduleMaskElimMaskData) (q : Nat.Primes) {n : A.X q} (hn : (A.natDegreeNeEval_2 q).integralIdentity n = 0) :
    A.B.grpOverPrimes q (⊤ : A.M.Sub Unit) n = 0 := by
  have top := ClosedSubmoduleSystem.cardIdentity_6 (ι := Unit) n.pt.2
  rw [ClosedSubmoduleSystem.nIdentity] at top
  rw [NumberFieldPrimesPlaceDegData.grpOverPrimes, A.B.hGrpOverIdentity_2, (A.natDegreeNeEval_2 q).subIdentity_2, top]
  exact mul_eq_zero_of_right _ hn

theorem degLogEqZero_2 (A : SubmoduleMaskElimMaskData) (q : Nat.Primes) (n : A.X q) :
    degLog A q n (⊥ : A.M.Sub Unit) = 0 := by
  rw [degLog, subEqZero_5 A q n, mul_zero, add_zero]
  exact A.degEqZero

theorem degLogEqZero (A : SubmoduleMaskElimMaskData) (q : Nat.Primes) {n : A.X q} (hn : (A.natDegreeNeEval_2 q).integralIdentity n = 0) :
    degLog A q n (⊤ : A.M.Sub Unit) = 0 := by
  rw [degLog, subEqZero_4 A q hn, mul_zero, add_zero]
  exact A.degEqZero_2

theorem degLogIdentity (A : SubmoduleMaskElimMaskData) (q : Nat.Primes) {n : A.X q} {y : A.M.F}
    (hn : (A.natDegreeNeEval_2 q).integralIdentity n = 0)
    (hy : A.RangeStepCondition y) : A.logInProof_2 q n y = -∫ a, degLog A q n (y.step a) := by
  have hb : Integrable fun a => Real.log q * A.B.grpOverPrimes q (y.step a) n :=
    (L2Filtration.integrableGtStep_3 hy.1 (fun S => A.B.grpOverPrimes q S n) (subEqZero_5 A q n)
        (subEqZero_4 A q hn)).const_mul _
  have hIntegralClosureMvPolynomial : (A.natDegreeNeEval_2 q).b y n = ∫ a, A.B.grpOverPrimes q (y.step a) n := by
    simp only [(A.natDegreeNeEval_2 q).grpOverIdentity_2 y hy.1 n hn, NumberFieldPrimesPlaceDegData.grpOverPrimes, A.B.hGrpOverIdentity_2]
  have hd : Integrable fun a => A.dg.deg (y.step a) := A.integrableGtDeg hy
  simp only [SubmoduleMaskElimMaskData.logInProof_2, SubmoduleMaskElimMaskData.D, degLog, hIntegralClosureMvPolynomial]
  rw [integral_add hd hb, integral_const_mul]
  simp only [SubmoduleMaskElimMaskData.asIdealEqP]
  ring

theorem iocEqRange_2 (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f ((R : ℝ) - j) := by
  refine Finset.sum_nbij' (fun i => ((R : ℤ) - i).toNat) (fun j => (R : ℤ) - j) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Ioc, Finset.mem_range] at *
    omega
  · intro j hj
    simp only [Finset.mem_Ioc, Finset.mem_range] at *
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    omega
  · intro j _
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    have h : (((R : ℤ) - i).toNat : ℝ) = (R : ℝ) - i := by
      have e : ((((R : ℤ) - i).toNat : ℤ) : ℝ) = (((R : ℤ) - i : ℤ) : ℝ) := by
        rw [Int.toNat_of_nonneg (by omega)]
      push_cast at e
      exact e
    rw [h, sub_sub_cancel]

end PrimesIntegralIdentityCondition_7

open PrimesIntegralIdentityCondition_7 in
theorem degLogStep : PrimesIntegralIdentityCondition_7 := by
  intro A q n y R hn hy hR
  rw [degLogIdentity A q hn hy,
    hR.stepEqIoc (degLog A q n) (degLogEqZero_2 A q n) (degLogEqZero A q hn),
    iocEqRange_2 R fun a => degLog A q n (y.step a)]

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

end
