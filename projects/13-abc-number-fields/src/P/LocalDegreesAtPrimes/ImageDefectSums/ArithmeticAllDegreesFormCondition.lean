import P.LocalDegreesAtPrimes.ImageDefectSums.PrimesStepCondition

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.StrictSubRelRelMapData
open ArithmeticProofFramework NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod Arithmetic.AllDegreesForm.GaussianGeometryEstimates

def PrimesSubCondition_11 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) (U U' : A.M.Sub Unit), A.B.grpOver ℓ (U ⊓ U') =
      A.B.grpOver ℓ U ⊓ A.B.grpOver ℓ U'

def SubSummableCondition : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (U U' : A.M.Sub Unit), A.SubGenBotBotMemCases U → A.SubGenBotBotMemCases U' →
    (∀ ℓ : Nat.Primes, (A.natDegreeNeEval_2 ℓ).T.rel (A.B.grpOver ℓ (U ⊔ U')) (A.B.grpOver ℓ U ⊔ A.B.grpOver ℓ U') ≠ ∞) ∧
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.relGrpOver_2 ℓ U U'

def PrimesSubCondition_16 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (q : Nat.Primes) (U U' : A.M.Sub Unit) (s : Finset Nat.Primes), A.SubGenBotBotMemCases U →
      A.SubGenBotBotMemCases U' → q ∉ s →
    ∑ ℓ ∈ s, Real.log ℓ * A.B.relGrpOver_2 ℓ U U' ≤ A.B.boundConditionPrimesLog q U U'

def PrimesSubCondition_15 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) (a : A.idealMvPowerSeries) (U U' : A.M.Sub Unit), a ≠ 0 →
    A.B.relToReal_2 ℓ a U U' ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F *
        RealValuedLattice.rel U U'

def PrimesSubCondition_13 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) (a : A.idealMvPowerSeries) (U U' V : A.M.Sub Unit), a ≠ 0 → A.SubGenBotBotMemCases U → A.SubGenBotBotMemCases U' →
    A.B.relToReal_2 ℓ a (U ⊔ U') V ≤ A.B.relToReal_2 ℓ a U V + A.B.relToReal_2 ℓ a U' V + A.B.relGrpOver_2 ℓ U U'

def PrimesSubCondition_14 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) (a : A.idealMvPowerSeries) (U U' V : A.M.Sub Unit), a ≠ 0 → A.SubGenBotBotMemCases U → A.SubGenBotBotMemCases U' →
    A.B.relToReal_2 ℓ a V (U ⊓ U') ≤ A.B.relToReal_2 ℓ a V U + A.B.relToReal_2 ℓ a V U' + A.B.relGrpOver_2 ℓ U U'

def PrimesSubCondition_18 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) (a : A.idealMvPowerSeries) (U U' : A.M.Sub Unit), a ≠ 0 → A.SubGenBotBotMemCases U → A.SubGenBotBotMemCases U' →
    (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F * RealValuedLattice.rel U U' ≤
      A.B.relToReal_2 ℓ a U U' + A.B.relGrpOver_2 ℓ U U'

def NumberFieldPrimesCondition_4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q : Nat.Primes) (a : 𝓞 F), a ≠ 0 →
    normFinrank a = ∑ ℓ ∈ Ultralimits.IndepCondition.valueEqZero_7 (Algebra.norm ℤ a).natAbs,
      Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) ∧
    normFinrankPadicValInt q a = ∑ ℓ ∈ (Ultralimits.IndepCondition.valueEqZero_7 (Algebra.norm ℤ a).natAbs).erase q,
      Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F)

def ArithmeticAllDegreesFormCondition_54 : Prop := PrimesSubCondition_15 → NumberFieldPrimesCondition_4 → PrimesSubCondition_4

def ArithmeticAllDegreesFormCondition_68 : Prop := PrimesSubCondition_13 → PrimesSubCondition_14 → PrimesSubCondition_18 → NumberFieldPrimesCondition_4 → PrimesSubCondition_16 →
    PrimesSubCondition_5

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.StrictSubRelRelMapData

end

end

namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.StrictSubRelRelMapData
open Arithmetic.AllDegreesForm.GaussianGeometryEstimates

theorem assembleInProof (assemble : ArithmeticAllDegreesFormCondition_54) (le : PrimesSubCondition_15) (errCondition : NumberFieldPrimesCondition_4) :
    PrimesSubCondition_4 :=
  assemble le errCondition

theorem assembleSup (assemble : ArithmeticAllDegreesFormCondition_68) (matrixMapOne : PrimesSubCondition_11) (summable : SubSummableCondition)
    (hMap_306 : SubSummableCondition → PrimesSubCondition_16) (sup : SubSummableCondition → PrimesSubCondition_13)
    (inf : PrimesSubCondition_11 → SubSummableCondition → PrimesSubCondition_14) (lower : SubSummableCondition → PrimesSubCondition_18)
    (errCondition : NumberFieldPrimesCondition_4) :
    PrimesSubCondition_5 :=
  assemble (sup summable) (inf matrixMapOne summable) (lower summable) errCondition (hMap_306 summable)

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.StrictSubRelRelMapData

noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.StrictSubRelRelMapData
open ArithmeticProofFramework Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

theorem matrixMapOne : PrimesSubCondition_11 := by
  intro A ℓ U U'
  have h := A.B.grpOverIdentity ℓ (1 : Matrix Unit Unit ℤ) U U'
  have hc : intMatrixCast A.F (1 : Matrix Unit Unit ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [hc] at h
  simpa only [SubmoduleSystem.Sub.comapIffValuation_4] using h

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.StrictSubRelRelMapData

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.StrictSubRelRelMapData
open ArithmeticProofFramework NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod Arithmetic.AllDegreesForm.GaussianGeometryEstimates

namespace ArithmeticAllDegreesFormCondition_68

theorem logBound_173 (s : Finset Nat.Primes) {f g : Nat.Primes → ℝ} (h : ∀ ℓ, f ℓ ≤ g ℓ) :
    ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * g ℓ :=
  Finset.sum_le_sum fun ℓ _ =>
    mul_le_mul_of_nonneg_left (h ℓ) (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))

end ArithmeticAllDegreesFormCondition_68

open ArithmeticAllDegreesFormCondition_68 in
theorem supInf : ArithmeticAllDegreesFormCondition_68 := by
  intro sup inf lower errCondition hMap_306 A q a U U' V ha hU hU'
  classical
  set s := (Ultralimits.IndepCondition.valueEqZero_7 (Algebra.norm ℤ a).natAbs).erase q with hs
  have hq : q ∉ s := Finset.notMem_erase q _
  have hidx := hMap_306 A q U U' s hU hU' hq
  have hlen : ∀ W W', A.B.indepConditionNorm q a W W' = ∑ ℓ ∈ s, Real.log ℓ * A.B.relToReal_2 ℓ a W W' :=
      fun W W' => by
    simp only [NumberFieldPrimesPlaceDegData.indepConditionNorm, hs]
  refine ⟨?_, ?_, ?_⟩
  · have key : ∑ ℓ ∈ s, Real.log ℓ * A.B.relToReal_2 ℓ a (U ⊔ U') V ≤
        ∑ ℓ ∈ s, Real.log ℓ * A.B.relToReal_2 ℓ a U V + ∑ ℓ ∈ s, Real.log ℓ * A.B.relToReal_2 ℓ a U' V +
          ∑ ℓ ∈ s, Real.log ℓ * A.B.relGrpOver_2 ℓ U U' := by
      simp only [← Finset.sum_add_distrib, ← mul_add]
      exact logBound_173 s fun ℓ => sup A ℓ a U U' V ha hU hU'
    rw [hlen, hlen, hlen]
    linarith
  · have key : ∑ ℓ ∈ s, Real.log ℓ * A.B.relToReal_2 ℓ a V (U ⊓ U') ≤
        ∑ ℓ ∈ s, Real.log ℓ * A.B.relToReal_2 ℓ a V U + ∑ ℓ ∈ s, Real.log ℓ * A.B.relToReal_2 ℓ a V U' +
          ∑ ℓ ∈ s, Real.log ℓ * A.B.relGrpOver_2 ℓ U U' := by
      simp only [← Finset.sum_add_distrib, ← mul_add]
      exact logBound_173 s fun ℓ => inf A ℓ a U U' V ha hU hU'
    rw [hlen, hlen, hlen]
    linarith
  · have primeCondition_24 := (errCondition A.F q a ha).2
    have key : normFinrankPadicValInt q a * RealValuedLattice.rel U U' ≤
        ∑ ℓ ∈ s, Real.log ℓ * A.B.relToReal_2 ℓ a U U' + ∑ ℓ ∈ s, Real.log ℓ * A.B.relGrpOver_2 ℓ U U' := by
      rw [primeCondition_24, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ℓ _ => ?_
      rw [mul_assoc, ← mul_add]
      exact mul_le_mul_of_nonneg_left (lower A ℓ a U U' ha hU hU')
        (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
    rw [hlen]
    linarith

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.StrictSubRelRelMapData

end

end
