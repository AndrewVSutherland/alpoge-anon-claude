import P.NumberFieldHouses.GaussianGeometryEstimates.ArithmeticAllDegreesFormCondition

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
  have hlen : ∀ W W', A.B.indepConditionNorm q a W W' = ∑ ℓ ∈ s, Real.log ℓ * A.B.relToReal_2 ℓ a W W' := fun W W' => by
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
