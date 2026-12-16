module
public import P.LogMeasureWeights.ConePointAverages.MatrixEqRange
public import P.LogMeasureWeights.ConePointAverages.CardIdentity
public import P.LogMeasureWeights.ConePointAverages.RangeFilter
public import P.LogMeasureWeights.ConePointAverages.MatrixLeSubmonoidEnd
public import P.LogMeasureWeights.ConePointAverages.GamLeSubmonoidEnd
public import P.LogMeasureWeights.ConePointAverages.MeasurableSetEqIcc
public import P.ResidueConePoints.ProfileSpans.SumLeMatrix

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone.MeasurableSetConeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}
  {a b c e : ℕ → ℝ → ℝ≥0} {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)}

omit [Fact p.Prime] [W.IsDense] in
theorem measurableCondition_9 (ha : MeasurableCondition n a) (hb : MeasurableCondition n b) : MeasurableCondition n (a + b) := by
  obtain ⟨ha1Impl, ⟨A, hA⟩, ha3Impl, ha4⟩ := ha
  obtain ⟨hb1, ⟨B, hB⟩, coeffInProof_53, realInProof_35⟩ := hb
  refine ⟨fun m => (ha1Impl m).add (hb1 m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
    fun m μ => add_le_add (ha3Impl m μ) (coeffInProof_53 m μ), fun m hm => ?_⟩
  rw [Pi.add_apply, ha4 m hm, realInProof_35 m hm, add_zero]

theorem distEqFinrankZMod_2 (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) (hb : MeasurableCondition n b) (he : MeasurableCondition n e)
    (hE : IsUniformLocal (pairVariables E₁ E₂)) (v : OnePoint (ZMod p)) :
    dist (labSpanRange S n a c E₁ E₂ v) (labSpanRange S n b e E₁ E₂ v) ^ 2 = finrankZMod p n a b + finrankZMod p n c e := by
  have hl := (zModInfty (p := p) hE v).1
  have h1 := IsUniformLocal.computableGt hl
  have h2 := IsUniformLocal.snd hl
  have fx := fun {x : ℕ → ℝ → ℝ≥0} (hx : MeasurableCondition n x) => ((S.coneMatrixCondition h1).2 _ (coneSpanRange S (E := onePointZMod E₁ E₂ v) hx)).2
  have xEqZero := fun {x : ℕ → ℝ → ℝ≥0} (hx : MeasurableCondition n x) => ((S.coneMatrixCondition h2).2 _ (coneSpanRange S (E := onePointZMod_2 E₁ E₂ v) hx)).2
  have hsum : IsPolarToInvariants (spanRange S n a (onePointZMod E₁ E₂ v) ⊞₂ spanRange S n b (onePointZMod E₁ E₂ v)) := by
    rw [← addEqCastAdd S ha hb h1]
    exact (spanRange_4 S (measurableCondition_9 ha hb)).isCentered _ h1
  obtain ⟨hd, -, -⟩ := distIdentity_2 (IsUniformLocal.pEqZero hl) ((spanRange_4 S ha).isCentered _ h1) ((spanRange_4 S hb).isCentered _ h1) hsum
    (fx ha) (fx hb) (xEqZero hc) (xEqZero he)
  simp only [labSpanRange, lab]
  rw [hd, distEqFinrankZMod S ha hb h1, distEqFinrankZMod S hc he h2]

end ZeroFreeHalfPlane.Cone.MeasurableSetConeTheory
