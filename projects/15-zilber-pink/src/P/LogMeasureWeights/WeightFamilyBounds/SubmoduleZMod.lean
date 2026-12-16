module
public import P.LogMeasureWeights.ConePointAverages.ToNNReal
public import P.LogMeasureWeights.ConePointAverages.MatrixCondition
import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity
import P.GaloisReductionEstimates.LiftingModels.Surjective

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone.MvPolynomialPolynomialConstBallData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}
  {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} {a c a' c' : ℕ → ℝ → ℝ≥0}

def submoduleZMod_102 (E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)) (s : OnePoint (ZMod p)) : MixedSampleSpace → Fin 2 → ZMod (p ^ n) :=
  fun ω α => ![onePointZMod E₁ E₂ s, onePointZMod_2 E₁ E₂ s] α ω

theorem submoduleZMod_79 (hE : IsUniformLocal (pairVariables E₁ E₂)) (s : OnePoint (ZMod p)) : IsUniformLocal (submoduleZMod_102 E₁ E₂ s) :=
  coordGt_2.2 (zModInfty hE s).1

theorem submoduleZMod_95 (hE : IsUniformLocal (pairVariables E₁ E₂)) (s : OnePoint (ZMod p)) :
    IsDeterminedBy (submoduleZMod_102 E₁ E₂ s) (pairVariables E₁ E₂) := by
  intro ω ω' h
  have h' := (zModInfty (p := p) hE s).2.1 ω ω' h
  simp only [pairVariables, Prod.mk.injEq] at h'
  funext α
  fin_cases α
  · exact h'.1
  · exact h'.2

theorem submoduleZModIdentity_12 (a c : ℕ → ℝ → ℝ≥0) (s : OnePoint (ZMod p)) :
    labSpanRange S n a c E₁ E₂ s = lNeCard S n ![a, c] (submoduleZMod_102 E₁ E₂ s) := by
  rw [lNeCard, LevelLift.spanIdentity_6]
  rfl

theorem measurableCondition_30 (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) : ∀ α, MeasurableCondition n (![a, c] α) := by
  intro α
  fin_cases α
  · exact ha
  · exact hc

theorem matrixConditionSubmoduleMatrix_2 (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) (hE : IsUniformLocal (pairVariables E₁ E₂)) (s : OnePoint (ZMod p)) :
    IsPolarToInvariants (labSpanRange S n a c E₁ E₂ s) ∧ IsFixedByStabilizer (pairVariables E₁ E₂) (labSpanRange S n a c E₁ E₂ s) := by
  rw [submoduleZModIdentity_12]
  exact ⟨(spanIdentityEqv S (measurableCondition_30 ha hc)).isCentered _ (submoduleZMod_79 hE s),
    (submoduleMatrix_15 S (measurableCondition_30 ha hc) (submoduleZMod_79 hE s)).mono (submoduleZMod_95 hE s)⟩

omit [W.IsDense] in
theorem measurableConditionGtAdd {b : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hb : MeasurableCondition n b) : MeasurableCondition n (a + b) := by
  obtain ⟨am, ⟨A, hA⟩, aaImpl, az⟩ := ha
  obtain ⟨boundedDegreeRename_2, ⟨B, hB⟩, boundedDegreePolynomial, elimInProof_5⟩ := hb
  refine ⟨fun m => (am m).add (boundedDegreeRename_2 m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
    fun m μ => add_le_add (aaImpl m μ) (boundedDegreePolynomial m μ), fun m hm => ?_⟩
  simp [az m hm, elimInProof_5 m hm]

omit [W.IsDense] in
theorem matrixEqPow_12 (x : W.M.F) : conePairing x x = radius x ^ 2 := by
  simp [conePairing]

theorem distEqFinrankZMod_2 (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) (ha' : MeasurableCondition n a') (hc' : MeasurableCondition n c')
    (hE : IsUniformLocal (pairVariables E₁ E₂)) (s : OnePoint (ZMod p)) :
    dist (labSpanRange S n a c E₁ E₂ s) (labSpanRange S n a' c' E₁ E₂ s) ^ 2 = finrankZMod p n a a' + finrankZMod p n c c' := by
  rw [submoduleZModIdentity_12, submoduleZModIdentity_12,
    distEqCone S (measurableCondition_30 ha hc) (measurableCondition_30 ha' hc') (submoduleZMod_79 hE s), Fin.sum_univ_two]
  rfl

theorem powEqAdd (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) (hE : IsUniformLocal (pairVariables E₁ E₂)) (s : OnePoint (ZMod p)) :
    radius (labSpanRange S n a c E₁ E₂ s) ^ 2 = cardEqT p n a a + cardEqT p n c c := by
  rw [← matrixEqPow_12, submoduleZModIdentity_12, matrixEqSum S (measurableCondition_30 ha hc) (measurableCondition_30 ha hc) (submoduleZMod_79 hE s),
    Fin.sum_univ_two]
  rfl

theorem labComputableGtEq (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) (t : ℝ≥0) (hE : IsUniformLocal (pairVariables E₁ E₂))
    (s : OnePoint (ZMod p)) : labSpanRange S n (t • a) (t • c) E₁ E₂ s = t • labSpanRange S n a c E₁ E₂ s := by
  rw [submoduleZModIdentity_12, submoduleZModIdentity_12, ← coreIdentityConeEq S (measurableCondition_30 ha hc) t (submoduleZMod_79 hE s)]
  congr 1
  funext α
  fin_cases α <;> rfl

omit [W.IsDense] in
theorem unfoldEqInProof_8 (ha : ∀ i, ∀ μ ∈ windowRange p, a i μ = a' i μ) (hc : ∀ i, ∀ μ ∈ windowRange p, c i μ = c' i μ)
    (s : OnePoint (ZMod p)) : labSpanRange S n a c E₁ E₂ s = labSpanRange S n a' c' E₁ E₂ s := by
  unfold labSpanRange
  rw [spanRangeIdentity_7 S ha, spanRangeIdentity_7 S hc]

end ZeroFreeHalfPlane.Cone.MvPolynomialPolynomialConstBallData
