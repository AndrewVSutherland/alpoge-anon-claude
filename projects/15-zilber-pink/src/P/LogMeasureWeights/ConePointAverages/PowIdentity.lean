module
public import P.LogMeasureWeights.ConePointAverages.RangeFilter
public import P.PrimeDigitModels.WeightApproximation.StarIdentity
public import P.Framework.PrimePowerFiltrations.EquivariantRules.SubmoduleMatrix
public import P.GaloisReductionEstimates.EquivariantFamilies.MatrixDerivationCondition
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Matrix
public import P.GaloisReductionEstimates.LiftingModels.EqvPiFinTwoEquiv

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone.ConeOnePointTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms

theorem matrixBound_11 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {σ : Type} (t : Finset σ) (f : σ → X)
    (z : X) : ∑ q ∈ t, conePairing (f q) z ≤ conePairing (boxSum t f) z := by
  have key : ∀ l : List σ, (l.map fun q => conePairing (f q) z).sum ≤ conePairing ((l.map f).foldr (· ⊞₂ ·) 0) z := by
    intro l
    induction l with
    | nil => simp
    | cons q l ih =>
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      have h := matrixBound z (f q) ((l.map f).foldr (· ⊞₂ ·) 0)
      rw [matrixIdentity z (f q), matrixIdentity z, matrixIdentity z] at h
      linarith
  have e : ∑ q ∈ t, conePairing (f q) z = (t.toList.map fun q => conePairing (f q) z).sum := by
    first
      | exact (Finset.sum_map_toList t _).symm
      | exact (Finset.foldrInProof_10 t _).symm
      | simp
  rw [e]
  exact key t.toList

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}

theorem injEqInProof (E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    IsDeterminedBy (onePointZMod E₁ E₂ v) (pairVariables E₁ E₂) ∧ IsDeterminedBy (onePointZMod_2 E₁ E₂ v) (pairVariables E₁ E₂) := by
  constructor <;> intro ω ω' h <;> simp only [pairVariables, Prod.mk.injEq] at h <;> cases v <;>
    simp [onePointZMod, onePointZMod_2, h.1, h.2]

private theorem submoduleMatrixSpanRange {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) :
    IsFixedByStabilizer E (spanRange S n a E) := by
  have h := (submoduleMatrixEqSpanRange S ha le_rfl hE).1
  refine IsFixedByStabilizer.mono h ?_
  intro ω ω' hω
  simp only [Function.comp_apply, hω]

theorem matrixCondition_29 {a c : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)}
    (hE : IsUniformLocal (pairVariables E₁ E₂)) (v : OnePoint (ZMod p)) : IsPolarToInvariants (labSpanRange S n a c E₁ E₂ v) :=
  AddEquivToEquivTheory.topEqv (spanRange_4 S ha) (spanRange_4 S hc) (zModInfty hE v).1

omit [W.IsDense] in
theorem powIdentity_117 [W.IsDense] {Γ Δ : Type} {Z₁ : MixedSampleSpace → Γ} {Z₂ : MixedSampleSpace → Δ} (hi : Indep Z₁ Z₂) {x y : W.M.F}
    (hx : IsPolarToInvariants x) (hx₁ : IsFixedByStabilizer Z₁ x) (hy : IsFixedByStabilizer Z₂ y) : radius (x ⊞₂ y) ^ 2 = radius x ^ 2 + radius y ^ 2 := by
  have h := (distIdentity_2 hi hx IndepIsDenseTheory.matrixCondition_3 (by rw [boxEqTop]; exact hx) hx₁ (MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 Z₁) hy
    (MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 Z₂)).1
  rw [boxEqTop] at h
  simpa [radius] using h

end ZeroFreeHalfPlane.Cone.ConeOnePointTheory
