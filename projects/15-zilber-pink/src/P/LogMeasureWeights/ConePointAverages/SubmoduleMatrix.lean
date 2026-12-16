module
public import P.LogMeasureWeights.ConePointAverages.CardIdentity
public import P.LogMeasureWeights.ConePointAverages.MatrixCondition
public import P.PrimeDigitModels.StableGLModPrimePower.SubmoduleMatrix
public import P.Framework.PrimePowerFiltrations.EquivariantRules.BinEntropyLogCondition
public import P.GaloisReductionEstimates.LiftingModels.EqvPiFinTwoEquiv

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone.OnePointConeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)
  {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}

theorem polynomialIdentityEqE_2 (E : MixedSampleSpace → ZMod (p ^ n)) : lowDigits p n ∘ E = E := by
  funext ω
  simp [lowDigits]

theorem submoduleMatrix_2.submoduleMatrixSpanRange_4 {E : MixedSampleSpace → ZMod (p ^ n)} (ha : MeasurableCondition n a) (hE : IsUniformLocal E) : IsFixedByStabilizer E (spanRange S n a E) := by
  have h := (submoduleMatrixEqSpanRange S ha le_rfl hE).1
  rwa [polynomialIdentityEqE_2] at h

theorem injEqInfty (E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    IsDeterminedBy (onePointZMod E₁ E₂ v) (pairVariables E₁ E₂) := by
  intro ω ω' h
  simp only [pairVariables, Prod.mk.injEq] at h
  cases v with
  | infty => simp [onePointZMod, h.2]
  | coe s => simp [onePointZMod, h.1, h.2]

theorem injEqInfty_2 (E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    IsDeterminedBy (onePointZMod_2 (p := p) E₁ E₂ v) (pairVariables E₁ E₂) := by
  intro ω ω' h
  simp only [pairVariables, Prod.mk.injEq] at h
  cases v with
  | infty => simp [onePointZMod_2, h.1]
  | coe s => simp [onePointZMod_2, h.2]

theorem submoduleMatrix_2.submoduleMatrix_66 (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal (pairVariables E₁ E₂))
    (v : OnePoint (ZMod p)) : IsFixedByStabilizer (pairVariables E₁ E₂) (labSpanRange S n a c E₁ E₂ v) := by
  have hl := (zModInfty (p := p) hE v).1
  exact ShareDistSmulTheory.submoduleMatrixGt ((submoduleMatrix_2.submoduleMatrixSpanRange_4 S ha hl.computableGt).mono (injEqInfty E₁ E₂ v))
    ((submoduleMatrix_2.submoduleMatrixSpanRange_4 S hc hl.snd).mono (injEqInfty_2 E₁ E₂ v))

end ZeroFreeHalfPlane.Cone.OnePointConeTheory
