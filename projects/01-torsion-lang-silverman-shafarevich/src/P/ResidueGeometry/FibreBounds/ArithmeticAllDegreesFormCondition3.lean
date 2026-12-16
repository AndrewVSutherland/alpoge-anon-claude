import P.ResidueGeometry.WittVectorReduction.Matrix

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.AllDegreesForm

def PrimeNeZeroCondition_65 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGeometry.ResidueGaussianGeometry p) (n : ℕ) (ζ : BotStepLinesCases W n) (ξ : SubmoduleZModCarrier W n) (κ : ℝ),
    BaseSubmoduleZModBotData ζ ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MixedSampleSpace → ZMod (p ^ n))
      (w : Matrix Bool A (WittVectorSubfieldCarrier p)) (j : Fin n) (N N' s : WittVectorSubfieldCarrier p), IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w →
      IsUnit (N - N') →
      ξ Z (matrixInProof_190 N w) (arithmeticAllDegreesForm_4 j) ⊞₂ ξ Z (matrixInProof_190 N' w) (arithmeticAllDegreesForm_4 j) = ξ Z (matrixInProof_190 s w) (arithmeticAllDegreesForm_10 j)

def PrimeNeZeroCondition_76 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGeometry.ResidueGaussianGeometry p) (n : ℕ) (ζ : BotStepLinesCases W n) (ξ : SubmoduleZModCarrier W n) (κ : ℝ),
    BaseSubmoduleZModBotData ζ ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MixedSampleSpace → ZMod (p ^ n))
      (w : Matrix Bool A (WittVectorSubfieldCarrier p)) (j : Fin n), IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w →
      radius (ξ Z w (arithmeticAllDegreesForm_4 j)) ^ 2 = (2 * (j : ℕ) + 1) * κ ∧
      conePairing (ξ Z w (arithmeticAllDegreesForm_4 j)) (ξ Z w (arithmeticAllDegreesForm_10 j)) = 2 * radius (ξ Z w (arithmeticAllDegreesForm_4 j)) ^ 2 - κ ∧
      conePairing (ξ Z w (arithmeticAllDegreesForm_10 j)) (ξ Z w (arithmeticAllDegreesForm_10 j)) + 4 * radius (ξ Z w (arithmeticAllDegreesForm_4 j)) ^ 2 -
        4 * conePairing (ξ Z w (arithmeticAllDegreesForm_4 j)) (ξ Z w (arithmeticAllDegreesForm_10 j)) = 2 * κ

def PrimeNeZeroCondition_74 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGeometry.ResidueGaussianGeometry p) (h z V : W.M.F) (c : ℝ≥0) (κ : ℝ),
    (c + 2) * radius z ^ 2 - κ ≤ conePairing h z → dist h V ≤ c * radius z → conePairing z V = 2 * radius z ^ 2 - κ →
    conePairing V V + 4 * radius z ^ 2 - 4 * conePairing z V = 2 * κ → dist h ((c + 2) • z) ≤ √(2 * κ)

def PrimeNeZeroCondition_62 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGeometry.ResidueGaussianGeometry p) (n : ℕ) (ζ : BotStepLinesCases W n) (ξ : SubmoduleZModCarrier W n) (κ : ℝ),
    BaseSubmoduleZModBotData ζ ξ κ → SubmoduleZModCondition_15 ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MixedSampleSpace → ZMod (p ^ n))
      (w : Matrix Bool A (WittVectorSubfieldCarrier p)) (j : Fin n) (k : ℕ) (N : Fin k → ℤ) (c : Fin k → ℝ≥0) (s : WittVectorSubfieldCarrier p),
      IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w → Function.Injective (fun v => (N v : ZMod p)) →
      (∀ v, IsUnit (s - (N v : WittVectorSubfieldCarrier p))) → (∀ v, c v ≤ 1) →
      (∑ v, (c v : ℝ)) * radius (ξ Z (matrixInProof_190 s w) (arithmeticAllDegreesForm_4 j)) ^ 2 - κ ≤
        conePairing (evalIdentity_7 p (fun v => onePointAlgebraicClosure (N v : ZMod p)) (fun v => c v • ξ Z (matrixInProof_190 (N v : WittVectorSubfieldCarrier p) w) (arithmeticAllDegreesForm_4 j))
          (onePointSubfield_2 s)) (ξ Z (matrixInProof_190 s w) (arithmeticAllDegreesForm_4 j))

def PrimeNeZeroCondition_70 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGeometry.ResidueGaussianGeometry p) (k : ℕ) (N : Fin (k + 2) → ℤ) (u : Fin (k + 2) → W.M.F)
    (s : WittVectorSubfieldCarrier p), Function.Injective (fun v => (N v : ZMod p)) →
    dist (evalIdentity_7 p (fun v => onePointAlgebraicClosure (N v : ZMod p)) u (onePointSubfield_2 s)) (u 0 ⊞₂ u 1) ≤ ∑ v : Fin k, radius (u v.succ.succ)

def ArithmeticAllDegreesFormCondition_69 : Prop := PrimeNeZeroCondition_65 → PrimeNeZeroCondition_76 → PrimeNeZeroCondition_74 → PrimeNeZeroCondition_62 → PrimeNeZeroCondition_70 → PrimeNeZeroCondition_50

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
