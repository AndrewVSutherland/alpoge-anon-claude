import P.AbcPolynomialMethod.ArtinHasseExponentials.ArithmeticCondition
import P.AbcPolynomialMethod.RankDimensionComparison.ComputableComparisonConstant

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepFrobeniusTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.PrimePowerModules.WittCellGeometry Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (ResidueGaussianGeometry)

section Frame
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime]

def valuationDistinct_6 : G.matrixInProof_2 dep → G.matrixInProof_2 dep → WittVectorSubfieldCarrier p := fun α => Pi.single α 1

variable {dep p} [NeZero p] {W : ResidueGaussianGeometry p} {n : ℕ}

def subInProof_105 (ξ : SubmoduleZModCarrier W n) (E : G.matrixInProof_2 dep → MixedSampleSpace → ZMod (p ^ n)) (z : ι → WittVectorSubfieldCarrier p) (T : Finset ι) (a : ℝ) :
    W.M.Sub Unit :=
  subInProof_29 ξ E (valuationDistinct_6 dep p) 1 ⟨z, aevalIdentity_3 (aevalEqZero_3 dep T), 0, a⟩
end Frame

section Constants
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)

def PrimeNeZeroCondition_85 (n k : ℕ) (s : UltrafilterTendstoAtTopRepData) (v₀ σ₀ : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGaussianGeometry p) (ζ : BotStepLinesCases W n) (ξ : SubmoduleZModCarrier W n) (σ : ℝ) (l : ℝ≥0)
    {A : Type} [Fintype A] [DecidableEq A] (Z : A → MixedSampleSpace → ZMod (p ^ n)) (w : G.matrixInProof_2 dep → A → WittVectorSubfieldCarrier p) {V : Type}
    (y : V → ι → WittVectorSubfieldCarrier p), ModFibreTransportBotData ζ ξ (σ ^ 2) l → IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition (Matrix.of w) → σ₀ ≤ σ →
    σ ^ 3 ≤ p → v₀ ≤ relDep_2 ξ Z w σ s ∧ ∀ x x' : submoduleInProof_6 (IhCases ι V), x.ForAllDataInProof (IhCases.SubringLamCondition k) → x'.ForAllDataInProof (IhCases.SubringLamCondition k) →
      subalgebraMvPolynomial_2 x + subalgebraMvPolynomial_2 x' ≤ k →
      |RealValuedLattice.rel (subInProof_57 ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x)
          (subInProof_57 ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x') -
        relDep_2 ξ Z w σ s * evalSubmoduleSubfield p dep (s.N * σ) y x x'| ≤ 1 / k * relDep_2 ξ Z w σ s

def PrimeNeZeroCondition_88 (n k : ℕ) (s : UltrafilterTendstoAtTopRepData) (v₀ σ₀ : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGaussianGeometry p) (ζ : BotStepLinesCases W n) (ξ : SubmoduleZModCarrier W n) (σ : ℝ) (l : ℝ≥0)
    (E : G.matrixInProof_2 dep → MixedSampleSpace → ZMod (p ^ n)) {V : Type} (y : V → ι → WittVectorSubfieldCarrier p), ModFibreTransportBotData ζ ξ (σ ^ 2) l →
    IsUniformLocal (fun ω α => E α ω) → σ₀ ≤ σ → σ ^ 3 ≤ p →
    v₀ ≤ relDep_2 ξ E (valuationDistinct_6 dep p) σ s ∧ ∀ x x' : submoduleInProof_6 (IhCases ι V), x.ForAllDataInProof (IhCases.SubringLamCondition k) →
      x'.ForAllDataInProof (IhCases.SubringLamCondition k) → subalgebraMvPolynomial_2 x + subalgebraMvPolynomial_2 x' ≤ k →
      |RealValuedLattice.rel (subInProof_57 ξ E (valuationDistinct_6 dep p) σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x)
          (subInProof_57 ξ E (valuationDistinct_6 dep p) σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x') -
        relDep_2 ξ E (valuationDistinct_6 dep p) σ s * evalSubmoduleSubfield p dep (s.N * σ) y x x'| ≤
        1 / k * relDep_2 ξ E (valuationDistinct_6 dep p) σ s
end Constants

def DepConstantFamilyCondition : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι →
  (∀ l, 0 < dep l ∧ dep l ≤ n) → 1 ≤ k →
  ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ 1 → 100 * ((E.ConstantFamily.subgroupEquivEval dep : ℝ) + 1) * ε ≤ 1 → E.ConstantFamily.maxInProof_15 (E.ConstantFamily.subgroupEquivEval dep) * k * ε ≤ 1 / k →
  ∀ (A ρ v₀ σ₀ : ℝ) (hA : 0 < A), 0 < v₀ →
  (∀ σ, σ₀ ≤ σ → ∃ P : IdealIndRenameBindData, P.A = A * σ ∧ P.N = ε / A * σ ∧ P.R = ρ * σ ∧ P.ε = ε ∧ P.SubringLamCondition (fIff dep) (σ ^ 2) ∧
    v₀ ≤ P.r * volume.real (coeffCondition (WittCoordinatePolynomials.elimInr dep) P.N)) →
  PrimeNeZeroCondition_85 dep n k ⟨A, ε, hA, hε⟩ (v₀ / 2) (max σ₀ (max 2 (|ρ + ε * (ε / A)| + 2)))

def DepConstantFamilyCondition_2 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι →
  (∀ l, 0 < dep l ∧ dep l ≤ n) → 1 ≤ k →
  ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ 1 → 100 * ((E.ConstantFamily.subgroupEquivEval dep : ℝ) + 1) * ε ≤ 1 → E.ConstantFamily.maxInProof_15 (E.ConstantFamily.subgroupEquivEval dep) * k * ε ≤ 1 / k →
  ∀ (A ρ v₀ σ₀ : ℝ) (hA : 0 < A), 0 < v₀ →
  (∀ σ, σ₀ ≤ σ → ∃ P : IdealIndRenameBindData, P.A = A * σ ∧ P.N = ε / A * σ ∧ P.R = ρ * σ ∧ P.ε = ε ∧ P.SubringLamCondition (fIff dep) (σ ^ 2) ∧
    v₀ ≤ P.r * volume.real (coeffCondition (WittCoordinatePolynomials.elimInr dep) P.N)) →
  PrimeNeZeroCondition_88 dep n k ⟨A, ε, hA, hε⟩ (v₀ / 2) (max σ₀ (max 2 (|ρ + ε * (ε / A)| + 2)))

end Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepFrobeniusTheory
