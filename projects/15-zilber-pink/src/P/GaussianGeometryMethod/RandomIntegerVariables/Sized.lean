import P.GaussianGeometryMethod.RandomIntegerVariables.Polynomial
import P.GaussianGeometryMethod.RandomIntegerVariables.MeasureProdCondition
import P.GaussianGeometryMethod.RandomIntegerVariables.OfDiscreteIndepFun

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits

abbrev submoduleInProof_16 := MixedSampleSpace → ℤ
variable {σ τ : Type} [Fintype σ] [Fintype τ]

def castGtNeSec (Z : σ → submoduleInProof_16) : Measure (σ → ℤ) := productUniformMeasure.map fun ω α => Z α ω
def LocMeasureCondition (Z : σ → submoduleInProof_16) (z : σ → ℝ) (π : ℝ) : Prop :=
  (∀ α, Loc (Z α)) ∧ fderivEqAdd (castGtNeSec Z) (Measure.pi fun α => measureInProof_4 (z α)) ≤ π
def SizedImpl (X : submoduleInProof_16) (x π : ℝ) : Prop := Loc X ∧ fderivEqAdd (productUniformMeasure.map X) (measureInProof_4 x) ≤ π
def subalgebraMvPolynomial (Z Z' : σ → submoduleInProof_16) (π : ℝ) : Prop := eventProbability (fun ω => ∃ α, Z α ω ≠ Z' α ω) ≤ π
def MeasureSubgroupEquivCondition (Z : σ → submoduleInProof_16) (Q : σ → ℕ) (π : ℝ) : Prop :=
  fderivEqAdd (productUniformMeasure.map fun ω α => Z α ω % (Q α : ℤ)) (Measure.pi fun α => measureInProof_6 (Q α : ℤ)) ≤ π
def submoduleInProof_21 (g : subgroupEquiv) (Z : σ → submoduleInProof_16) : σ → submoduleInProof_16 := fun α => moveVar g (Z α)
def submoduleInProof_42 [DecidableEq σ] (Z : σ → submoduleInProof_16) (α γ : σ) (β χ : ℤ) : σ → submoduleInProof_16 :=
  Function.update Z α fun ω => β * Z α ω + χ * Z γ ω
def DependsOnMeasureCondition (V : τ → submoduleInProof_16) (w : τ → ℝ) (I' : Finset MixedAlphabetIndex) : Prop :=
  (∀ β, DependsOn (V β) (I' : Set MixedAlphabetIndex)) ∧ castGtNeSec V = Measure.pi fun β => measureInProof_4 (w β)
def expNeZero_8 (x y : ℝ) (u : ℕ) : ℝ := 2 * (Real.exp y / u + 1) / Real.exp x + 2 * u / Real.exp y + 2 / Real.exp x
def ZModCondition [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → submoduleInProof_16) (E : σ → MixedSampleSpace → ZMod q) (p : ℝ) : Prop :=
  IsUniformLocal (fun ω α => E α ω) ∧ eventProbability (fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q)) ≤ p

end Arithmetic.E
