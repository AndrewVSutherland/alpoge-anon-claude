module

public import P.AbcPolynomialMethod.WittExtensionAxioms.ExistsAtTop
public import P.AbcPolynomialMethod.WittExtensionAxioms.OfFnTorUnits
public import P.ResidueGeometry.PrimeErrorTerms.LamSubmoduleCondition
public import P.AbcPolynomialMethod.WittExtensionAxioms.WittVectorSubfieldCarrier
public import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.WittLinearExtension
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction
open ArithmeticProofFramework.PrimePowerModules (SubMatrixLowRelEqCases SubmoduleZModSubfieldModulesData CondSuccCondition subgroupSub)

variable {p : ℕ} [Fact p.Prime] [NeZero p]

def SubmoduleZModCarrier (W : ResidueGeometry.ResidueGaussianGeometry p) (n : ℕ) : Type 1 :=
  ∀ {A σ : Type} [Fintype A] [Fintype σ], (A → MixedSampleSpace → ZMod (p ^ n)) → Matrix σ A (WittVectorSubfieldCarrier p) → (σ × Fin n → ℝ≥0) → W.M.F

def OrthonormalCondition {A σ : Type} (w : Matrix σ A (WittVectorSubfieldCarrier p)) : Prop :=
  LinearIndependent (ResidueGeometry.PrimeFieldClosure p) fun α l => (w α l).coeff 0

def matrixInProof_83 {A σ B : Type} [Fintype B] [DecidableEq σ] (top bot : B → σ) (s : WittVectorSubfieldCarrier p) (w : Matrix σ A (WittVectorSubfieldCarrier p)) :
    Matrix σ A (WittVectorSubfieldCarrier p) := fun α l => w α l + ∑ β, if top β = α then s * w (bot β) l else 0

def arithmeticAllDegreesForm_4 {n : ℕ} (j : Fin n) : Bool × Fin n → ℝ≥0 := fun x =>
  if x.1 then (if (x.2 : ℕ) + 1 = j then 1 else 0) else if x.2 = j then 1 else 0

def onePointSubfield_2 (s : WittVectorSubfieldCarrier p) : OnePoint (ResidueGeometry.PrimeFieldClosure p) := (s.coeff 0 : ResidueGeometry.PrimeFieldClosure p)

variable {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ}

structure BaseSubmoduleZModBotData (ζ : BotStepLinesCases W n) (ξ : SubmoduleZModCarrier W n) (κ : ℝ) : Prop where
  base : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MixedSampleSpace → ZMod (p ^ n)) a, IsUniformLocal (fun ω α => E α ω) →
    ξ E 1 a = ζ E a
  pull : ∀ {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype σ]
    (Z : A' → MixedSampleSpace → ZMod (p ^ n)) (L : Matrix A A' ℤ) (w : Matrix σ A (WittVectorSubfieldCarrier p)) a, IsUniformLocal (fun ω α => Z α ω) →
    IsUniformLocal (fun ω α => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) → OrthonormalCondition w →
    ξ (fun α ω => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) w a = ξ Z (w * L.map (Int.cast : ℤ → WittVectorSubfieldCarrier p)) a
  zMod_5 : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MixedSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) a
    (g : subgroupEquiv), IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w → g • ξ Z w a = ξ (fun α => moveVar g (Z α)) w a
  add : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MixedSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) a b,
    IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w → ξ Z w (a + b) = ξ Z w a ⊞₂ ξ Z w b
  smul : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MixedSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p))
    (t : ℝ≥0) a, IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w → ξ Z w (t • a) = t • ξ Z w a
  gram : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → MixedSampleSpace → ZMod (p ^ n))
    (w : Matrix σ A (WittVectorSubfieldCarrier p)) a b, IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w →
    conePairing (ξ Z w a) (ξ Z w b) = ∑ x, ∑ y, (a x : ℝ) * Ultralimits.cardEqT σ n κ x y * b y
  sub : ∀ {A σ τ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [Fintype τ] (Z : A → MixedSampleSpace → ZMod (p ^ n))
    (w : Matrix σ A (WittVectorSubfieldCarrier p)) (i : τ ↪ σ) a, IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w → (∀ q, q.1 ∉ Set.range i → a q = 0) →
    ξ Z w a = ξ Z (w.submatrix i id) fun q => a (i q.1, q.2)
  normal : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MixedSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) a,
    IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w → SubMatrixLowRelEqCases (ξ Z w a)
  unit : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MixedSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) a
    (u : σ → WittVectorSubfieldCarrier p), IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w → (∀ α, IsUnit (u α)) →
    ξ Z (Matrix.of fun α l => u α * w α l) a = ξ Z w a
  mvPolynomialDvdAeval : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → MixedSampleSpace → ZMod (p ^ n))
    (w : Matrix σ A (WittVectorSubfieldCarrier p)) a (α γ : σ) (i : ℕ) (χ : WittVectorSubfieldCarrier p), α ≠ γ → IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w →
    (∀ m, subMembership (fun j => a (α, j)) (m + i) ≤ subMembership (fun j => a (γ, j)) m) →
    ξ Z (w.updateRow α (w α + ((p : WittVectorSubfieldCarrier p) ^ i * χ) • w γ)) a = ξ Z w a

def SubmoduleZModCondition_4 (ξ : SubmoduleZModCarrier W n) : Prop :=
  ∀ {A σ I : Type} {τ : I → Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [∀ i, Fintype (τ i)] [Finite I]
    (Z : A → MixedSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) (L : ∀ i, Matrix (τ i) σ (WittVectorSubfieldCarrier p)) (a : ∀ i, τ i × Fin n → ℝ≥0),
    IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w → (∀ i, OrthonormalCondition (L i)) →
    ∃ E : σ → MixedSampleSpace → ZMod (p ^ n), IsUniformLocal (fun ω α => E α ω) ∧ ∀ ε > 0,
      ∃ (Φ Ψ : W.M.toSubmoduleSystem.Hom W.M.toSubmoduleSystem) (hΦ : FiniteMassSubmoduleSystem.SubAppCondition Φ) (hΨ : FiniteMassSubmoduleSystem.SubAppCondition Ψ),
        (∀ y, PrimePowerModules.isHomogeneousInProof hΦ (PrimePowerModules.isHomogeneousInProof hΨ y) = y) ∧
        ∀ i, CondSuccCondition (PrimePowerModules.isHomogeneousInProof hΦ (ξ E (L i) (a i))) (ξ Z (L i * w) (a i)) ε

end ArtinLSeries.WittLinearExtension
