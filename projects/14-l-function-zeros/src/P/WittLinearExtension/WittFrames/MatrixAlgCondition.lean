module

public import P.WittLinearExtension.TeichmullerFibres.LamGamCondition
public import P.WittLinearExtension.WittFrames.CombAddIdentityMatrixCombData
public import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.PrimePowerFiltrationSystem
public import P.Framework.GaussianModelRealization.PartitionPaths.ResidueGaussianGeometry
public import P.WittLinearExtension.WittFrames.DepthClip
public import P.Framework.GaussianModelRealization.PartitionPaths.Coord
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.WeightedProjectiveModel
public import P.Framework.SubmoduleSystems.MeasuredSystems.FiniteMassSubmoduleSystemSub

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization.FramesImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArtinLSeries.WittLinearExtension
open ArithmeticProofFramework.PrimePowerModules (SubMatrixLowRelEqCases CondSuccCondition isHomogeneousInProof)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ}

def SubmoduleZModCondition_11 (ξ : SubmoduleZModCarrier W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MixedSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) a b,
    IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w → ξ Z w (a + b) = ξ Z w a ⊞₂ ξ Z w b

def SubmoduleZModCondition_12 (ξ : SubmoduleZModCarrier W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MixedSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p))
    (t : ℝ≥0) a, IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w → ξ Z w (t • a) = t • ξ Z w a

def SubmoduleZModCondition_13 (ξ : SubmoduleZModCarrier W n) (κ : ℝ) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → MixedSampleSpace → ZMod (p ^ n))
    (w : Matrix σ A (WittVectorSubfieldCarrier p)) a b, IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w →
    conePairing (ξ Z w a) (ξ Z w b) = ∑ x, ∑ y, (a x : ℝ) * Ultralimits.cardEqT σ n κ x y * b y

def SubmoduleZModCondition_17 (ξ : SubmoduleZModCarrier W n) : Prop :=
  ∀ {A σ τ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [Fintype τ] (Z : A → MixedSampleSpace → ZMod (p ^ n))
    (w : Matrix σ A (WittVectorSubfieldCarrier p)) (i : τ ↪ σ) a, IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w → (∀ q, q.1 ∉ Set.range i → a q = 0) →
    ξ Z w a = ξ Z (w.submatrix i id) fun q => a (i q.1, q.2)

def SubmoduleZModCondition_7 (ξ : SubmoduleZModCarrier W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MixedSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) a,
    IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w → SubMatrixLowRelEqCases (ξ Z w a)

def SubmoduleZModCondition_10 (ξ : SubmoduleZModCarrier W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MixedSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) a
    (u : σ → WittVectorSubfieldCarrier p), IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w → (∀ α, IsUnit (u α)) →
    ξ Z (Matrix.of fun α l => u α * w α l) a = ξ Z w a

def SubmoduleZModCondition_19 (ξ : SubmoduleZModCarrier W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → MixedSampleSpace → ZMod (p ^ n))
    (w : Matrix σ A (WittVectorSubfieldCarrier p)) a (α γ : σ) (i : ℕ) (χ : WittVectorSubfieldCarrier p), α ≠ γ → IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w →
    (∀ m, subMembership (fun j => a (α, j)) (m + i) ≤ subMembership (fun j => a (γ, j)) m) →
    ξ Z (w.updateRow α (w α + ((p : WittVectorSubfieldCarrier p) ^ i * χ) • w γ)) a = ξ Z w a

def SubmoduleZModCondition_20 (ξ : SubmoduleZModCarrier W n) (l : ℝ≥0) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z Z' : A → MixedSampleSpace → ZMod (p ^ n)) (v : Matrix Unit A (WittVectorSubfieldCarrier p)) (j : Fin n),
    IsUniformLocal (fun ω α => Z α ω) → IsUniformLocal (fun ω α => Z' α ω) → OrthonormalCondition v →
    dist (ξ Z v (Pi.single ((), j) 1)) (ξ Z' v (Pi.single ((), j) 1)) ≤
      4 * (l * n) * ∑ α, √(ResidueGeometry.H fun ω => Z α ω - Z' α ω)

def matrixInProof_184 {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (l : A) (c : ℕ) (t : ResidueGeometry.PrimeFieldClosure p) :
    Matrix Unit (A ⊕ B) (WittVectorSubfieldCarrier p) :=
  Matrix.of fun _ x => if x = Sum.inr b then 1 else if x = Sum.inl l then (p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p t else 0

def MatrixAlgCondition (ξ : SubmoduleZModCarrier W n) {B : Type} [Fintype B] [DecidableEq B] (g : Matrix B B (WittVectorSubfieldCarrier p)) : Prop :=
  IsUnit g.det ∧ ∀ (Z : B → MixedSampleSpace → ZMod (p ^ n)) {I : Type} {τ : I → Type} [∀ i, Fintype (τ i)] [Finite I]
    (L : ∀ i, Matrix (τ i) B (WittVectorSubfieldCarrier p)) (a : ∀ i, τ i × Fin n → ℝ≥0), IsUniformLocal (fun ω α => Z α ω) → (∀ i, OrthonormalCondition (L i)) →
    ∃ E : B → MixedSampleSpace → ZMod (p ^ n), IsUniformLocal (fun ω α => E α ω) ∧ ∀ ε > 0,
      ∃ (Φ Ψ : W.M.toSubmoduleSystem.Hom W.M.toSubmoduleSystem) (hΦ : FiniteMassSubmoduleSystem.SubAppCondition Φ) (hΨ : FiniteMassSubmoduleSystem.SubAppCondition Ψ),
        (∀ y, isHomogeneousInProof hΦ (isHomogeneousInProof hΨ y) = y) ∧ ∀ i, CondSuccCondition (isHomogeneousInProof hΦ (ξ E (L i) (a i))) (ξ Z (L i * g) (a i)) ε

end ArtinLSeries.WittLinearExtension.ModuleRealization.FramesImpl
