import P.AbcPolynomialMethod.WittExtensionAxioms.ExistsAtTop
import P.AbcPolynomialMethod.WittExtensionAxioms.OfFnTorUnits
import P.ResidueGeometry.PrimeErrorTerms.LamSubmoduleCondition
import P.AbcPolynomialMethod.AllDegreesAbc.ArithmeticAllDegreesFormCondition

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction
open ArithmeticProofFramework.PrimePowerModules (SubMatrixLowRelEqCases SubmoduleZModSubfieldModulesData CondSuccCondition subgroupSub)

variable {p : ℕ} [Fact p.Prime] [NeZero p]

def SubmoduleZModCarrier (W : ResidueGeometry.ResidueGaussianGeometry p) (n : ℕ) : Type 1 :=
  ∀ {A σ : Type} [Fintype A] [Fintype σ], (A → MixedSampleSpace → ZMod (p ^ n)) → Matrix σ A (WittVectorSubfieldCarrier p) →
      (σ × Fin n → ℝ≥0) → W.M.F

def OrthonormalCondition {A σ : Type} (w : Matrix σ A (WittVectorSubfieldCarrier p)) : Prop :=
  LinearIndependent (ResidueGeometry.PrimeFieldClosure p) fun α l => (w α l).coeff 0

def matrixInProof_83 {A σ B : Type} [Fintype B] [DecidableEq σ] (top bot : B → σ) (s : WittVectorSubfieldCarrier p)
    (w : Matrix σ A (WittVectorSubfieldCarrier p)) :
    Matrix σ A (WittVectorSubfieldCarrier p) := fun α l => w α l + ∑ β, if top β = α then s * w (bot β) l else 0

def arithmeticAllDegreesForm_4 {n : ℕ} (j : Fin n) : Bool × Fin n → ℝ≥0 := fun x =>
  if x.1 then (if (x.2 : ℕ) + 1 = j then 1 else 0) else if x.2 = j then 1 else 0

def onePointSubfield_2 (s : WittVectorSubfieldCarrier p) : OnePoint (ResidueGeometry.PrimeFieldClosure p) := (s.coeff 0 : ResidueGeometry.PrimeFieldClosure p)

variable {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ}

structure BaseSubmoduleZModBotData (ζ : BotStepLinesCases W n) (ξ : SubmoduleZModCarrier W n) (κ : ℝ) : Prop where
  base : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MixedSampleSpace → ZMod (p ^ n)) a,
      IsUniformLocal (fun ω α => E α ω) →
    ξ E 1 a = ζ E a
  pull : ∀ {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype σ]
    (Z : A' → MixedSampleSpace → ZMod (p ^ n)) (L : Matrix A A' ℤ) (w : Matrix σ A (WittVectorSubfieldCarrier p)) a,
        IsUniformLocal (fun ω α => Z α ω) →
    IsUniformLocal (fun ω α => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) → OrthonormalCondition w →
    ξ (fun α ω => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) w a =
        ξ Z (w * L.map (Int.cast : ℤ → WittVectorSubfieldCarrier p)) a
  zMod_5 : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MixedSampleSpace → ZMod (p ^ n))
      (w : Matrix σ A (WittVectorSubfieldCarrier p)) a
    (g : subgroupEquiv), IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w → g • ξ Z w a = ξ (fun α => moveVar g (Z α)) w a
  add : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MixedSampleSpace → ZMod (p ^ n))
      (w : Matrix σ A (WittVectorSubfieldCarrier p)) a b,
    IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w → ξ Z w (a + b) = ξ Z w a ⊞₂ ξ Z w b
  smul : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MixedSampleSpace → ZMod (p ^ n))
      (w : Matrix σ A (WittVectorSubfieldCarrier p))
    (t : ℝ≥0) a, IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w → ξ Z w (t • a) = t • ξ Z w a
  gram : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
      (Z : A → MixedSampleSpace → ZMod (p ^ n))
    (w : Matrix σ A (WittVectorSubfieldCarrier p)) a b, IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w →
    conePairing (ξ Z w a) (ξ Z w b) = ∑ x, ∑ y, (a x : ℝ) * Ultralimits.cardEqT σ n κ x y * b y
  sub : ∀ {A σ τ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [Fintype τ]
      (Z : A → MixedSampleSpace → ZMod (p ^ n))
    (w : Matrix σ A (WittVectorSubfieldCarrier p)) (i : τ ↪ σ) a, IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w →
        (∀ q, q.1 ∉ Set.range i → a q = 0) →
    ξ Z w a = ξ Z (w.submatrix i id) fun q => a (i q.1, q.2)
  normal : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MixedSampleSpace → ZMod (p ^ n))
      (w : Matrix σ A (WittVectorSubfieldCarrier p)) a,
    IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w → SubMatrixLowRelEqCases (ξ Z w a)
  unit : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MixedSampleSpace → ZMod (p ^ n))
      (w : Matrix σ A (WittVectorSubfieldCarrier p)) a
    (u : σ → WittVectorSubfieldCarrier p), IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w → (∀ α, IsUnit (u α)) →
    ξ Z (Matrix.of fun α l => u α * w α l) a = ξ Z w a
  mvPolynomialDvdAeval : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
      (Z : A → MixedSampleSpace → ZMod (p ^ n))
    (w : Matrix σ A (WittVectorSubfieldCarrier p)) a (α γ : σ) (i : ℕ) (χ : WittVectorSubfieldCarrier p), α ≠ γ → IsUniformLocal (fun ω α => Z α ω) →
        OrthonormalCondition w →
    (∀ m, subMembership (fun j => a (α, j)) (m + i) ≤ subMembership (fun j => a (γ, j)) m) →
    ξ Z (w.updateRow α (w α + ((p : WittVectorSubfieldCarrier p) ^ i * χ) • w γ)) a = ξ Z w a

def SubmoduleZModCondition_21 (ξ : SubmoduleZModCarrier W n) (l : ℝ≥0) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z Z' : A → MixedSampleSpace → ZMod (p ^ n))
      (w : Matrix σ A (WittVectorSubfieldCarrier p)) a,
    IsUniformLocal (fun ω α => Z α ω) → IsUniformLocal (fun ω α => Z' α ω) → OrthonormalCondition w →
    dist (ξ Z w a) (ξ Z' w a) ≤ 4 * (l * n * ∑ x, (a x : ℝ)) * ∑ α,
        √(ResidueGeometry.H fun ω => Z α ω - Z' α ω)

def SubmoduleZModCondition_15 (ξ : SubmoduleZModCarrier W n) (κ : ℝ) : Prop :=
  ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → MixedSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) a (top bot : B → σ) (k : ℕ)
    (N : Fin k → ℤ)
    (u : Fin k → W.M.F) (s : WittVectorSubfieldCarrier p), IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w →
        Function.Injective (Sum.elim top bot) →
    (∀ β, SubMembershipCondition (fun j => a (top β, j)) fun j => a (bot β, j)) →
        Function.Injective (fun v => (N v : ZMod p)) →
    (∀ v, IsUnit (s - (N v : WittVectorSubfieldCarrier p))) →
    ∑ v, radius (ξ Z w a) * (radius (ξ Z w a) - dist (u v) (ξ Z (matrixInProof_83 top bot (N v : WittVectorSubfieldCarrier p) w) a)) -
        ∑ β, (eNNRealLeMetric n κ (fun j => a (top β, j)) - eNNRealLeMetric n κ fun j => a (bot β, j)) ≤
      conePairing (evalIdentity_7 p (fun v => onePointAlgebraicClosure (N v : ZMod p)) u (onePointSubfield_2 s)) (ξ Z (matrixInProof_83 top bot s w) a)

def SubmoduleZModCondition_25 (ξ : SubmoduleZModCarrier W n) (κ : ℝ) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MixedSampleSpace → ZMod (p ^ n)) (w : Matrix Bool A (WittVectorSubfieldCarrier p))
      (j : Fin n)
    (k : ℕ) (N : Fin (k + 2) → ℤ) (c : Fin (k + 2) → ℝ≥0) (s : WittVectorSubfieldCarrier p), IsUniformLocal (fun ω α => Z α ω) →
        OrthonormalCondition w →
    Function.Injective (fun v => (N v : ZMod p)) → (∀ v, IsUnit (s - (N v : WittVectorSubfieldCarrier p))) → c 0 = 1 →
        c 1 = 1 → (∀ v, c v ≤ 1) →
    dist (evalIdentity_7 p (fun v => onePointAlgebraicClosure (N v : ZMod p))
        (fun v => c v • ξ Z (matrixInProof_83 (fun _ : Unit => false) (fun _ => true) (N v : WittVectorSubfieldCarrier p) w)
            (arithmeticAllDegreesForm_4 j))
        (onePointSubfield_2 s))
      ((∑ v, c v) • ξ Z (matrixInProof_83 (fun _ : Unit => false) (fun _ => true) s w) (arithmeticAllDegreesForm_4 j)) ≤
          √(2 * κ)

def SubmoduleZModCondition_4 (ξ : SubmoduleZModCarrier W n) : Prop :=
  ∀ {A σ I : Type} {τ : I → Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
      [∀ i, Fintype (τ i)] [Finite I]
    (Z : A → MixedSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) (L : ∀ i, Matrix (τ i) σ (WittVectorSubfieldCarrier p))
    (a : ∀ i, τ i × Fin n → ℝ≥0),
    IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w → (∀ i, OrthonormalCondition (L i)) →
    ∃ E : σ → MixedSampleSpace → ZMod (p ^ n), IsUniformLocal (fun ω α => E α ω) ∧ ∀ ε > 0,
      ∃ (Φ Ψ : W.M.toSubmoduleSystem.Hom W.M.toSubmoduleSystem) (hΦ : FiniteMassSubmoduleSystem.SubAppCondition Φ) (hΨ : FiniteMassSubmoduleSystem.SubAppCondition Ψ),
        (∀ y, PrimePowerModules.isHomogeneousInProof hΦ (PrimePowerModules.isHomogeneousInProof hΨ y) = y) ∧
        ∀ i, CondSuccCondition (PrimePowerModules.isHomogeneousInProof hΦ (ξ E (L i) (a i))) (ξ Z (L i * w) (a i)) ε

def matrixInProof_177 {σ : Type} [DecidableEq σ] (β : σ) (z : WittVectorSubfieldCarrier p) : Matrix Unit (σ × Bool) (WittVectorSubfieldCarrier p) :=
  Matrix.of fun _ x => if x = (β, false) then 1 else if x = (β, true) then z else 0

def SubmoduleZModCondition_8 (ζ : BotStepLinesCases W n) (ξ : SubmoduleZModCarrier W n) (κ : ℝ) : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ) (hj : ∀ β, j β < n)
      (E : σ × Bool → MixedSampleSpace → ZMod (p ^ n)),
    IsUniformLocal (fun ω α => E α ω) → ∃ b : SubmoduleZModSubfieldModulesData ζ κ j E, ∀ β (z : WittVectorSubfieldCarrier p), ∃ c : ℝ, ∀ᶠ D in atTop,
        ∀ x : WittVectorSubfieldCarrier p,
      (WittVector.frobenius)^[D + j β] x = z →
        CondSuccCondition (subgroupSub (PrimePowerModules.ofFnTorUnits (n := j β + 1) (fun y => ((b.X β).finsuppEqAdd y).map (b.logLeNatAbs β)) D x) •
            (((b.X β).finsuppEqAdd 0).map (b.logLeNatAbs β)).up)
          (ξ E (matrixInProof_177 β z) (Pi.single ((), ⟨j β, hj β⟩) 1)) (c / (p : ℝ) ^ D)

structure ModFibreTransportBotData (ζ : BotStepLinesCases W n) (ξ : SubmoduleZModCarrier W n) (κ : ℝ) (l : ℝ≥0) : Prop where
  exact : PrimePowerModules.ValuationSubringMvPolynomial ζ κ
  matrixNeZero : BaseSubmoduleZModBotData ζ ξ κ
  mod : SubmoduleZModCondition_21 ξ l
  aevalEqAlgebraMap : SubmoduleZModCondition_15 ξ κ
  fibre : SubmoduleZModCondition_25 ξ κ
  transport : SubmoduleZModCondition_4 ξ
  action : SubmoduleZModCondition_8 ζ ξ κ

def LamCondition_5 {η : ℝ} {Λ : Finset ℝ} (𝒥 : ResidueGeometry.ExpSymSubmoduleValuationSubringData W n η Λ) : Prop :=
  Λ.Nonempty → (∀ l ∈ Λ, ResidueGeometry.window η l ⊆ PrimePowerModules.windowRange p) → ∀ lam : ℝ≥0,
      (∀ l ∈ Λ, ResidueGeometry.hiEnd η l ≤ lam) →
    ∃ (ζ : BotStepLinesCases W n) (ξ : SubmoduleZModCarrier W n), SubmoduleZModSmulOnePointData ζ (PrimePowerModules.zetaInProof η Λ) (PrimePowerModules.zetaInProof_2 η Λ) lam ∧
      ModFibreTransportBotData ζ ξ (PrimePowerModules.zetaInProof η Λ) lam ∧
      ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MixedSampleSpace → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0),
        IsUniformLocal (fun ω α => E α ω) →
        dist (ζ E a) (tendstoGtElimDistinct 𝒥 E a) ^ 2 ≤ n * (∑ q, (a q : ℝ)) ^ 2 *
            ((η * lam) ^ 2 * (Λ.card * ResidueGeometry.windowMass η))

end Arithmetic.AllDegreesForm
