import P.AbcPolynomialMethod.ArtinHasseExponentials.ArithmeticCondition

open Filter Topology
open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.MixedDepthWittComparison
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.PrimePowerModules.WittCellGeometry ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.E.ConstantFamily Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (ResidueGaussianGeometry)

section TruncCarrier
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

def matrixMatrix_11 (dep : ι → ℕ) (y : ι → WittVectorSubfieldCarrier p) : Matrix (G.matrixInProof_2 dep) (G.matrixInProof_2 dep) (WittVectorSubfieldCarrier p) :=
  Matrix.of (G.finrankIdentity dep y fun a => Pi.single a 1)

def matrixDep_12 (dep : ι → ℕ) : G.matrixInProof_2 dep → G.matrixInProof_2 dep → WittVectorSubfieldCarrier p := fun a => Pi.single a 1
end TruncCarrier

def PrimeNeZeroCondition_67 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] {ι A : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (y : ι → WittVectorSubfieldCarrier p) (w : G.matrixInProof_2 dep → A → WittVectorSubfieldCarrier p),
    OrthonormalCondition (matrixMatrix_11 dep y) ∧ Matrix.of (G.finrankIdentity dep y w) = matrixMatrix_11 dep y * Matrix.of w

def SubmoduleTendstoCondition_2 : Prop := ∀ {α L : Type} [CompleteRankLattice L] (x : submoduleInProof_6 α) (f : α → L2Filtration L) (b : α → ℝ),
  Tendsto (fun ε => RealValuedLattice.val (x.eval fun a => (f a).step (b a - ε))) (𝓝[>] 0)
    (𝓝 (RealValuedLattice.val (x.eval fun a => (f a).step (b a))))

def SubmoduleLatticeHomCondition : Prop := ∀ {α L : Type} [CompleteRankLattice L] (x : submoduleInProof_6 α) (f g : α → L2Filtration L) (b : α → ℝ),
  (∀ ε > 0, ∃ Θ : LatticeHom L L, (∀ u, RealValuedLattice.val (Θ u) = RealValuedLattice.val u) ∧
    x.ForAllDataInProof fun a => ∀ c, Θ ((f a).step c) ≤ (g a).step (c - ε) ∧ (g a).step c ≤ Θ ((f a).step (c - ε))) →
  RealValuedLattice.val (x.eval fun a => (f a).step (b a)) = RealValuedLattice.val (x.eval fun a => (g a).step (b a))

def PrimeNeZeroCondition_80 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGaussianGeometry p) (n : ℕ) (ζ : BotStepLinesCases W n)
  (ξ : SubmoduleZModCarrier W n) (κ : ℝ) (l : ℝ≥0) {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
  (dep : ι → ℕ) (Z : A → MixedSampleSpace → ZMod (p ^ n)) (w : G.matrixInProof_2 dep → A → WittVectorSubfieldCarrier p) (σ : ℝ) (x : submoduleInProof_6 (G.DepTightData dep (ι → WittVectorSubfieldCarrier p))),
    ModFibreTransportBotData ζ ξ κ l → IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition (Matrix.of w) →
    ∃ E : G.matrixInProof_2 dep → MixedSampleSpace → ZMod (p ^ n), IsUniformLocal (fun ω α => E α ω) ∧
      RealValuedLattice.val (x.eval (subInProof_29 ξ Z w σ)) = RealValuedLattice.val (x.eval (subInProof_29 ξ E (matrixDep_12 dep) σ))

def PrimeNeZeroCondition_73 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGaussianGeometry p) (n : ℕ) (ζ : BotStepLinesCases W n)
  (ξ : SubmoduleZModCarrier W n) (κ : ℝ) (l : ℝ≥0) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (E E' : G.matrixInProof_2 dep → MixedSampleSpace → ZMod (p ^ n)) (σ : ℝ) (x : submoduleInProof_6 (G.DepTightData dep (ι → WittVectorSubfieldCarrier p))),
    ModFibreTransportBotData ζ ξ κ l → IsUniformLocal (fun ω α => E α ω) → IsUniformLocal (fun ω α => E' α ω) →
    RealValuedLattice.val (x.eval (subInProof_29 ξ E (matrixDep_12 dep) σ)) = RealValuedLattice.val (x.eval (subInProof_29 ξ E' (matrixDep_12 dep) σ))

end Arithmetic.AllDegreesForm.MixedDepthWittComparison
