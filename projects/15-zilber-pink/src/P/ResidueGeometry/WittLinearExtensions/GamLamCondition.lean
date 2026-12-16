import P.ResidueGeometry.WittVectorReduction.ArithmeticAllDegreesFormCondition4

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {n : ℕ}

def matrixFinrank (y : WittVectorSubfieldCarrier p) : Matrix Unit Bool (WittVectorSubfieldCarrier p) := Matrix.of fun _ b => if b then y else 1

def submoduleZMod_20 (Z X : MixedSampleSpace → ZMod (p ^ n)) (z : ZMod (p ^ n)) : Bool → MixedSampleSpace → ZMod (p ^ n) :=
  fun b ω => if b then X ω else Z ω + z * X ω

def ZModTorCondition (ξ : SubmoduleZModCarrier W n) (V : Bool → MixedSampleSpace → ZMod (p ^ n)) (L : ZMod (p ^ n) → MatrixZModCondition W.M) : Prop :=
  ∀ (z : ZMod (p ^ n)) (t : (PrimeFieldClosure p)ˣ) (y : WittVectorSubfieldCarrier p) (a : Unit × Fin n → ℝ≥0),
    AtTopCondition_2 p (fun D => subgroupSub ((L z).tor p D (adjoinRoot D t)) • ξ V (matrixFinrank y) a)
      (ξ V (matrixFinrank ((z.val : WittVectorSubfieldCarrier p) + WittVector.teichmuller p ((t⁻¹ : (PrimeFieldClosure p)ˣ) : PrimeFieldClosure p) * (y - (z.val : WittVectorSubfieldCarrier p)))) a)

def ZModMatrixFinrankCondition (ξ : SubmoduleZModCarrier W n) (V : Bool → MixedSampleSpace → ZMod (p ^ n)) (L : ZMod (p ^ n) → MatrixZModCondition W.M) : Prop :=
  ∀ (w : ZMod (p ^ n)) (t : PrimeFieldClosure p) (y : WittVectorSubfieldCarrier p) (a : Unit × Fin n → ℝ≥0),
    AtTopCondition_2 p (fun D => subgroupSub (torUnits L D w (subfieldInProof_7 D t)) • ξ V (matrixFinrank y) a)
      (ξ V (matrixFinrank (y + WittVector.teichmuller p t * (w.val : WittVectorSubfieldCarrier p))) a)

def GamLamCondition {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) (U : Set ℝ) (lam : ℝ≥0) : Prop :=
  ∀ (o : ℕ) (ξ : SubmoduleZModCarrier W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (X : SubfieldActSubgroupZModModulesData o Ω (weightInner p (gam U) (gam U)))
    (φ : Ω.toSubmoduleSystem.Hom W.M.toSubmoduleSystem) (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ), LamGamCondition S U lam o ξ →
    (∀ N, ModulesCondition N → FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.ζ N) = S.wittVectorLow (gam U) lam ι N) → ∀ z : WittVectorSubfieldCarrier p, ∃ c : ℝ, ∀ᶠ D in atTop,
      ∀ x : WittVectorSubfieldCarrier p, (WittVector.frobenius)^[D + o] x = z →
        CondSuccCondition (subgroupSub (ofFnTorUnits (fun y => (X.finsuppEqAdd y).map hφ) D x) • ((X.finsuppEqAdd 0).map hφ).up)
          (ξ (submoduleZMod_20 (isHomogeneousIdentity ι (basisVec 0 : VectorModPow p o)) (isHomogeneousIdentity ι (basisVec 1 : VectorModPow p o)) 0) (matrixFinrank z) (Pi.single ((), Fin.last o) 1))
          (c / (p : ℝ) ^ D)

end Arithmetic.AllDegreesForm.ModFibreTransportBotData
