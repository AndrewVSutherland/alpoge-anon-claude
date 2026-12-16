import P.ResidueGeometry.WittLinearExtensions.LamCondition2
import P.ResidueGeometry.WittVectorReduction.PrimeSubfieldCondition

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {n : ℕ}

def matrixInProof_289 {A : Type} (r : A → WittVectorSubfieldCarrier p) : Matrix Unit A (WittVectorSubfieldCarrier p) := Matrix.of fun _ => r

def singleWittVector {A L : Type} [Fintype L] [DecidableEq A] (k : L → A) (c : L → ℕ) (t : L → PrimeFieldClosure p) : A → WittVectorSubfieldCarrier p :=
  ∑ l, Pi.single (k l) ((p : WittVectorSubfieldCarrier p) ^ c l * WittVector.teichmuller p (t l))

def elimMatrix_3 (ξ : SubmoduleZModCarrier W n) {A L N : Type} [Fintype A] [Fintype L] [Fintype N] [DecidableEq A] [DecidableEq L]
    [DecidableEq N] (Z : A → MixedSampleSpace → ZMod (p ^ n)) (V : N × L → MixedSampleSpace → ZMod (p ^ n)) (k : L → A) (c : L → ℕ)
    (t : L → PrimeFieldClosure p) (j : Fin n) (i : N) : W.M.F :=
  ξ (Sum.elim Z V) (matrixInProof_289 (Sum.elim 0 fun q => if q.1 = i then 1 else 0)) (Pi.single ((), j) 1) ⊞₂
    ResidueGeometry.boxSum Finset.univ fun l => ξ (Sum.elim Z V)
      (matrixInProof_289 (Sum.elim (Pi.single (k l) ((p : WittVectorSubfieldCarrier p) ^ c l * WittVector.teichmuller p (t l))) (Pi.single (i, l) 1)))
      (Pi.single ((), j) 1)

def PrimeNeZeroCondition_41 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGaussianGeometry p) (n : ℕ) (ζ : BotStepLinesCases W n) (ξ : SubmoduleZModCarrier W n) (κ : ℝ),
    BaseSubmoduleZModBotData ζ ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MixedSampleSpace → ZMod (p ^ n)) (N L : ℕ)
      (V : Fin (N + 1) × Fin L → MixedSampleSpace → ZMod (p ^ n)) (k : Fin L → A) (c : Fin L → ℕ) (t : Fin L → PrimeFieldClosure p) (j : Fin n),
      IsUniformLocal (fun ω α => Sum.elim Z V α ω) → OrthonormalCondition (matrixInProof_289 (singleWittVector k c t)) →
      dist (ξ Z (matrixInProof_289 (singleWittVector k c t)) (Pi.single ((), j) 1))
          (ResidueGeometry.boxSum Finset.univ fun i => ((N + 1 : ℕ) : ℝ≥0)⁻¹ • elimMatrix_3 ξ Z V k c t j i) ^ 2 ≤
        L * ((j : ℝ) + 1) * κ / (N + 1)

def LamCondition_29 : Prop := PrimeSubfieldCondition_4 → PrimeNeZeroCondition_41 → LamSubmoduleCondition_9 →
  PrimeNeZeroCondition_3 fun S U lam m => LamSubmoduleCondition_2 S U lam m DerivationMatrixPosValuationData → LamSubmoduleCondition_2 S U lam m fun _ => True

end Arithmetic.AllDegreesForm.ModFibreTransportBotData
