import P.ResidueGeometry.TeichmullerMatrices.MatrixAlgCondition

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.AllDegreesForm
open ArithmeticProofFramework.PrimePowerModules (SubMatrixLowRelEqCases CondSuccCondition isHomogeneousInProof)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ}

def matrixInProof_460 {A : Type} (r : A → WittVectorSubfieldCarrier p) : Matrix Unit A (WittVectorSubfieldCarrier p) := Matrix.of fun _ => r

def isLtInProof_3 (j : Fin n) : Fin n := ⟨n - 1, by have := j.isLt; omega⟩

def SubmoduleZModCondition_34 (ξ : SubmoduleZModCarrier W n) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MixedSampleSpace → ZMod (p ^ n)) (V : MixedSampleSpace → ZMod (p ^ n)) (v : A → WittVectorSubfieldCarrier p)
    (j : Fin n), IsUniformLocal (fun ω α => Sum.elim Z (fun _ : Unit => V) α ω) → OrthonormalCondition (matrixInProof_460 v) →
    (ξ (Sum.elim Z fun _ : Unit => V) (matrixInProof_460 (Sum.elim v 0)) (Pi.single ((), j) 1) ⊞₂
        ξ (Sum.elim Z fun _ : Unit => V) (matrixInProof_460 (Sum.elim 0 1))
          (fun q => if (q.2 : ℕ) + j + 2 = n then 1 else 0)) ⊞₂
      ξ (Sum.elim Z fun _ : Unit => V) (matrixInProof_460 (Sum.elim 0 1)) (Pi.single ((), isLtInProof_3 j) 1) =
    ξ (Sum.elim Z fun _ : Unit => V) (matrixInProof_460 (Sum.elim ((p : WittVectorSubfieldCarrier p) ^ (n - 1 - j) • v) 1))
        (Pi.single ((), isLtInProof_3 j) 1) ⊞₂
      ξ (Sum.elim Z fun _ : Unit => V) (matrixInProof_460 (Sum.elim 0 1)) (Pi.single ((), isLtInProof_3 j) 1)

def SubmoduleZModCondition_33 (ξ : SubmoduleZModCarrier W n) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MixedSampleSpace → ZMod (p ^ n)) (N : ℕ) (V : Fin (N + 1) → MixedSampleSpace → ZMod (p ^ n))
    (b : Fin n → ℝ≥0), IsUniformLocal (fun ω α => Sum.elim Z V α ω) →
    radius (((N + 1 : ℕ) : ℝ≥0)⁻¹ • succBoxMem (fun s => if h : s < N + 1 then
            ξ (Sum.elim Z V) (matrixInProof_460 (Pi.single (Sum.inr ⟨s, h⟩) 1)) (fun q => b q.2) else 0) (N + 1)) ^ 2 =
      radius (ξ (Sum.elim Z V) (matrixInProof_460 (Pi.single (Sum.inr 0) 1)) (fun q => b q.2)) ^ 2 / (N + 1)

def ArithmeticAllDegreesFormCondition_95 : Prop := PrimeSubfieldCondition_2 → PrimeNeZeroCondition_5 fun ζ ξ κ => SubmoduleZModCondition_4 ξ → BaseSubmoduleZModBotData ζ ξ κ → SubmoduleZModCondition_34 ξ

def ArithmeticAllDegreesFormCondition_88 : Prop := PrimeNeZeroCondition_5 fun ζ ξ κ => BaseSubmoduleZModBotData ζ ξ κ → SubmoduleZModCondition_33 ξ

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.FramesImpl
