import P.ResidueGeometry.WittVectorReduction.ArithmeticAllDegreesFormCondition3

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.AllDegreesForm

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ}

def topBot_3 (κ : ℝ) {σ B : Type} [Fintype B] (top bot : B → σ) (a : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ β, (eNNRealLeMetric n κ (fun j => a (top β, j)) - eNNRealLeMetric n κ fun j => a (bot β, j))

def SubmoduleZModCondition_26 (ξ : SubmoduleZModCarrier W n) (κ : ℝ) : Prop :=
  ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → MixedSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) a (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : WittVectorSubfieldCarrier p),
    IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w → Function.Injective (Sum.elim top bot) →
    (∀ β, SubMembershipCondition (fun j => a (top β, j)) fun j => a (bot β, j)) → Function.Injective (fun v => (N v : ZMod p)) →
    (∀ v, IsUnit (s - (N v : WittVectorSubfieldCarrier p))) →
    k * radius (ξ Z w a) ^ 2 - topBot_3 κ top bot a ≤
      conePairing (evalIdentity_7 p (fun v => onePointAlgebraicClosure (N v : ZMod p)) (fun v => ξ Z (matrixInProof_83 top bot (N v : WittVectorSubfieldCarrier p) w) a) (onePointSubfield_2 s))
        (ξ Z (matrixInProof_83 top bot s w) a)

structure SubmoduleZModMatrixBotData (ξ : SubmoduleZModCarrier W n) (κ : ℝ) {A σ B : Type} [Fintype A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → MixedSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) (top bot : B → σ) {k : ℕ} (N : Fin k → ℤ) (s : WittVectorSubfieldCarrier p)
    (a b : σ × Fin n → ℝ≥0) (c : BinaryForms.submonoidEnd (BinaryForms.Frobenius.ofPerfectRing (ResidueGeometry.PrimeFieldClosure p) p) W.M) : Prop where
  fin : c.MatrixSubmonoidEndCondition
  fib : c.ringHomBound (onePointSubfield_2 s) = ξ Z (matrixInProof_83 top bot s w) b
  specIdentity : ∀ᶠ t in cofinite, c.ringHomBound (t : ResidueGeometry.PrimeFieldClosure p) = ξ Z (matrixInProof_83 top bot (WittVector.teichmuller p t) w) b
  deg : ∑ v, conePairing (ξ Z (matrixInProof_83 top bot (N v : WittVectorSubfieldCarrier p) w) a) (ξ Z (matrixInProof_83 top bot (N v : WittVectorSubfieldCarrier p) w) b) -
      topBot_3 κ top bot b ≤ ∑ v, c.isIntegralToSubring (onePointAlgebraicClosure (N v : ZMod p)) (ξ Z (matrixInProof_83 top bot (N v : WittVectorSubfieldCarrier p) w) a) - c.ringHomEqSupport

def SubmoduleZModCondition_27 (ξ : SubmoduleZModCarrier W n) (κ : ℝ) : Prop :=
  ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → MixedSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) a (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : WittVectorSubfieldCarrier p),
    IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w → Function.Injective (Sum.elim top bot) →
    (∀ β, SubMembershipCondition (fun j => a (top β, j)) fun j => a (bot β, j)) → Function.Injective (fun v => (N v : ZMod p)) →
    (∀ v, IsUnit (s - (N v : WittVectorSubfieldCarrier p))) → ∃ c, SubmoduleZModMatrixBotData ξ κ Z w top bot N s a a c

def matrixInProof_163 {A σ : Type} [DecidableEq σ] (α γ : σ) (t : WittVectorSubfieldCarrier p) (w : Matrix σ A (WittVectorSubfieldCarrier p)) : Matrix σ A (WittVectorSubfieldCarrier p) :=
  matrixInProof_83 (fun _ : Unit => α) (fun _ => γ) t w

structure IsUnitRelativeInequalityAtCondition (ξ : SubmoduleZModCarrier W n) (κ : ℝ) {A σ : Type} [Fintype A] [Fintype σ] [DecidableEq σ]
    (Z : A → MixedSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) (α γ : σ) (e : σ × Fin n → ℝ≥0) (F : Finset (ResidueGeometry.PrimeFieldClosure p))
    (c : BinaryForms.submonoidEnd (BinaryForms.Frobenius.ofPerfectRing (ResidueGeometry.PrimeFieldClosure p) p) W.M) : Prop where
  fin : c.MatrixSubmonoidEndCondition
  dg : c.ringHomEqSupport ≤ eNNRealLeMetric n κ (fun j => e (α, j)) - eNNRealLeMetric n κ fun j => e (γ, j)
  fib : ∃ B : Finset (ResidueGeometry.PrimeFieldClosure p), Disjoint B F ∧ ∀ t : ResidueGeometry.PrimeFieldClosure p, t ∉ B → ∀ t' : WittVectorSubfieldCarrier p, t'.coeff 0 = t →
    c.ringHomBound (t : ResidueGeometry.PrimeFieldClosure p) = ξ Z (matrixInProof_163 α γ t' w) e ∧
      radius (ξ Z w e) ^ 2 ≤ c.isIntegralToSubring (t : ResidueGeometry.PrimeFieldClosure p) (ξ Z (matrixInProof_163 α γ t' w) e)

def subInProof_51 {σ : Type} [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) : σ × Fin n → ℝ≥0 := fun x =>
  if x.1 = α ∨ x.1 = γ then a x else 0

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
