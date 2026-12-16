import P.ResidueGeometry.WittLinearExtensions.LamGamCondition

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

namespace PrimeNeZeroCondition_66

variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ}

def matrixInProof_259 (r : ℤ) : Matrix Bool Bool ℤ :=
  Matrix.of fun α β => if α then (if β then 1 else 0) else (if β then r else 1)

omit [Fact p.Prime] in
theorem submoduleZModEqMatrix_2 (Z X : MixedSampleSpace → ZMod (p ^ n)) (z : ZMod (p ^ n)) :
    submoduleZMod_20 Z X z = fun α ω => ∑ β, ((matrixInProof_259 (z.val : ℤ) α β : ℤ) : ZMod (p ^ n)) * submoduleZMod_20 Z X 0 β ω := by
  funext α ω
  cases α <;> simp [submoduleZMod_20, matrixInProof_259]
  ring

omit [Fact p.Prime] in
theorem submoduleZModGt_6 {Z X : MixedSampleSpace → ZMod (p ^ n)} (h : IsUniformLocal fun ω b => submoduleZMod_20 Z X 0 b ω) (z : ZMod (p ^ n)) :
    IsUniformLocal fun ω b => submoduleZMod_20 Z X z b ω :=
  h.surjectiveHasRightInverse fun ω ω' => by
    simp only [funext_iff, Bool.forall_bool, submoduleZMod_20, zero_mul, add_zero, Bool.false_eq_true, ite_false, ite_true]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1, h2], h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h2] at h1; exact add_right_cancel h1, h2⟩

omit [NeZero p] in
theorem coeffBasisFun {w : Matrix Unit Bool (WittVectorSubfieldCarrier p)} (h : (w () false).coeff 0 ≠ 0) : OrthonormalCondition w := by
  refine linearIndependent_unique_iff.2 fun h0 => h ?_
  simpa using congrFun h0 false

omit [NeZero p] in
theorem matrixFinrank_2 (y : WittVectorSubfieldCarrier p) : OrthonormalCondition (matrixFinrank y) :=
  coeffBasisFun (by simp [matrixFinrank])

omit [NeZero p] in
theorem matrixFinrankIdentity_3 (r : ℤ) (s : WittVectorSubfieldCarrier p) :
    matrixFinrank s * (matrixInProof_259 r).map (Int.cast : ℤ → WittVectorSubfieldCarrier p) = matrixFinrank ((r : WittVectorSubfieldCarrier p) + s) := by
  refine Matrix.ext fun α β => ?_
  cases β <;> simp [Matrix.mul_apply, matrixFinrank, matrixInProof_259]
  ring

end PrimeNeZeroCondition_66

open PrimeNeZeroCondition_66 in
theorem pullSubmoduleZMod : PrimeNeZeroCondition_66 := by
  intro p _ _ W n ζ ξ κ Z X L hF _ hU hL z t y a
  have mvPolynomialEval_44 := submoduleZModGt_6 hU z
  have pull : ∀ s, ξ (submoduleZMod_20 Z X z) (matrixFinrank s) a = ξ (submoduleZMod_20 Z X 0) (matrixFinrank ((z.val : WittVectorSubfieldCarrier p) + s)) a := by
    intro s
    have e := hF.pull (submoduleZMod_20 Z X 0) (matrixInProof_259 (z.val : ℤ)) (matrixFinrank s) a hU
      (by rw [submoduleZModEqMatrix_2 Z X z] at mvPolynomialEval_44; exact mvPolynomialEval_44) (matrixFinrank_2 s)
    rw [← submoduleZModEqMatrix_2, matrixFinrankIdentity_3] at e
    simpa using e
  have hframe : OrthonormalCondition (matrixInProof_90 false t (matrixFinrank (y - (z.val : WittVectorSubfieldCarrier p)))) :=
    coeffBasisFun (by simp [matrixInProof_90, matrixFinrank])
  have e1 : ξ (submoduleZMod_20 Z X 0) (matrixFinrank y) a = ξ (submoduleZMod_20 Z X z) (matrixFinrank (y - (z.val : WittVectorSubfieldCarrier p))) a := by
    rw [pull, add_sub_cancel]
  have e2 : ξ (submoduleZMod_20 Z X 0) (matrixFinrank ((z.val : WittVectorSubfieldCarrier p) + WittVector.teichmuller p ((t⁻¹ : (PrimeFieldClosure p)ˣ) : PrimeFieldClosure p) *
      (y - (z.val : WittVectorSubfieldCarrier p)))) a = ξ (submoduleZMod_20 Z X z) (matrixInProof_90 false t (matrixFinrank (y - (z.val : WittVectorSubfieldCarrier p)))) a := by
    rw [← pull, ← hF.unit (submoduleZMod_20 Z X z) _ a (fun _ => WittVector.teichmuller p ((t⁻¹ : (PrimeFieldClosure p)ˣ) : PrimeFieldClosure p)) mvPolynomialEval_44 hframe
      fun _ => (Units.isUnit _).map (WittVector.teichmuller p)]
    congr 1
    ext α β
    cases β
    · simp [matrixInProof_90, matrixFinrank, ← mul_assoc, ← map_mul]
    · simp [matrixInProof_90, matrixFinrank]
  have h := (hL z).2 _ a t (matrixFinrank_2 (y - (z.val : WittVectorSubfieldCarrier p)))
  beta_reduce at h ⊢
  rw [← e1, ← e2] at h
  exact h

end Arithmetic.AllDegreesForm.ModFibreTransportBotData
