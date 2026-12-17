import P.AbcPolynomialMethod.WittExtensionAxioms.ArithmeticAllDegreesFormCondition

noncomputable section
namespace Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepFactTheory_2
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm

namespace PrimeDepCondition_16

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

theorem singleMatrix_3 [DecidableEq ι] (a l : G.matrixInProof_2 dep) :
    ((Pi.single a (1 : WittVectorSubfieldCarrier p) : G.matrixInProof_2 dep → WittVectorSubfieldCarrier p) l).coeff 0 = (Pi.single a (1 : ResidueGeometry.PrimeFieldClosure p) : G.matrixInProof_2 dep → _) l := by
  rw [Pi.single_apply, Pi.single_apply]
  split_ifs <;> simp [WittVector.one_coeff_zero, WittVector.zero_coeff]

def mvPolynomialDvdAeval (c : ι → ResidueGeometry.PrimeFieldClosure p) : (G.matrixInProof_2 dep → ResidueGeometry.PrimeFieldClosure p) →ₗ[ResidueGeometry.PrimeFieldClosure p] (G.matrixInProof_2 dep → ResidueGeometry.PrimeFieldClosure p) where
  toFun x α := x α + if α.2 then c α.1.submatrixIdentity * x (α.1, false) else 0
  map_add' x x' := by
    funext α
    rcases α with ⟨β, _ | _⟩ <;> simp; ring
  map_smul' a x := by
    funext α
    rcases α with ⟨β, _ | _⟩ <;> simp; ring

theorem linearMapKer_8 (c : ι → ResidueGeometry.PrimeFieldClosure p) : LinearMap.ker (mvPolynomialDvdAeval (dep := dep) c) = ⊥ := by
  refine LinearMap.ker_eq_bot'.mpr fun x h => ?_
  have hf : ∀ β, x (β, false) = 0 := fun β => by simpa [mvPolynomialDvdAeval] using congrFun h (β, false)
  funext ⟨β, b⟩
  cases b
  · exact hf β
  · simpa [mvPolynomialDvdAeval, hf] using congrFun h (β, true)

end PrimeDepCondition_16

open PrimeDepCondition_16 in
theorem depKey_2 : PrimeDepCondition_16 := by
  intro p _ ι _ _ dep y
  have key : (fun α l => (Matrix.of (G.finrankIdentity dep y fun α : G.matrixInProof_2 dep => Pi.single α (1 : WittVectorSubfieldCarrier p)) α l).coeff 0) =
      mvPolynomialDvdAeval (dep := dep) (fun i => (y i).coeff 0) ∘ Pi.basisFun (ResidueGeometry.PrimeFieldClosure p) (G.matrixInProof_2 dep) := by
    funext α l
    rcases α with ⟨β, _ | _⟩ <;>
      simp only [Matrix.of_apply, G.finrankIdentity, Pi.add_apply, Pi.smul_apply, smul_eq_mul, WittVector.add_coeff_zero,
        WittVector.mul_coeff_zero, singleMatrix_3] <;>
      rcases l with ⟨γ, _ | _⟩ <;> simp [mvPolynomialDvdAeval, Pi.single_apply] <;> split_ifs <;> simp_all
  have h := (Pi.basisFun (ResidueGeometry.PrimeFieldClosure p) (G.matrixInProof_2 dep)).linearIndependent.map'
    (mvPolynomialDvdAeval (dep := dep) fun i => (y i).coeff 0) (linearMapKer_8 _)
  rw [← key] at h
  exact h

end Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepFactTheory_2
