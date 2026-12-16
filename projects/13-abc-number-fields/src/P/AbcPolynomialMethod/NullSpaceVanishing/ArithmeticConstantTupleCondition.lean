import P.AbcPolynomialMethod.NullSpaceVanishing.EvalDistinctCardCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstantTuple
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} (p : ℕ)
  [Fact p.Prime] (N : ℝ)

variable (n) in
def elimInrSubgroup_2 (i : Fin s) (v : elimInr (fun _ : ι => n)) : elimInr (subgroupInProof_11 ι κ φ n s) :=
  ⟨(.inr (.inr (.inr (.inl (i, v.1.1)))), v.1.2), v.2⟩
def subfieldSubgroup (i : Fin s) : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) →ₐ[ResidueGeometry.PrimeFieldClosure p] idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p)
    (subgroupInProof_11 ι κ φ n s) :=
  rename (elimInrSubgroup_2 (κ := κ) (φ := φ) n i)
def subgroupSubfield : Pt p (subgroupInProof ι κ φ s) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ φ n s)) :=
  aevalIdentity p (subgroupInProof_11 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p)
def totalDegreeLeAeval (i : Fin s) : Pt p ι (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ φ n s)) :=
  fun l => subgroupSubfield (κ := κ) (φ := φ) (n := n) p (.inl l) - subgroupSubfield (κ := κ) (φ := φ) (n := n) p
      (.inr (.inr (.inr (.inl (i, l)))))
end

end Arithmetic.ConstantTuple
