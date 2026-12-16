import P.AbcPolynomialMethod.NullSpaceVanishing.ArithmeticConstantTupleCondition
import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.ElimInrDep
import P.AbcPolynomialMethod.NumberFieldAtomBounds.DepWittVector
import P.AbcPolynomialMethod.DerivativeIdealElimination.GrpOver

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstantTuple
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section depInProof_159
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s : ℕ} {p : ℕ} [Fact p.Prime]

omit [Fintype ι] [Fintype κ] [Fintype φ] in
theorem supIdentity_16 :
    supIdentity (κ := κ) (φ := φ) (s := s) p n =
      rename (SigDepTheory.elimInrDep_2 (naturalInProof_37 := fun _ : ι => n) (dep := subgroupInProof_11 ι κ φ n s) (fun l => Sum.inl l)
        (fun _ => rfl)) := rfl

theorem supIdentity_7 {γ : ℝ} {Q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n)} (hQ : Q ∈ submoduleDep p _ _ 1 γ) :
    supIdentity (κ := κ) (φ := φ) (s := s) p n Q ∈ submoduleDep p (subgroupInProof_11 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p) 1 γ := by
  rw [supIdentity_16]
  exact SigDepTheory.renameMemSubmoduleDep _ hQ

theorem grpOverMemDep (hn : 0 < n) {k : ℕ} (P : MvPolynomial ι (ResidueGeometry.PrimeFieldClosure p))
    (hP : P.totalDegree ≤ k) :
    grpOver p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) P ∈ submoduleDep p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) 1 k := by
  classical
  rw [← MvPolynomial.sum_homogeneousComponent P, map_sum]
  refine Submodule.sum_mem _ fun δ hδ => ?_
  have h := grpOverMemSubmoduleDep (p := p) (K := ResidueGeometry.PrimeFieldClosure p) (dep := fun _ : ι => n) (fun _ => hn)
    (homogeneousComponent_isHomogeneous δ P)
  refine depIffSupport.2 fun a ha => ?_
  rw [depIffSupport_2.1 h a ha]
  have hcomapInProof_2 : δ ≤ k := Nat.le_trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hδ)) hP
  exact_mod_cast hcomapInProof_2

end depInProof_159

end Arithmetic.ConstantTuple
