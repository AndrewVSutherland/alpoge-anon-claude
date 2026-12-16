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

theorem grpOverMemDep (hn : 0 < n) {k : ℕ} (P : MvPolynomial ι (ResidueGeometry.PrimeFieldClosure p)) (hP : P.totalDegree ≤ k) :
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

theorem subfieldMembership_16 (ρ : κ → MvPolynomial ι ℤ) {k : ℕ} (hρ : ∀ c, (ρ c).totalDegree ≤ k) (hn : 0 < n)
    (B : ProjectiveVarietiesCondition (fun _ : κ => n)) :
    ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : κ => n) (fun c => aeval (aevalIdentity p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p)) (ρ c))
      (monomial B 1) ∈ submoduleDep p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) 1 (k * asIdealEqP p 1 B) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hu : ∀ l : ι, WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (fun _ : ι => m + 1) (ResidueGeometry.PrimeFieldClosure p) (m + 1) Finset.univ) 1 m
      (aevalIdentity p (fun _ : ι => m + 1) (ResidueGeometry.PrimeFieldClosure p) l) := fun l => by
    have h := depMembership_3 (p := p) (dep := fun _ : ι => m + 1) (K := ResidueGeometry.PrimeFieldClosure p) (n := m + 1)
      Finset.univ l m
    simp only [Finset.mem_univ, ite_true, Nat.sub_self, pow_zero] at h
    exact h
  have hz : ∀ c, WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (fun _ : ι => m + 1) (ResidueGeometry.PrimeFieldClosure p) (m + 1) Finset.univ) ((k : ℕ) : ℤ) m
      (aeval (aevalIdentity p (fun _ : ι => m + 1) (ResidueGeometry.PrimeFieldClosure p)) (ρ c)) := fun c => by
    have h := ArithmeticAllDegreesFormCondition.totalDegreeAeval (SigDepTheory.monotoneDep (p := p)) zero_le_one hu (hρ c)
    rw [mul_one] at h
    exact h
  have hA : (monomial B (1 : ResidueGeometry.PrimeFieldClosure p)) ∈ submoduleDep p (fun _ : κ => m + 1) (ResidueGeometry.PrimeFieldClosure p) 1 (asIdealEqP p 1 B) := by
    refine depIffSupport.2 fun a ha => ?_
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  exact SigDepTheory.depMemSubmoduleDep (fun _ => le_rfl) hz hA

end depInProof_159

theorem mvPolynomialCastRingHom : MvPolynomialPrimeCondition_2 := by
  intro ι κ φ _ _ _ n s k ρ u p _ hn hρ hu
  constructor
  · intro j hj f
    have h0 : (MvPolynomial.map (Int.castRingHom (ResidueGeometry.PrimeFieldClosure p)) (u j f)).support ⊆ (u j f).support :=
      support_map_subset _ _
    have h1 : (MvPolynomial.map (Int.castRingHom (ResidueGeometry.PrimeFieldClosure p)) (u j f)).totalDegree ≤ k := by
      refine le_trans ?_ (hu j hj f)
      unfold totalDegree
      exact Finset.sup_mono h0
    exact supIdentity_7 (grpOverMemDep hn _ h1)
  · intro B
    exact supIdentity_7 (subfieldMembership_16 ρ hρ hn B)

end Arithmetic.ConstantTuple
