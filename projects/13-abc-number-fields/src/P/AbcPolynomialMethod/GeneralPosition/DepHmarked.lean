import P.AbcPolynomialMethod.GeneralPosition.ArithmeticAllDegreesFormCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepFrobeniusTheory
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

private theorem relIdentity_98 {α L : Type} [Lattice L] [RealValuedLattice L] {f g : α → L}
    (h : ∀ x : submoduleInProof_6 α, RealValuedLattice.val (x.eval f) = RealValuedLattice.val (x.eval g)) (x y : submoduleInProof_6 α) :
    RealValuedLattice.rel (x.eval f) (y.eval f) = RealValuedLattice.rel (x.eval g) (y.eval g) := by
  have hxy := h (.inf x y)
  simp only [submoduleInProof_6.eval] at hxy
  simp only [RealValuedLattice.rel, h x, hxy]

private theorem matrixValuationDistinct {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] :
    OrthonormalCondition (Matrix.of (valuationDistinct_6 dep p)) := by
  unfold OrthonormalCondition
  have hrows : (fun α l => (Matrix.of (valuationDistinct_6 dep p) α l).coeff 0) =
      fun α => Pi.basisFun (PrimeFieldClosure p) (G.matrixInProof_2 dep) α := by
    funext α l
    by_cases hl : l = α
    · subst hl; simp [valuationDistinct_6]
    · simp [valuationDistinct_6, hl]
  rw [hrows]
  exact (Pi.basisFun (PrimeFieldClosure p) (G.matrixInProof_2 dep)).linearIndependent

theorem depHmarked : ArithmeticAllDegreesFormCondition_82 := by
  intro hF hU ι _ _ dep n k hι hDepPos_3 hk ε hε hSubMemPow hmarkedImpl hc A ρ v₀ σ₀ hA hv₀ hP p _ _ W ζ ξ σ l B _ _ Z w V y hC hZImpl hw
    hσ hp
  obtain ⟨E, hE, -⟩ := hC.transport (I := Empty) (τ := fun _ => Unit) Z (Matrix.of w) (fun i => i.elim)
    (fun i => i.elim) hZImpl hw (fun i => i.elim)
  have hrel := relIdentity_98 (fun x => hF p W n ζ ξ (σ ^ 2) σ l dep Z w E (valuationDistinct_6 dep p) x hC hZImpl hw hE
    (matrixValuationDistinct dep p))
  have hbase : relDep_2 ξ Z w σ ⟨A, ε, hA, hε⟩ = relDep_2 ξ E (valuationDistinct_6 dep p) σ ⟨A, ε, hA, hε⟩ := hrel _ _
  obtain ⟨h1, h2⟩ := hU dep n k hι hDepPos_3 hk ε hε hSubMemPow hmarkedImpl hc A ρ v₀ σ₀ hA hv₀ hP p W ζ ξ σ l E y hC hE hσ hp
  refine ⟨hbase ▸ h1, fun x x' hx hx' hk' => ?_⟩
  rw [hbase]
  convert h2 x x' hx hx' hk' using 3
  exact hrel _ _

end Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepFrobeniusTheory
