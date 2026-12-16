import P.PureShimuraBounds.CanonicalModels.ExplicitConstantsFormCondition
import P.PureShimuraBounds.CanonicalModels.Hom
import P.PureShimuraBounds.ModelsAndOptimalHeights.ValuationLtOne

set_option autoImplicit false
namespace PureShimuraBounds.CanonicalModels.MaxSizeSynthInstanceTheory
open PureShimuraBounds.K Filter Topology

theorem addIdentity_4 (j k R : ℕ) : A j (A k R) = A (j + k) R := (Function.iterate_add_apply _ _ _ _).symm
theorem natDegreeNeEval : CardCondition_2 := fun _ _ _ _ _ _ p0 p1 v analyticAtGtPolynomial e =>
  ⟨fun h => (mulIdentity_41 p0 p1 v analyticAtGtPolynomial e 0 (by rw [h, map_one, pow_zero])).mono fun _ u => by simpa using u,
    fun h => (mulIdentity_41 p0 p1 v analyticAtGtPolynomial e 1 (by rw [h, pow_one])).mono fun _ u => by simpa using u⟩
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem mulIdentityCardGt_6 {σ : Type} [Fintype σ] {R : ℕ} {S : (σ → ℂ) → Prop} {x} (b : ContainsSpecialLinearImpl R) (l : Fintype.card σ ≤ R) (h : ElimCardValuationSubringCondition R S) (s : S x)
    (i : ∀ᶠ y in 𝓝[≠] x, ¬ S y) : MvPolynomialMatrixCondition ℂ (A 5 R) x := fun j => by
  have : mulIdentity (cardGt b) (Fintype.card σ) 0 := ⟨l⟩
  have := (logDet.subringLinearMap (s := cardGt b) h).fderivEqZero.comp
  have d : elimCard (A 1 R) fun p : Unit × (σ → ℂ) => S p.2 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ y, S y → (∀ i, ‖y i - p.2 i‖ ≤ ε) → y = p.2 := addSubmonoidImp b
  have c : contDiffAtEqFderiv ℝ (σ → ℂ) ≤ A 1 R := containsSpecialLinearIntermediate b _
  have r : SubmoduleMatrixCondition ℝ (A 2 (A 1 R)) () x := ((ForAllDataInProof.intermediateFieldSubalgebraGt_3 Unit _ _ ((sAImpl b).factorialBoundIdentity 1) (Nat.zero_le _) c _ d () () x ⟨s, existsIsTranscendenceBasisCardinal.1 i⟩).2 (by simpa only [existsIsTranscendenceBasisCardinal] using logLeFinrank S)).1
  rw [addIdentity_4] at r
  have t : MvPolynomialMatrixCondition ℝ (A 1 (A 3 R)) x := ForAllDataInProof.algebraicIndependentAlgebraic_2.2.1 Unit _ _ ((sAImpl b).factorialBoundIdentity 3) (Nat.zero_le _) (c.trans ((sAImpl b).up (i := 1) (j := 3))) _ _ (·.elim) r
  rw [addIdentity_4] at t
  exact addIdentity_4 1 4 R ▸ (ForAllDataInProof.algebraicIndependentAlgebraic_2.2.2 _ (x j.1) ((sAImpl b).factorialBoundIdentity 4)).2 fun k => t (j.1, k)
theorem topEqAlg : ContainsSpecialLinearCardCondition_2 := fun _ _ _ _ _ b l h s i j => AckLeAckLtAckRightTheory.subringMono (mulIdentityCardGt_6 b l h s i j) ((sAImpl b).up (i := 5) (j := 15))

end PureShimuraBounds.CanonicalModels.MaxSizeSynthInstanceTheory
