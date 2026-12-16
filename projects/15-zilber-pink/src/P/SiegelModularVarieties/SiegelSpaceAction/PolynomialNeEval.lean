import P.SiegelModularVarieties.SiegelSpaceAction.GermCoeRingHom
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.BinaryPolynomialImpl.ProjectiveVarietiesImpl
open Filter Topology MvPolynomial
variable {n : ℕ} {K : Subfield ℂ} {a : Fin n → ℂ}

theorem polynomialNeEval_2 (hind : AlgebraicIndependent K a) {κ : Type} (x : κ → ℂ)
    (hmax : ∀ k, ¬ AlgebraicIndependent K fun o : Option (Fin n) => o.elim (x k) a) :
    ∀ k, ∃ P : Polynomial (frameInProof n K), P ≠ 0 ∧ P.eval₂ (maxLeRange hind) (x k) = 0 := by
  intro k
  have h1 : ¬ Transcendental (Algebra.adjoin K (Set.range a)) (x k) := fun ht =>
    hmax k (AlgebraicIndependent.option_iff.2 ⟨hind, ht⟩)
  obtain ⟨P, hP, hPe⟩ := not_not.1 h1
  let toOverBaseChange : Algebra.adjoin K (Set.range a) →+* frameInProof n K :=
    (algebraMap (MvPolynomial (Fin n) K) (frameInProof n K)).comp hind.aevalEquiv.symm.toRingEquiv.toRingHom
  have hConstantCoeffEqZero : Function.Injective toOverBaseChange :=
    (IsFractionRing.injective (MvPolynomial (Fin n) K) (frameInProof n K)).comp hind.aevalEquiv.symm.injective
  have hcomp : (maxLeRange hind).comp toOverBaseChange = (Algebra.adjoin K (Set.range a)).val.toRingHom := by
    refine RingHom.ext fun s => ?_
    show maxLeRange hind (algebraMap _ _ (hind.aevalEquiv.symm s)) = (s : ℂ)
    rw [algebraMapEqAeval_14, ← hind.algebraMap_aevalEquiv, AlgEquiv.apply_symm_apply]
    rfl
  refine ⟨P.map toOverBaseChange, (Polynomial.map_ne_zero_iff hConstantCoeffEqZero).2 hP, ?_⟩
  rw [Polynomial.eval₂_map, hcomp]
  rw [Polynomial.aeval_def] at hPe
  exact hPe

end OptimalSubvarieties.BinaryPolynomialImpl.ProjectiveVarietiesImpl
