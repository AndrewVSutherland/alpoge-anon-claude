import P.SmallPlaneModels.PlaneModelReduction.OverModel

noncomputable section
namespace ExplicitBounds.PlaneModelReduction
open Arithmetic Arithmetic.PlaneModel
open NumberField Polynomial IntermediateField Module WithZero Arithmetic.D

variable {F : Type} [Field F]

def mvPolynomialInProof_49 (D : ℕ) (p : F[X]) : subringInProof_4 F :=
  ∑ k ∈ p.support, MvPolynomial.monomial (Finsupp.single 0 (D - k) + Finsupp.single 1 k) (p.coeff k)

private def eeInProof (D k : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 (D - k) + Finsupp.single 1 k

private lemma kIdentity_3 (D k : ℕ) : eeInProof D k 1 = k := by
  simp [eeInProof]

private lemma injectiveInProof_21 (D : ℕ) : Function.Injective (eeInProof D) := fun j k h => by
  simpa [kIdentity_3] using congrArg (· 1) h

private lemma mvPolynomialEqCoeff_14 (D : ℕ) (p : F[X]) (k : ℕ) :
    (mvPolynomialInProof_49 D p).coeff (eeInProof D k) = p.coeff k := by
  classical
  rw [mvPolynomialInProof_49, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  change ∑ j ∈ p.support, (if eeInProof D j = eeInProof D k then p.coeff j else 0) = p.coeff k
  simp_rw [(injectiveInProof_21 D).eq_iff]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (Polynomial.notMem_support_iff.mp h).symm

private lemma mvPolynomialEqZero_52 (D : ℕ) (p : F[X]) {m : Fin 2 →₀ ℕ}
    (hm : ∀ k, eeInProof D k ≠ m) : (mvPolynomialInProof_49 D p).coeff m = 0 := by
  classical
  rw [mvPolynomialInProof_49, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
  exact fun h => absurd h (hm k)

private lemma mvPolynomialEqSupport_9 (D : ℕ) (p : F[X]) :
    (mvPolynomialInProof_49 D p).support = p.support.map ⟨eeInProof D, injectiveInProof_21 D⟩ := by
  ext m
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, MvPolynomial.mem_support_iff,
    Polynomial.mem_support_iff]
  constructor
  · intro h
    by_contra hNeInProof
    simp only [not_exists, not_and] at hNeInProof
    refine h (mvPolynomialEqZero_52 D p fun k hk => ?_)
    subst hk
    exact hNeInProof k (by rwa [mvPolynomialEqCoeff_14] at h) rfl
  · rintro ⟨k, hk, rfl⟩
    rwa [mvPolynomialEqCoeff_14]

theorem mvPolynomialTotalDegree {D : ℕ} {p : F[X]} (hp : p.natDegree ≤ D) :
    (mvPolynomialInProof_49 D p).IsHomogeneous D := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k hk => MvPolynomial.isHomogeneous_monomial _ ?_
  have hk : k ≤ D := (Polynomial.le_natDegree_of_mem_supp k hk).trans hp
  rw [map_add, Finsupp.degree_single, Finsupp.degree_single, Nat.sub_add_cancel hk]

theorem mvPolynomialEqEval_10 {S : Type} [CommRing S] (φ : F →+* S) (t : S) (D : ℕ) (p : F[X]) :
    MvPolynomial.eval₂Hom φ ![1, t] (mvPolynomialInProof_49 D p) = p.eval₂ φ t := by
  rw [mvPolynomialInProof_49, map_sum, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _)
    (fun _ _ _ => pow_add _ _ _)]
  simp

theorem mvPolynomialEqSupport_4 [NumberField F] (D : ℕ) (p : F[X]) :
    hP (mvPolynomialInProof_49 D p) = ∑ k ∈ p.support, AbcStatement.ht (p.coeff k) := by
  rw [hP, mvPolynomialEqSupport_9, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, mvPolynomialEqCoeff_14]

end ExplicitBounds.PlaneModelReduction
