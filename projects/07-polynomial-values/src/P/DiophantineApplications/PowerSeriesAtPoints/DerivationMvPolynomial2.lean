module
public import P.DiophantineApplications.PowerSeriesAtPoints.ResidualByPow

@[expose] public section

noncomputable section
namespace Corollaries.Curves

namespace DerivationMvPolynomialCondition_4

variable {E M : Type} [CommRing E]

def mvPolynomialInProof_91 (D : E → E) (p : MvPolynomial M E) : MvPolynomial M E :=
  ∑ β ∈ p.support, MvPolynomial.monomial β (D (p.coeff β))

theorem mvPolynomialEqCoeff_4 (D : E → E) (hD : D 0 = 0) (p : MvPolynomial M E) (β : M →₀ ℕ) :
    (mvPolynomialInProof_91 D p).coeff β = D (p.coeff β) := by
  classical
  unfold mvPolynomialInProof_91
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h, hD]

theorem mvPolynomialIdentity_430 {E' : Type} [CommRing E'] (D : E → E) (D' : E' → E') (φ : E →+* E') (hD : D 0 = 0)
    (hD' : D' 0 = 0) (h : ∀ g, D' (φ g) = φ (D g)) (p : MvPolynomial M E) :
    MvPolynomial.map φ (mvPolynomialInProof_91 D p) = mvPolynomialInProof_91 D' (MvPolynomial.map φ p) := by
  ext β
  rw [MvPolynomial.coeff_map, mvPolynomialEqCoeff_4 _ hD, mvPolynomialEqCoeff_4 _ hD', MvPolynomial.coeff_map, h]

theorem mvPolynomialIdentity_576 [Fintype M] {E' : Type} [CommRing E'] (D : M → E → E) (D' : M → E' → E')
    (φ : E →+* E') (hD : ∀ i, D i 0 = 0) (hD' : ∀ i, D' i 0 = 0) (h : ∀ i g, D' i (φ g) = φ (D i g))
    (p : MvPolynomial M E) :
    MvPolynomial.map φ (mvPolynomialInProof_346 D p) = mvPolynomialInProof_346 D' (MvPolynomial.map φ p) := by
  change MvPolynomial.map φ (∑ i, MvPolynomial.X i * mvPolynomialInProof_91 (D i) p) =
    ∑ i, MvPolynomial.X i * mvPolynomialInProof_91 (D' i) (MvPolynomial.map φ p)
  simp only [map_sum, map_mul, MvPolynomial.map_X, mvPolynomialIdentity_430 _ _ φ (hD _) (hD' _) (h _)]

variable [Algebra ℚ E]

def derivationMvPolynomial_5 (D : Derivation ℚ E E) :
    Derivation ℚ (MvPolynomial M E) (MvPolynomial M E) :=
  Derivation.mk'
    { toFun := mvPolynomialInProof_91 D
      map_add' := fun p q => by
        ext β
        simp [mvPolynomialEqCoeff_4]
      map_smul' := fun r p => by
        ext β
        simp [mvPolynomialEqCoeff_4] }
    (fun p q => by
      classical
      ext β
      change (mvPolynomialInProof_91 D (p * q)).coeff β = (p * mvPolynomialInProof_91 D q + q * mvPolynomialInProof_91 D p).coeff β
      rw [mvPolynomialEqCoeff_4 _ (map_zero D), MvPolynomial.coeff_mul, map_sum, ← MvPolynomial.lcoeff_apply,
        map_add, MvPolynomial.lcoeff_apply, MvPolynomial.lcoeff_apply, mul_comm q, MvPolynomial.coeff_mul,
        MvPolynomial.coeff_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Derivation.leibniz, mvPolynomialEqCoeff_4 _ (map_zero D), mvPolynomialEqCoeff_4 _ (map_zero D), smul_eq_mul,
        smul_eq_mul]
      ring)

end DerivationMvPolynomialCondition_4

open DerivationMvPolynomialCondition_4 in
theorem mvPolynomialDerivation : DerivationMvPolynomialCondition_4 := by
  intro E M _ _ _ D
  refine ⟨⟨∑ i, (MvPolynomial.X i : MvPolynomial M E) • derivationMvPolynomial_5 (D i), fun p => ?_⟩, ?_⟩
  · rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
    simp only [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, smul_eq_mul]
    rfl
  · intro E' _ _ D' φ h f m
    have key : ∀ n, MvPolynomial.map φ ((fun g => mvPolynomialInProof_346 (fun i => D i) g + f * g)^[n] 1) =
        (fun g => mvPolynomialInProof_346 (fun i => D' i) g + MvPolynomial.map φ f * g)^[n] 1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, map_add, map_mul,
          mvPolynomialIdentity_576 _ _ φ (fun i => map_zero (D i)) (fun i => map_zero (D' i)) h]
    simp only [residualByPow, PowerSeries.coeff_mk, map_rat_smul, key]

end Corollaries.Curves
