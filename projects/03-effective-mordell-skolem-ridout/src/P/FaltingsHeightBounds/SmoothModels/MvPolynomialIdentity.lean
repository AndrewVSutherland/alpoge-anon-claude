module
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.RingTheory.Derivation.MapCoeffs

@[expose] public section

namespace AwayLocalizationTheory

open MvPolynomial

section derivationInProof_142

variable {k P σ : Type*} [CommRing k] [CommRing P] [Algebra k P]

private noncomputable def mvPolynomialInProof_91 (D : Derivation k P P) (f : MvPolynomial σ P) :
    MvPolynomial σ P :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange D D.map_zero f.coeff)

private theorem mvPolynomialEqCoeff_4 (D : Derivation k P P) (f : MvPolynomial σ P) (m : σ →₀ ℕ) :
    (mvPolynomialInProof_91 D f).coeff m = D (f.coeff m) := rfl

private noncomputable def derivationMvPolynomial_5 (D : Derivation k P P) :
    Derivation k (MvPolynomial σ P) (MvPolynomial σ P) :=
  Derivation.mk'
    { toFun := mvPolynomialInProof_91 D
      map_add' := fun f g => by ext m; simp [mvPolynomialEqCoeff_4]
      map_smul' := fun c f => by ext m; simp [mvPolynomialEqCoeff_4] }
    (fun f g => by
      classical
      ext m
      change (mvPolynomialInProof_91 D (f * g)).coeff m = (f * mvPolynomialInProof_91 D g + g * mvPolynomialInProof_91 D f).coeff m
      rw [mul_comm g, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mvPolynomialEqCoeff_4, coeff_mul, coeff_mul, coeff_mul, map_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [mvPolynomialEqCoeff_4, smul_eq_mul, mul_comm])

private theorem coeffIdentity_126 (D : Derivation k P P) (f : MvPolynomial σ P)
    (m : σ →₀ ℕ) : (derivationMvPolynomial_5 D f).coeff m = D (f.coeff m) := rfl

private theorem polynomialIdentity_68 (D : Derivation k P P) (p : P) :
    derivationMvPolynomial_5 (σ := σ) D (C p) = C (D p) := by
  classical
  ext m
  rw [coeffIdentity_126, coeff_C, coeff_C]
  split_ifs <;> simp

private theorem mvPolynomialEqZero_55 (D : Derivation k P P) (i : σ) :
    derivationMvPolynomial_5 D (X i : MvPolynomial σ P) = 0 := by
  classical
  ext m
  rw [coeffIdentity_126, coeff_X]
  split_ifs <;> simp

end derivationInProof_142

theorem mvPolynomialIdentity_211 {k P C σ : Type*} [CommRing k] [CommRing P]
    [CommRing C] [Algebra k P] [Algebra k C] [Algebra P C] [IsScalarTower k P C]
    (φ : MvPolynomial σ P →ₐ[P] C) (hφ : Function.Surjective φ)
    (D : Derivation k P P) (E : Derivation k C C)
    (hE : ∀ p, E (algebraMap P C p) = algebraMap P C (D p)) :
    ∃ E' : Derivation k (MvPolynomial σ P) (MvPolynomial σ P),
      (∀ p, E' (MvPolynomial.C p) = MvPolynomial.C (D p)) ∧ ∀ s, φ (E' s) = E (φ s) := by
  let y : σ → MvPolynomial σ P := fun j => Function.surjInv hφ (E (φ (X j)))
  have hy : ∀ j, φ (y j) = E (φ (X j)) := fun j => Function.surjInv_eq hφ _
  let E' : Derivation k (MvPolynomial σ P) (MvPolynomial σ P) :=
    derivationMvPolynomial_5 D + (mkDerivation P y).restrictScalars k
  have hMvPolynomialIdentity_78 : ∀ p, E' (MvPolynomial.C p) = MvPolynomial.C (D p) := fun p => by
    simp [E', Derivation.restrictScalars_apply, polynomialIdentity_68, derivation_C]
  have hDerivation : ∀ j, E' (X j) = y j := fun j => by
    simp [E', Derivation.restrictScalars_apply, mvPolynomialEqZero_55, mkDerivation_X]
  have hPolynomialEqEval : ∀ p, φ (MvPolynomial.C p) = algebraMap P C p := fun p => by
    rw [← algebraMap_eq, AlgHom.commutes]
  refine ⟨E', hMvPolynomialIdentity_78, fun s => ?_⟩
  induction s using MvPolynomial.induction_on with
  | C p => rw [hMvPolynomialIdentity_78, hPolynomialEqEval, hPolynomialEqEval, hE]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | mul_X f j hf =>
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hDerivation, hy, hf,
      map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]

end AwayLocalizationTheory
