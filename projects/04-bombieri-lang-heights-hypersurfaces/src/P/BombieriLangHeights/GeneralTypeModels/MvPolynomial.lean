import P.ArithmeticHyperbolicity.HyperbolicCones.Value

noncomputable section

namespace Arithmetic.ProjectiveHeights

open MvPolynomial Arithmetic.Brody

section
variable {σ τ R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]

theorem aevalIsHomogeneous_2 {w : σ → ℕ} {a : ℕ} {P : MvPolynomial σ R}
    (hP : P.IsWeightedHomogeneous w a) {g : σ → MvPolynomial τ S}
    (hg : ∀ o, (g o).IsHomogeneous (w o)) : (aeval g P).IsHomogeneous a := by
  induction hP using IsWeightedHomogeneous.induction_on with
  | zero => simpa using isHomogeneous_zero τ S a
  | add p q _ _ hp hq => simpa using hp.add hq
  | monomial d r hr =>
    rw [aeval_monomial, ← hr, Finsupp.weight_apply, Finsupp.sum, Finsupp.prod, ← zero_add (Finset.sum _ _),
      MvPolynomial.algebraMap_apply]
    exact (isHomogeneous_C _ _).mul (IsHomogeneous.prod _ _ _ fun o _ => by
      rw [smul_eq_mul, mul_comm]; exact (hg o).pow (d o))

theorem aevalIdentity_176 {w : σ → ℕ} {a : ℕ} {P : MvPolynomial σ R}
    (hP : P.IsWeightedHomogeneous w a) (c : S) (z : σ → S) :
    aeval (fun o => c ^ w o * z o) P = c ^ a * aeval z P := by
  induction hP using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ hp hq => simp [hp, hq, mul_add]
  | monomial d r hr =>
    rw [aeval_monomial, aeval_monomial, ← hr, Finsupp.weight_apply, Finsupp.sum, Finsupp.prod,
      Finsupp.prod]
    simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum, smul_eq_mul]
    rw [Finset.sum_congr rfl fun o _ => mul_comm (w o) (d o)]
    ring

end

abbrev inlInr_46 {M : ℕ} : Option (Fin (M + 1)) → ℕ := fun o => o.elim 0 fun _ => 1

theorem valueIdentity_3 {M a : ℕ} {R : Type} [CommRing R] {P : MvPolynomial (Option (Fin (M + 1))) ℤ}
    (hP : P.IsWeightedHomogeneous inlInr_46 a) (θ c : R) (y : Fin (M + 1) → R) :
    value θ (c • y) P = c ^ a * value θ y P := by
  rw [value, value, ← aevalIdentity_176 hP]
  refine congrArg (fun f => aeval f P) (funext fun o => ?_)
  cases o <;> simp [smul_eq_mul]

def mvPolynomialInProof_295 {M : ℕ} {k : Type} [CommRing k] (c : k) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) :
    MvPolynomial (Fin (M + 1)) k :=
  aeval (fun o : Option (Fin (M + 1)) => o.elim (C c) X) P

theorem mvPolynomialIsHomogeneous_29 {M a : ℕ} {k : Type} [CommRing k] (c : k)
    {P : MvPolynomial (Option (Fin (M + 1))) ℤ} (hP : P.IsWeightedHomogeneous inlInr_46 a) :
    (mvPolynomialInProof_295 c P).IsHomogeneous a :=
  aevalIsHomogeneous_2 hP fun o => by
    cases o
    · exact isHomogeneous_C _ _
    · exact isHomogeneous_X _ _

theorem aevalEqValue {M : ℕ} {k A : Type} [CommRing k] [CommRing A] [Algebra k A] (c : k)
    (P : MvPolynomial (Option (Fin (M + 1))) ℤ) (x : Fin (M + 1) → A) :
    aeval x (mvPolynomialInProof_295 c P) = value (algebraMap k A c) x P := by
  rw [mvPolynomialInProof_295, value, ← AlgHom.coe_restrictScalars' (R := ℤ) (aeval x), ← AlgHom.comp_apply, comp_aeval]
  refine congrArg (fun f => aeval f P) (funext fun o => ?_)
  cases o <;> simp

end Arithmetic.ProjectiveHeights
