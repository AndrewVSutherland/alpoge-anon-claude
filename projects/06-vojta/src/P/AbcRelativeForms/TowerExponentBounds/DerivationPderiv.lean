import P.AbcRelativeForms.TowerExponentBounds.TowerFactorialCondition

noncomputable section
namespace Arithmetic.RelativeForm.PderivXSubstitutionTheory
open MvPolynomial Arithmetic.V
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)

variable {k : Type} [CommRing k]

theorem derivationEqAeval {γ ι : Type} (c : γ → k) (x : ι → k) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    derivationInProof_2 c x P = aeval (Sum.elim c x) P := by
  rw [derivationInProof_2, aeval_def, algebraMap_int_eq]
  rfl

theorem aevalIdentity_52 {σ τ : Type} (y : τ → k) (Φ : σ → MvPolynomial τ ℤ) (P : MvPolynomial σ ℤ) :
    aeval y (aeval Φ P) = aeval (fun m => aeval y (Φ m)) P := by
  induction P using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h => simp only [map_mul, aeval_X, h]

theorem pderivEqPolynomial {σ τ R : Type} [Fintype σ] [DecidableEq σ] [CommRing R] (Φ : σ → MvPolynomial τ R)
    (P : MvPolynomial σ ℤ) (j : τ) : pderiv j (aeval Φ P) = ∑ m, aeval Φ (pderiv m P) * pderiv j (Φ m) := by
  induction P using MvPolynomial.induction_on with
  | C z =>
    rw [aeval_C, show algebraMap ℤ (MvPolynomial τ R) z = C (z : R) by simp, pderiv_C]
    simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p m h =>
    rw [map_mul, aeval_X, Derivation.leibniz, h]
    simp only [Derivation.leibniz, pderiv_X, map_add, smul_eq_mul, map_mul, add_mul, Finset.sum_add_distrib]
    simp [Pi.single_apply, Finset.mul_sum, mul_comm]
    exact Finset.sum_congr rfl fun _ _ => by ring

section EtaleCoordinates_2
variable {γ ι : Type} [Fintype ι]

def derivationPderiv (c : γ → k) (x w : ι → k) (P : MvPolynomial (γ ⊕ ι) ℤ) : k :=
  ∑ l, derivationInProof_2 c x (pderiv (.inr l) P) * w l

variable (c : γ → k) (x w : ι → k)

theorem derivationPderivIdentity (P Q : MvPolynomial (γ ⊕ ι) ℤ) :
    derivationPderiv c x w (P - Q) = derivationPderiv c x w P - derivationPderiv c x w Q := by
  simp [derivationPderiv, sub_mul, Finset.sum_sub_distrib]

theorem derivationPderivEqZero_3 : derivationPderiv c x w (1 : MvPolynomial (γ ⊕ ι) ℤ) = 0 := by
  simp [derivationPderiv]

theorem derivationPderivEqZero_2 (g : γ) : derivationPderiv c x w (X (.inl g) : MvPolynomial (γ ⊕ ι) ℤ) = 0 := by
  classical
  simp [derivationPderiv, pderiv_X]

theorem derivationPderivEqAeval_2 [DecidableEq ι] (Q : MvPolynomial ι ℤ) :
    derivationPderiv c x w (rename .inr Q : MvPolynomial (γ ⊕ ι) ℤ) = ∑ l, aeval x (pderiv l Q) * w l := by
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pderiv_rename Sum.inr_injective, derivationEqAeval, aeval_rename]
  rfl

theorem derivationPderivEqAeval {σ : Type} [Fintype σ] [DecidableEq σ] (Φ : σ → MvPolynomial (γ ⊕ ι) ℤ)
    (P : MvPolynomial σ ℤ) :
    derivationPderiv c x w (aeval Φ P) = ∑ m, aeval (fun n => derivationInProof_2 c x (Φ n)) (pderiv m P) * derivationPderiv c x w (Φ m) := by
  simp only [derivationPderiv, pderivEqPolynomial, map_sum, map_mul, derivationEqAeval, aevalIdentity_52, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

end EtaleCoordinates_2

section Substitution
variable {γ ι : Type} (c : γ → k)

theorem aevalIdentity_15 (x : ι → k) (P : MvPolynomial (γ ⊕ ι) ℤ) : aeval x (subst c P) = derivationInProof_2 c x P := by
  rw [subst, derivationEqAeval]
  induction P using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h =>
    simp only [map_mul, aeval_X, h]
    rcases m with g | l <;> simp

theorem pderivEqAeval_2 [DecidableEq ι] (P : MvPolynomial (γ ⊕ ι) ℤ) (l : ι) :
    pderiv l (subst c P) = subst c (pderiv (.inr l) P) := by
  classical
  rw [subst, subst]
  induction P using MvPolynomial.induction_on with
  | C z =>
    rw [aeval_C, show algebraMap ℤ (MvPolynomial ι k) z = C (z : k) by simp, pderiv_C]
    simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h =>
    rcases m with g | l'
    · simp [Derivation.leibniz, h, pderiv_X]
    · simp only [map_mul, aeval_X, Derivation.leibniz, h, pderiv_X, Pi.single_apply, Sum.elim_inr, smul_eq_mul,
        Sum.inr.injEq]
      split_ifs <;> simp

end Substitution

end Arithmetic.RelativeForm.PderivXSubstitutionTheory
