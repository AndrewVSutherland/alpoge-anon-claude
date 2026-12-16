module
public import Q.WittVectorsAndTensors.FilteredWittVectors.MulCompatibleAddSubgroups

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
namespace WittVectorDegrees
namespace XMemSupportedSupportedEqAdjoinXTheory
open MvPolynomial
open scoped Polynomial

section Theta
variable {σ k : Type*} [CommRing k] [Nontrivial k] [DecidableEq σ]

def aevalIdentity_4 (v : σ) : MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X] :=
  aeval fun u => if u = v then Polynomial.X else Polynomial.C (X u)

private theorem aevalIdentity_522 (v u : σ) : aevalIdentity_4 (k := k) v (X u) =
    if u = v then Polynomial.X else Polynomial.C (X u) := by
  simp [aevalIdentity_4]

private theorem aevalIdentity_845 (v : σ) (a : k) : aevalIdentity_4 (k := k) v (C a) = Polynomial.C (C a) := by
  simp [aevalIdentity_4, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]

theorem aevalIdentity_390 (v : σ) : aevalIdentity_4 (k := k) v (X v) = Polynomial.X := by
  simp [aevalIdentity_522]
theorem aevalIdentityEqF (v : σ) (f : MvPolynomial σ k) : (aevalIdentity_4 v f).eval (X v) = f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [aevalIdentity_845, Polynomial.eval_C]
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p u hp =>
    rw [map_mul, Polynomial.eval_mul, hp, aevalIdentity_522]
    split_ifs with h <;> simp [h]
theorem aevalIdentityEqPolynomial_3 {v : σ} {s : Set σ} (hvImpl : v ∉ s) {g : MvPolynomial σ k}
    (hg : g ∈ supported k s) : aevalIdentity_4 v g = Polynomial.C g := by
  rw [supported_eq_range_rename, AlgHom.mem_range] at hg
  obtain ⟨p, rfl⟩ := hg
  induction p using MvPolynomial.induction_on with
  | C a => rw [rename_C, aevalIdentity_845]
  | add p q hp hq => simp [hp, hq]
  | mul_X p u hp =>
    rw [map_mul, map_mul, hp, rename_X, aevalIdentity_522, if_neg (fun h : (u : σ) = v => hvImpl (h ▸ u.2)),
      Polynomial.C_mul]
def CoeffCondition_15 (S : Subalgebra k (MvPolynomial σ k)) (P : (MvPolynomial σ k)[X]) : Prop :=
  ∀ r, P.coeff r ∈ S

variable {S : Subalgebra k (MvPolynomial σ k)} {P Q : (MvPolynomial σ k)[X]}

theorem CoeffCondition_15.add (hP : CoeffCondition_15 S P) (hQ : CoeffCondition_15 S Q) : CoeffCondition_15 S (P + Q) := by
  intro r
  rw [Polynomial.coeff_add]
  exact S.add_mem (hP r) (hQ r)
theorem CoeffCondition_15.intermediateFieldGt (hP : CoeffCondition_15 S P) (hQ : CoeffCondition_15 S Q) : CoeffCondition_15 S (P - Q) := by
  intro r
  rw [Polynomial.coeff_sub]
  exact S.sub_mem (hP r) (hQ r)
theorem CoeffCondition_15.mul (hP : CoeffCondition_15 S P) (hQ : CoeffCondition_15 S Q) : CoeffCondition_15 S (P * Q) := by
  intro r
  rw [Polynomial.coeff_mul]
  exact S.sum_mem fun x _ => S.mul_mem (hP x.1) (hQ x.2)
theorem CoeffCondition_15.C {a : MvPolynomial σ k} (ha : a ∈ S) : CoeffCondition_15 S (Polynomial.C a) := by
  intro r
  rw [Polynomial.coeff_C]
  split_ifs
  exacts [ha, S.zero_mem]
theorem CoeffCondition_15.polynomialMvPolynomial_16 (m : ℕ) : CoeffCondition_15 S (Polynomial.X ^ m) := by
  intro r
  rw [Polynomial.coeff_X_pow]
  split_ifs
  exacts [S.one_mem, S.zero_mem]
theorem CoeffCondition_15.X : CoeffCondition_15 S Polynomial.X := by
  simpa using CoeffCondition_15.polynomialMvPolynomial_16 (S := S) 1
theorem CoeffCondition_15.derivPowerSeries (hP : CoeffCondition_15 S P) : CoeffCondition_15 S (Polynomial.derivative P) := by
  intro r
  rw [Polynomial.coeff_derivative]
  exact S.mul_mem (hP _) (S.add_mem (Subalgebra.natCast_mem S r) S.one_mem)
theorem coeffConditionSupported {v : σ} {s : Set σ} {f : MvPolynomial σ k} (hf : f ∈ supported k s) :
    CoeffCondition_15 (supported k (s \ {v})) (aevalIdentity_4 v f) := by
  rw [supported_eq_range_rename, AlgHom.mem_range] at hf
  obtain ⟨p, rfl⟩ := hf
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [rename_C, aevalIdentity_845]
    exact CoeffCondition_15.C (Subalgebra.algebraMap_mem _ a)
  | add p q hp hq => simpa using hp.add hq
  | mul_X p u hp =>
    rw [map_mul, map_mul, rename_X, aevalIdentity_522]
    refine hp.mul ?_
    split_ifs with h
    exacts [CoeffCondition_15.X, CoeffCondition_15.C (X_mem_supported.mpr ⟨u.2, h⟩)]
theorem aevalIdentityEqP_4 {v : σ} {s : Set σ} (hvImpl : v ∉ s) (hP : CoeffCondition_15 (supported k s) P) :
    aevalIdentity_4 v (P.eval (X v)) = P := by
  conv_rhs => rw [P.as_sum_range_C_mul_X_pow]
  rw [Polynomial.eval_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul, map_pow, aevalIdentity_390, aevalIdentityEqPolynomial_3 hvImpl (hP r)]
theorem pEqZero_4 {v : σ} {s : Set σ} (hvImpl : v ∉ s) (hP : CoeffCondition_15 (supported k s) P)
    (h : P.eval (X v) = 0) : P = 0 := by
  rw [← aevalIdentityEqP_4 hvImpl hP, h, map_zero]
end Theta

section Dc
variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

def supportEqUpdate (δ : Derivation k A A) (P : A[X]) : A[X] :=
  ∑ r ∈ Finset.range (P.natDegree + 1), Polynomial.monomial r (δ (P.coeff r))

theorem coeffIdentity_59 (δ : Derivation k A A) (P : A[X]) (r : ℕ) :
    (supportEqUpdate δ P).coeff r = δ (P.coeff r) := by
  simp only [supportEqUpdate, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
    Finset.mem_range]
  split_ifs
  · rfl
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
theorem evalIdentity_126 (δ : Derivation k A A) (P : A[X]) (x : A) :
    δ (P.eval x) = (supportEqUpdate δ P).eval x + (Polynomial.derivative P).eval x * δ x := by
  have haddImpl : ∀ P Q : A[X], supportEqUpdate δ (P + Q) = supportEqUpdate δ P + supportEqUpdate δ Q := fun P Q => by
    ext; simp [coeffIdentity_59]
  have hmonImpl : ∀ n (a : A), supportEqUpdate δ (Polynomial.monomial n a) = Polynomial.monomial n (δ a) :=
    fun n a => by ext; simp [coeffIdentity_59, Polynomial.coeff_monomial, apply_ite δ]
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [Polynomial.eval_add, map_add, hP, hQ, haddImpl, Polynomial.derivative_add]
    ring
  | monomial n a =>
    simp [hmonImpl, Polynomial.derivative_monomial, Derivation.leibniz, Derivation.leibniz_pow]
    ring
end Dc

end XMemSupportedSupportedEqAdjoinXTheory
end WittVectorDegrees
