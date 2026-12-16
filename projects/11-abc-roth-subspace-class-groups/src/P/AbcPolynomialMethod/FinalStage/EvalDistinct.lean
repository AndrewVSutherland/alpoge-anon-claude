import P.AbcPolynomialMethod.FinalStage.SupportCoeff
import Mathlib.Algebra.MvPolynomial.PDeriv

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.FinalStage.PderivXSubstitutionTheory
open MvPolynomial

section FilterAevalIdentityCondition_2
variable {τ : Type} [Fintype τ]

def endMvPolynomial_2 (x v : τ → ℚ) (P : MvPolynomial τ ℤ) : ℚ := ∑ l, aeval x (pderiv l P) * v l

variable (x v : τ → ℚ)

theorem addIdentity_149 (P Q : MvPolynomial τ ℤ) :
    endMvPolynomial_2 x v (P + Q) = endMvPolynomial_2 x v P + endMvPolynomial_2 x v Q := by
  simp [endMvPolynomial_2, add_mul, Finset.sum_add_distrib]

theorem subIdentity_34 (P Q : MvPolynomial τ ℤ) :
    endMvPolynomial_2 x v (P - Q) = endMvPolynomial_2 x v P - endMvPolynomial_2 x v Q := by
  simp [endMvPolynomial_2, sub_mul, Finset.sum_sub_distrib]

theorem mvPolynomialEqZero_13 (z : ℤ) : endMvPolynomial_2 x v (C z) = 0 := by simp [endMvPolynomial_2]

theorem mvPolynomialIdentity_77 [DecidableEq τ] (u : τ) : endMvPolynomial_2 x v (X u) = v u := by
  simp [endMvPolynomial_2, pderiv_X, Pi.single_apply]

theorem mulEqAeval (P Q : MvPolynomial τ ℤ) :
    endMvPolynomial_2 x v (P * Q) = aeval x P * endMvPolynomial_2 x v Q + aeval x Q * endMvPolynomial_2 x v P := by
  simp only [endMvPolynomial_2, Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem mulIdentity_291 (z : ℤ) (P : MvPolynomial τ ℤ) : endMvPolynomial_2 x v (C z * P) =
    z * endMvPolynomial_2 x v P := by
  rw [mulEqAeval, mvPolynomialEqZero_13]
  simp

theorem powEqAeval (P : MvPolynomial τ ℤ) (n : ℕ) :
    endMvPolynomial_2 x v (P ^ n) = n * aeval x P ^ (n - 1) * endMvPolynomial_2 x v P := by
  simp only [endMvPolynomial_2, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, map_mul, map_natCast,
    map_pow, Finset.mul_sum, mul_assoc]

theorem sumIdentity_144 {ι : Type} (t : Finset ι) (f : ι → MvPolynomial τ ℤ) :
    endMvPolynomial_2 x v (∑ i ∈ t, f i) = ∑ i ∈ t, endMvPolynomial_2 x v (f i) := by
  simp only [endMvPolynomial_2, map_sum, Finset.sum_mul]
  exact Finset.sum_comm

theorem aevalIdentity_148 [DecidableEq τ] (j : τ) (P : MvPolynomial τ ℤ) :
    endMvPolynomial_2 x (fun l => if l = j then 1 else 0) P = aeval x (pderiv j P) := by
  simp [endMvPolynomial_2]

omit [Fintype τ] in
theorem pderivEqAeval_7 {σ : Type} [Fintype σ] [DecidableEq σ] (φ : σ → MvPolynomial τ ℤ)
    (p : MvPolynomial σ ℤ) (j : τ) : pderiv j (aeval φ p) = ∑ l,
        aeval φ (pderiv l p) * pderiv j (φ l) := by
  induction p using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p m h =>
    rw [map_mul, aeval_X, Derivation.leibniz, h]
    simp only [Derivation.leibniz, pderiv_X, map_add, smul_eq_mul, map_mul, add_mul,
        Finset.sum_add_distrib]
    simp [Pi.single_apply, Finset.mul_sum, mul_comm, mul_left_comm]

omit [Fintype τ] in
theorem aevalIdentity_15 {σ : Type} (φ : σ → MvPolynomial τ ℤ) (p : MvPolynomial σ ℤ) :
    aeval x (aeval φ p) = aeval (fun l => aeval x (φ l)) p := by
  induction p using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h => simp only [map_mul, aeval_X, h]

theorem aevalIdentity_144 {σ : Type} [Fintype σ] [DecidableEq σ] (φ : σ → MvPolynomial τ ℤ)
    (p : MvPolynomial σ ℤ) :
    endMvPolynomial_2 x v (aeval φ p) = ∑ l, aeval (fun m => aeval x (φ m)) (pderiv l p) * endMvPolynomial_2 x v
        (φ l) := by
  simp only [endMvPolynomial_2, pderivEqAeval_7, map_sum, map_mul, aevalIdentity_15, Finset.sum_mul,
      Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

end FilterAevalIdentityCondition_2

def evalDistinct_2 {σ : Type} (q : ℤ) (c : ℕ) (P : MvPolynomial σ ℤ) : MvPolynomial σ ℤ :=
  ∑ m ∈ P.support, monomial m (P.coeff m * q ^ (c - m.sum fun _ e => e))

theorem aevalEqAlgebraMap_5 {σ R : Type} [CommRing R] [Algebra ℤ R] (q : ℤ) {c : ℕ} {P : MvPolynomial σ ℤ}
    (hP : P.totalDegree ≤ c) (z : σ → R) :
    aeval (fun l => algebraMap ℤ R q * z l) (evalDistinct_2 q c P) = algebraMap ℤ R q ^ c * aeval z P := by
  conv_rhs => rw [P.as_sum]
  simp only [evalDistinct_2, map_sum, Finset.mul_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' := (le_totalDegree hm).trans hP
  have hprodImpl : (m.prod fun l e => (algebraMap ℤ R q * z l) ^ e) =
      algebraMap ℤ R q ^ (m.sum fun _ e => e) * m.prod fun l e => z l ^ e := by
    simp only [mul_pow, Finsupp.prod_mul]
    congr 1
    simp [Finsupp.prod, Finsupp.sum, Finset.prod_pow_eq_pow_sum]
  have hc : algebraMap ℤ R q ^ c =
      algebraMap ℤ R q ^ (c - m.sum fun _ e => e) * algebraMap ℤ R q ^ (m.sum fun _ e => e) := by
    rw [← pow_add, Nat.sub_add_cancel hm']
  rw [hprodImpl, hc, map_mul, map_pow]
  ring

theorem aevalIdentity_120 {d : ℕ} (q : ℤ) {c : ℕ} {P : MvPolynomial (Fin d) ℤ} (hP : P.totalDegree ≤ c)
    (a t : Fin d → ℚ) :
    ∑ l, aeval (fun m => (q : ℚ) * a m) (pderiv l (evalDistinct_2 q c P)) * ((q : ℚ) * t l) =
      (q : ℚ) ^ c * ∑ l, aeval a (pderiv l P) * t l := by
  have h := congrArg (endMvPolynomial_2 a t) (aevalEqAlgebraMap_5 q hP (X : Fin d → MvPolynomial (Fin d) ℤ))
  have e : ∀ m, endMvPolynomial_2 a t (algebraMap ℤ (MvPolynomial (Fin d) ℤ) q * X m) = q * t m := by
    intro m
    rw [MvPolynomial.algebraMap_eq, mulIdentity_291, mvPolynomialIdentity_77]
  have singleIdentity : ∀ m, aeval a (algebraMap ℤ (MvPolynomial (Fin d) ℤ) q * X m) = q * a m := by
    intro m
    simp [MvPolynomial.algebraMap_eq]
  rw [aevalIdentity_144] at h
  simp only [e, singleIdentity] at h
  rw [MvPolynomial.algebraMap_eq, ← map_pow, mulIdentity_291, aeval_X_left_apply] at h
  simpa [endMvPolynomial_2] using h

theorem mvPolynomialEqNatAbs_2 {σ : Type} (z : ℤ) : ExplicitBounds.supportCoeff (C z : MvPolynomial σ ℤ) = z.natAbs := by
  rw [C_apply, ExplicitBounds.supportCoeffLeNatAbs]

theorem mvPolynomialEqOne_4 {σ : Type} (u : σ) : ExplicitBounds.supportCoeff (X u : MvPolynomial σ ℤ) = 1 :=
  (ExplicitBounds.supportCoeffLeNatAbs (Finsupp.single u 1) 1).trans Int.natAbs_one

theorem mvPolynomialLeNatAbs {σ : Type} (z : ℤ) (u : σ) : ExplicitBounds.supportCoeff (C z * X u : MvPolynomial σ ℤ) =
    z.natAbs := by
  rw [C_mul_X_eq_monomial, ExplicitBounds.supportCoeffLeNatAbs]

theorem mvPolynomialLeOne_5 {σ : Type} (z : ℤ) (u : σ) :
    (C z * X u : MvPolynomial σ ℤ).totalDegree ≤ 1 :=
  (totalDegree_mul _ _).trans (le_of_eq (by rw [totalDegree_C, totalDegree_X, zero_add]))

theorem subLeAdd_3 {σ : Type} (P Q : MvPolynomial σ ℤ) : ExplicitBounds.supportCoeff (P - Q) ≤
    ExplicitBounds.supportCoeff P + ExplicitBounds.supportCoeff Q := by
  rw [sub_eq_add_neg]
  exact (ExplicitBounds.supportCoeffBound_3 _ _).trans (by rw [ExplicitBounds.supportCoeffIdentity])

theorem sumLeCard_14 {σ ι : Type} (t : Finset ι) (f : ι → MvPolynomial σ ℤ) {B : ℕ}
    (h : ∀ i ∈ t, ExplicitBounds.supportCoeff (f i) ≤ B) : ExplicitBounds.supportCoeff (∑ i ∈ t, f i) ≤ t.card * B :=
  (ExplicitBounds.supportCoeffBound _ _).trans (by simpa using Finset.sum_le_card_nsmul t _ B h)

theorem totalDegreeLeB {σ ι : Type} (t : Finset ι) (f : ι → MvPolynomial σ ℤ) {B : ℕ}
    (h : ∀ i ∈ t, (f i).totalDegree ≤ B) : (∑ i ∈ t, f i).totalDegree ≤ B :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le h)

theorem renameIdentity_3 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ ℤ) :
    ExplicitBounds.supportCoeff (rename f P) = ExplicitBounds.supportCoeff P := by
  classical
  unfold ExplicitBounds.supportCoeff
  rw [support_rename_of_injective hf, Finset.sum_image fun m _ m' _ h =>
      Finsupp.mapDomain_injective hf h]
  simp [coeff_rename_mapDomain f hf]

end ExplicitBounds.NumberFieldAbc.FinalStage.PderivXSubstitutionTheory
