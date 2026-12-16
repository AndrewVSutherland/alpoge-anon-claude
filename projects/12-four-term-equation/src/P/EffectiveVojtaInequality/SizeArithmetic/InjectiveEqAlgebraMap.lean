module

public import P.EffectiveVojtaInequality.SizeArithmetic.ArithmeticEffectiveFormCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.SizeCalculus
open MvPolynomial

namespace MvPolynomialPolynomialCondition_6

def supportCoeff_2 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem supportCoeffEqCoeff {σ : Type} (P : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)} (h : P.support ⊆ S) :
    supportCoeff_2 P = ∑ a ∈ S, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [mem_support_iff, not_not] at ha; simp [ha]

theorem supportCoeffBound_6 {σ : Type} (P Q : MvPolynomial σ ℤ) : supportCoeff_2 (P + Q) ≤ supportCoeff_2 P + supportCoeff_2 Q := by
  classical
  rw [supportCoeffEqCoeff (P + Q) support_add, supportCoeffEqCoeff P Finset.subset_union_left,
    supportCoeffEqCoeff Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact Int.natAbs_add_le _ _

theorem supportCoeffBound_4 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    supportCoeff_2 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, supportCoeff_2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supportCoeff_2]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (supportCoeffBound_6 _ _).trans (Nat.add_le_add_left ih _)

theorem supportCoeffLeNatAbs_3 {σ : Type} (m : σ →₀ ℕ) (r : ℤ) : supportCoeff_2 (monomial m r) ≤ r.natAbs := by
  classical
  rw [supportCoeffEqCoeff _ support_monomial_subset, Finset.sum_singleton, coeff_monomial, ite_eq_left rfl]

theorem supportCoeffBound_8 {σ : Type} (P Q : MvPolynomial σ ℤ) : supportCoeff_2 (P * Q) ≤ supportCoeff_2 P * supportCoeff_2 Q := by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (supportCoeffBound_4 _ _).trans ?_
  rw [supportCoeff_2, supportCoeff_2, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun i _ => (supportCoeffBound_4 _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [monomial_mul_monomial, ← Int.natAbs_mul]
  exact supportCoeffLeNatAbs_3 _ _

theorem supportCoeffBound_10 {σ : Type} (P : MvPolynomial σ ℤ) (k : ℕ) : supportCoeff_2 (P ^ k) ≤ supportCoeff_2 P ^ k := by
  induction k with
  | zero =>
    have h := supportCoeffLeNatAbs_3 (0 : σ →₀ ℕ) 1
    rwa [monomial_zero', C_1] at h
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (supportCoeffBound_8 _ _).trans (Nat.mul_le_mul_right _ ih)

theorem supportCoeffBound_11 {σ τ : Type} (f : σ → τ) (P : MvPolynomial σ ℤ) :
    supportCoeff_2 (rename f P) ≤ supportCoeff_2 P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (supportCoeffBound_4 _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [rename_monomial]
  exact supportCoeffLeNatAbs_3 _ _

def injectiveEqAlgebraMap {τ : Type} (c : MvPolynomial τ ℤ) (W : Polynomial (MvPolynomial τ ℤ)) : MvPolynomial (Option τ) ℤ :=
  ∑ k ∈ Finset.range (W.natDegree + 1), rename some (W.coeff k * c ^ k) * X none ^ k

theorem mvPolynomialEqHahnSeries {τ K : Type} [Field K] (y : τ → K) (c : MvPolynomial τ ℤ) (W : Polynomial (MvPolynomial τ ℤ))
    (x : K) : aeval (fun o : Option τ => o.elim x y) (injectiveEqAlgebraMap c W) = W.eval₂ (aeval y).toRingHom (aeval y c * x) := by
  rw [injectiveEqAlgebraMap, Polynomial.eval₂_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [map_mul, map_pow, aeval_rename, aeval_X, mul_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [mul_assoc]
  rfl

theorem mvPolynomialEqPolynomial_2 {τ : Type} (p : MvPolynomial τ ℤ) :
    optionEquivLeft ℤ τ (rename some p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem valueNeZero_601 {τ : Type} {c : MvPolynomial τ ℤ} {W : Polynomial (MvPolynomial τ ℤ)} (hc : c ≠ 0)
    (hW : W.Monic) : injectiveEqAlgebraMap c W ≠ 0 := by
  intro h
  have h' := congrArg (fun R => (optionEquivLeft ℤ τ R).coeff W.natDegree) h
  simp only [injectiveEqAlgebraMap, map_sum, map_mul (optionEquivLeft ℤ τ), map_pow (optionEquivLeft ℤ τ),
    mvPolynomialEqPolynomial_2, optionEquivLeft_X_none, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    map_zero, Polynomial.coeff_zero, Finset.sum_ite_eq, Finset.mem_range, lt_add_one, ite_true,
    hW.coeff_natDegree, one_mul] at h'
  exact pow_ne_zero _ hc h'

theorem boundedDegree_123 {τ : Type} {s : ℕ} {c : MvPolynomial τ ℤ} {W : Polynomial (MvPolynomial τ ℤ)}
    (hc : Bounded s c) (hW : NatDegreeBoundedDegreeCondition s W) : Bounded ((s + 2) ^ 2) (injectiveEqAlgebraMap c W) := by
  have hd := hW.1
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_)
    have hk : k ≤ s := by rw [Finset.mem_range] at hk; omega
    have h1 := (hW.2 k).1
    have h2 : (c ^ k).totalDegree ≤ k * s := (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hc.1)
    calc (rename some (W.coeff k * c ^ k) * X none ^ k).totalDegree
        ≤ (rename some (W.coeff k * c ^ k)).totalDegree + (X (none : Option τ) ^ k : MvPolynomial _ ℤ).totalDegree :=
          totalDegree_mul _ _
      _ ≤ (W.coeff k).totalDegree + (c ^ k).totalDegree + k := by
          rw [totalDegree_X_pow]
          exact Nat.add_le_add_right ((totalDegree_rename_le _ _).trans (totalDegree_mul _ _)) _
      _ ≤ (s + 2) ^ 2 := by nlinarith
  · have htermImpl : ∀ k ∈ Finset.range (W.natDegree + 1),
        supportCoeff_2 (rename some (W.coeff k * c ^ k) * X none ^ k) ≤ 2 ^ s * 2 ^ (s * s) := by
      intro k hk
      have hk : k ≤ s := by rw [Finset.mem_range] at hk; omega
      have hX : supportCoeff_2 (X (none : Option τ) ^ k : MvPolynomial _ ℤ) ≤ 1 := by
        rw [X_pow_eq_monomial]
        exact supportCoeffLeNatAbs_3 _ _
      calc supportCoeff_2 (rename some (W.coeff k * c ^ k) * X none ^ k)
          ≤ supportCoeff_2 (W.coeff k) * supportCoeff_2 c ^ k * 1 :=
            (supportCoeffBound_8 _ _).trans (Nat.mul_le_mul ((supportCoeffBound_11 _ _).trans
              ((supportCoeffBound_8 _ _).trans (Nat.mul_le_mul_left _ (supportCoeffBound_10 _ _)))) hX)
        _ ≤ 2 ^ s * (2 ^ s) ^ s := by
            rw [mul_one]
            exact Nat.mul_le_mul (hW.2 k).2 ((Nat.pow_le_pow_left hc.2 k).trans
              (Nat.pow_le_pow_right (by positivity) hk))
        _ = 2 ^ s * 2 ^ (s * s) := by rw [← pow_mul]
    have hsum := (supportCoeffBound_4 _ _).trans (Finset.sum_le_sum htermImpl)
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
    have hs : W.natDegree + 1 ≤ 2 ^ (s + 1) := (Nat.lt_two_pow_self).le.trans' (by omega)
    calc supportCoeff_2 (injectiveEqAlgebraMap c W) ≤ (W.natDegree + 1) * (2 ^ s * 2 ^ (s * s)) := hsum
      _ ≤ 2 ^ (s + 1) * (2 ^ s * 2 ^ (s * s)) := Nat.mul_le_mul_right _ hs
      _ = 2 ^ (s + 1 + s + s * s) := by rw [← pow_add, ← pow_add]; congr 1; ring
      _ ≤ 2 ^ ((s + 2) ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

end MvPolynomialPolynomialCondition_6

open MvPolynomialPolynomialCondition_6 in
theorem mapZeroBoundedDegree : MvPolynomialPolynomialCondition_6 := by
  intro τ K _ y s c W x hc hcyImpl hW hsizeInProof_2 oneLeExpExp
  have hc0 : c ≠ 0 := fun h => hcyImpl (by rw [h, map_zero])
  exact ⟨injectiveEqAlgebraMap c W, valueNeZero_601 hc0 hW, boundedDegree_123 hc hsizeInProof_2, by rw [mvPolynomialEqHahnSeries, oneLeExpExp]⟩

end Arithmetic.V.EffectiveForm.SizeCalculus
