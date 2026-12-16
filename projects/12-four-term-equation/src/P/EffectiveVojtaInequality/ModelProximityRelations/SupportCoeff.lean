module
public import Mathlib

@[expose] public section

namespace Arithmetic.V.EffectiveForm.HeightBounds.MvPolynomialCardCondition_12
open MvPolynomial

variable {σ κ : Type}

def supportCoeff_6 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem supportCoeffEqCoeff_4 {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)} (h : P.support ⊆ s) :
    supportCoeff_6 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.1 ha]

theorem coeffLeSupportCoeff_3 (P : MvPolynomial σ ℤ) (a : σ →₀ ℕ) :
    (P.coeff a).natAbs ≤ supportCoeff_6 P := by
  by_cases ha : a ∈ P.support
  · exact Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) ha
  · simp [notMem_support_iff.1 ha]

theorem supportCoeffEqZero_6 : supportCoeff_6 (0 : MvPolynomial σ ℤ) = 0 := by
  simp [supportCoeff_6]

theorem supportCoeffEqNatAbs (a : σ →₀ ℕ) (c : ℤ) : supportCoeff_6 (monomial a c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, supportCoeff_6]
  · simp [supportCoeff_6, support_monomial, hc]

theorem supportCoeffIdentity_10 (P : MvPolynomial σ ℤ) : supportCoeff_6 (-P) = supportCoeff_6 P := by
  simp [supportCoeff_6, support_neg]

theorem supportCoeffBound_12 (P Q : MvPolynomial σ ℤ) : supportCoeff_6 (P + Q) ≤ supportCoeff_6 P + supportCoeff_6 Q := by
  classical
  rw [supportCoeffEqCoeff_4 (support_add (p := P) (q := Q)),
    supportCoeffEqCoeff_4 (Finset.subset_union_left (s₂ := Q.support)),
    supportCoeffEqCoeff_4 (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le _ _

theorem supportCoeffBound_19 {ι : Type} (s : Finset ι) (F : ι → MvPolynomial σ ℤ) :
    supportCoeff_6 (∑ i ∈ s, F i) ≤ ∑ i ∈ s, supportCoeff_6 (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supportCoeffEqZero_6]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (supportCoeffBound_12 _ _).trans (Nat.add_le_add_left ih _)

theorem supportCoeffBound_16 (P Q : MvPolynomial σ ℤ) : supportCoeff_6 (P * Q) ≤ supportCoeff_6 P * supportCoeff_6 Q := by
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (supportCoeffBound_19 _ _).trans ?_
  rw [supportCoeff_6, supportCoeff_6, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (supportCoeffBound_19 _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [monomial_mul_monomial, supportCoeffEqNatAbs, Int.natAbs_mul]

theorem supportCoeffEqOne_5 : supportCoeff_6 (1 : MvPolynomial σ ℤ) = 1 := by
  simpa using supportCoeffEqNatAbs (σ := σ) 0 1

theorem supportCoeffEqOne_4 (i : σ) (n : ℕ) : supportCoeff_6 (X i ^ n : MvPolynomial σ ℤ) = 1 := by
  rw [X_pow_eq_monomial, supportCoeffEqNatAbs]
  rfl

theorem supportCoeffBound_30 (P : MvPolynomial σ ℤ) (n : ℕ) : supportCoeff_6 (P ^ n) ≤ supportCoeff_6 P ^ n := by
  induction n with
  | zero => simp [supportCoeffEqOne_5]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (supportCoeffBound_16 _ _).trans (Nat.mul_le_mul_right _ ih)

theorem supportCoeffBound_38 {ι : Type} (s : Finset ι) (F : ι → MvPolynomial σ ℤ) :
    supportCoeff_6 (∏ i ∈ s, F i) ≤ ∏ i ∈ s, supportCoeff_6 (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supportCoeffEqOne_5]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (supportCoeffBound_16 _ _).trans (Nat.mul_le_mul_left _ ih)

theorem supportCoeffBound_34 (n : ℕ) (P : MvPolynomial σ ℤ) :
    supportCoeff_6 (homogeneousComponent n P) ≤ supportCoeff_6 P := by
  classical
  rw [supportCoeff_6, support_homogeneousComponent]
  refine (Finset.sum_le_sum fun a ha => ?_).trans
    (Finset.sum_le_sum_of_subset (Finset.filter_subset _ P.support))
  rw [coeff_homogeneousComponent, ite_eq_left (Finset.mem_filter.1 ha).2]

theorem supportCoeffBound_36 (f : κ → MvPolynomial σ ℤ) {L : ℕ} (hL : 1 ≤ L)
    (hf : ∀ k, supportCoeff_6 (f k) ≤ L) (P : MvPolynomial κ ℤ) :
    supportCoeff_6 (aeval f P) ≤ supportCoeff_6 P * L ^ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (supportCoeffBound_19 _ _).trans ?_
  rw [supportCoeff_6, Finset.sum_mul]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [aeval_monomial, algebraMap_eq, C_apply, Finsupp.prod]
  refine (supportCoeffBound_16 _ _).trans ?_
  rw [supportCoeffEqNatAbs]
  refine Nat.mul_le_mul_left _ ((supportCoeffBound_38 _ _).trans ?_)
  calc ∏ k ∈ a.support, supportCoeff_6 (f k ^ a k) ≤ ∏ k ∈ a.support, L ^ a k :=
        Finset.prod_le_prod fun k _ => (supportCoeffBound_30 _ _).trans (Nat.pow_le_pow_left (hf k) _)
    _ = L ^ (a.sum fun _ e => e) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ L ^ P.totalDegree := Nat.pow_le_pow_right hL (le_totalDegree ha)

theorem totalDegreeBound_17 {R : Type} [CommSemiring R] {P : MvPolynomial κ R} {a : κ →₀ ℕ}
    (ha : a ∈ P.support) (k : κ) : a k ≤ P.totalDegree :=
  (Finsupp.le_degree k a).trans (le_totalDegree ha)

theorem supportLeTotalDegree [Fintype κ] {R : Type} [CommSemiring R] (P : MvPolynomial κ R) :
    P.support.card ≤ (P.totalDegree + 1) ^ Fintype.card κ := by
  classical
  calc P.support.card ≤ (Finset.univ : Finset (κ → Fin (P.totalDegree + 1))).card := by
        refine Finset.card_le_card_of_injOn
          (fun a k => (⟨min (a k) P.totalDegree, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin _))
          (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) fun a ha b hb hab => ?_
        ext k
        have h1 := totalDegreeBound_17 ha k
        have h2 := totalDegreeBound_17 hb k
        have h3 := congrArg Fin.val (congrFun hab k)
        simp only at h3
        rwa [min_eq_left h1, min_eq_left h2] at h3
    _ = _ := by simp

theorem homogeneousComponentIdentity {R : Type} [CommRing R]
    {p f : MvPolynomial σ R} {m : ℕ} (hf : f.IsHomogeneous m) (n : ℕ) :
    homogeneousComponent n (p * f) =
      if m ≤ n then homogeneousComponent (n - m) p * f else 0 := by
  conv_lhs => rw [← sum_homogeneousComponent p, Finset.sum_mul, map_sum]
  have key : ∀ j, homogeneousComponent n (homogeneousComponent j p * f) =
      if n = j + m then homogeneousComponent j p * f else 0 := fun j =>
    homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2
      ((homogeneousComponent_isHomogeneous j p).mul hf))
  simp_rw [key]
  split_ifs with hmn
  · rw [Finset.sum_eq_single (n - m)]
    · rw [ite_eq_left (by omega)]
    · intro j _ hj
      rw [ite_eq_right (by omega)]
    · intro hj
      rw [ite_eq_left (by omega), homogeneousComponent_eq_zero, zero_mul]
      simp only [Finset.mem_range] at hj
      omega
  · exact Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)

theorem homogeneousComponentIdentity_4 {R : Type} [CommRing R] [Fintype κ]
    (b f : κ → MvPolynomial σ R) {m n : ℕ} (hf : ∀ k, (f k).IsHomogeneous m) (hmn : m ≤ n) :
    homogeneousComponent n (∑ k, b k * f k) = ∑ k, homogeneousComponent (n - m) (b k) * f k := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => by
    rw [homogeneousComponentIdentity (hf k), ite_eq_left hmn]

theorem mvPolynomialEqCoeff_13 [Fintype κ] (P : MvPolynomial κ ℤ) :
    ∃ s : κ → MvPolynomial κ ℤ, P = C (P.coeff 0) + ∑ k, X k * s k ∧
      ∀ k, supportCoeff_6 (s k) ≤ supportCoeff_6 P ∧ (s k).totalDegree ≤ P.totalDegree := by
  classical
  by_cases hκ : IsEmpty κ
  · refine ⟨0, ?_, fun k => isEmptyElim k⟩
    simpa using P.eq_C_of_isEmpty
  obtain ⟨k₀⟩ := not_isEmpty_iff.1 hκ
  let pick : (κ →₀ ℕ) → κ := fun a => if h : ∃ k, a k ≠ 0 then h.choose else k₀
  let T := P.support.filter (· ≠ 0)
  have hMonomialIdentity : ∀ a ∈ T, X (pick a) * monomial (a - Finsupp.single (pick a) 1) (P.coeff a) =
      monomial a (P.coeff a) := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_filter.1 ha).2
    have hex : ∃ k, a k ≠ 0 := by
      by_contra h
      push Not at h
      exact ha0 (Finsupp.ext h)
    have hk : a (pick a) ≠ 0 := by
      simp only [pick, dite_eq_left hex]
      exact hex.choose_spec
    rw [X, monomial_mul_monomial, one_mul, add_tsub_cancel_of_le]
    exact Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hk)
  refine ⟨fun k => ∑ a ∈ T with pick a = k, monomial (a - Finsupp.single k 1) (P.coeff a), ?_,
    fun k => ⟨?_, ?_⟩⟩
  · have hk : ∀ k, X k * ∑ a ∈ T with pick a = k, monomial (a - Finsupp.single k 1) (P.coeff a) =
        ∑ a ∈ T with pick a = k, monomial a (P.coeff a) := by
      intro k
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      obtain ⟨haTImpl, rfl⟩ := Finset.mem_filter.1 ha
      exact hMonomialIdentity a haTImpl
    rw [Finset.sum_congr rfl fun k _ => hk k,
      show ∑ k, ∑ a ∈ T with pick a = k, monomial a (P.coeff a) =
        ∑ a ∈ T, monomial a (P.coeff a) from Finset.sum_fiberwise T pick _]
    conv_lhs => rw [P.as_sum, ← Finset.sum_filter_add_sum_filter_not P.support (· ≠ 0)]
    rw [add_comm]
    congr 1
    rw [Finset.sum_eq_single 0, C_apply]
    · intro b hb hb0Impl
      exact absurd (Finset.mem_filter.1 hb).2 (not_not.2 hb0Impl)
    · intro h0
      rw [notMem_support_iff.1 fun h => h0 (Finset.mem_filter.2 ⟨h, not_not.2 rfl⟩)]
      simp
  · refine (supportCoeffBound_19 _ _).trans ?_
    simp_rw [supportCoeffEqNatAbs]
    exact Finset.sum_le_sum_of_subset ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
    have hAsIdealIffValuation : a ∈ P.support := Finset.mem_of_mem_filter a (Finset.mem_of_mem_filter a ha)
    calc (monomial (a - Finsupp.single k 1) (P.coeff a)).totalDegree
        ≤ (a - Finsupp.single k 1).degree := totalDegree_monomial_le _ _
      _ ≤ a.degree := Finsupp.degree_mono tsub_le_self
      _ ≤ P.totalDegree := le_totalDegree hAsIdealIffValuation

end Arithmetic.V.EffectiveForm.HeightBounds.MvPolynomialCardCondition_12
