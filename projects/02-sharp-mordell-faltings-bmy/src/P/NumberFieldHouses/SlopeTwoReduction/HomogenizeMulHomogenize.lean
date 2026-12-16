import P.NumberFieldHouses.SlopeTwoReduction.SymbolUse
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Homogenize

noncomputable section
namespace Arithmetic.Flat.SlopeTwoReduction
namespace SymbolCondition
open Polynomial Finset

variable {K : Type*} [Field K]

def ioo_2 (p : ℕ) : K[X] := ∑ j ∈ Ioo 0 p, C ((j : K)⁻¹) * X ^ j

lemma iooIdentity (p m : ℕ) :
    (ioo_2 p : K[X]).coeff m = if 0 < m ∧ m < p then (m : K)⁻¹ else 0 := by
  simp only [ioo_2, finset_sum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [mem_Ioo]

lemma iooLeP (p : ℕ) : (ioo_2 p : K[X]).natDegree ≤ p := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro m hm
  rw [iooIdentity]
  have : ¬ (0 < m ∧ m < p) := by
    have : p < m := by exact_mod_cast hm
    omega
  simp [this]

def low (f : K[X]) (δ : ℕ) : K[X] := ∑ m ∈ range (δ + 1), C (f.coeff m) * X ^ m

def high (p : ℕ) (f : K[X]) (δ : ℕ) : K[X] := ∑ m ∈ range (δ + 1), C (f.coeff (m + p)) * X ^ m

lemma lowBound_10 (f : K[X]) (δ : ℕ) : (low f δ).natDegree ≤ δ := by
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (by simpa [Nat.lt_succ_iff] using hm)

lemma natDegreeBound_35 (p : ℕ) (f : K[X]) (δ : ℕ) : (high p f δ).natDegree ≤ δ := by
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (by simpa [Nat.lt_succ_iff] using hm)

lemma fEqLow {p δ : ℕ} (f : K[X]) (hδ : δ < p) (hf : f.natDegree ≤ p + δ)
    (hmid : ∀ m, δ < m → m < p → f.coeff m = 0) : f = low f δ + X ^ p * high p f δ := by
  ext m
  simp only [coeff_add, low, high, finset_sum_coeff, coeff_C_mul_X_pow, coeff_X_pow_mul']
  rw [Finset.sum_ite_eq]
  by_cases h1 : m ≤ δ
  · have : ¬ p ≤ m := by omega
    simp [this, mem_range, Nat.lt_succ_iff.mpr h1]
  · by_cases h2 : m < p
    · have : ¬ p ≤ m := by omega
      simp [this, mem_range, hmid m (by omega) h2, h1]
    · have h3 : p ≤ m := by omega
      simp only [h3, if_true]
      rw [Finset.sum_ite_eq]
      by_cases h4 : m - p ≤ δ
      · simp [mem_range, Nat.lt_succ_iff.mpr h4, Nat.sub_add_cancel h3]
        omega
      · have h5 : f.coeff m = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        simp [mem_range, h5]
        omega

variable (K) in
def elimSplit (n : ℕ) : K[X] := ∏ j ∈ Icc 1 n, (X + C (j : K))

lemma elimSplitLeN (n : ℕ) : (elimSplit K n).natDegree ≤ n := by
  refine (natDegree_prod_le _ _).trans (le_of_eq ?_)
  simp only [natDegree_X_add_C, sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
  omega

lemma elimSplitEqIcc (n : ℕ) (x : K) : (elimSplit K n).eval x = ∏ j ∈ Icc 1 n, (x + j) := by
  simp [elimSplit, eval_prod]

def lagrangeNodalWeight (n : ℕ) (s : Finset ℕ) (k : ℕ) : K :=
  Lagrange.nodalWeight s (fun k : ℕ => (k : K)) k * (elimSplit K n).eval (k : K)

variable (K) in
def homogenizeMul (n : ℕ) (s : Finset ℕ) : K[X] := ∑ k ∈ s, C (lagrangeNodalWeight n s k) * X ^ k

lemma coeffIdentity_288 (n : ℕ) (s : Finset ℕ) (g : K[X]) (m : ℕ) (hs : ∀ k ∈ s, k ≤ m) :
    (homogenizeMul K n s * g).coeff m = ∑ k ∈ s, lagrangeNodalWeight n s k * g.coeff (m - k) := by
  simp only [homogenizeMul, Finset.sum_mul, finset_sum_coeff, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  exact sum_congr rfl fun k hk => by simp [hs k hk]

section CharP
variable (p : ℕ) [hp : Fact p.Prime] [CharP K p]

lemma injOnGtZMod (s : Finset ℕ) (hs : ∀ k ∈ s, k < p) :
    Set.InjOn (fun k : ℕ => (k : K)) s := by
  intro a ha b hb hab
  have := (CharP.natCast_eq_natCast K p).mp hab
  exact Nat.ModEq.eq_of_lt_of_lt this (hs a ha) (hs b hb)

lemma charPNatCastEqNatCastNe {a b : ℕ} (h1 : a < b) (h2 : b < a + p) : (b : K) ≠ (a : K) := by
  intro h
  have := (CharP.natCast_eq_natCast K p).mp h
  have h3 := (Nat.modEq_iff_dvd' h1.le).mp this.symm
  have := Nat.le_of_dvd (by omega) h3
  omega

lemma lagrangeEqElimSplit (n : ℕ) (s : Finset ℕ) (m : ℕ) (hspImpl : ∀ k ∈ s, k < p) (hcard : n < s.card)
    (hs : ∀ k ∈ s, k < m ∧ m < k + p) :
    (Lagrange.nodal s (fun k : ℕ => (k : K))).eval (m : K) * (homogenizeMul K n s * ioo_2 p).coeff m =
      (elimSplit K n).eval (m : K) := by
  have hinj := injOnGtZMod (K := K) p s hspImpl
  have elimNode : ∀ k ∈ s, (m : K) ≠ (fun k : ℕ => (k : K)) k :=
    fun k hk => charPNatCastEqNatCastNe (K := K) p (hs k hk).1 (hs k hk).2
  have hdegImpl : (elimSplit K n).degree < s.card := by
    have := elimSplitLeN (K := K) n
    calc (elimSplit K n).degree ≤ (elimSplit K n).natDegree := degree_le_natDegree
      _ < s.card := by exact_mod_cast (lt_of_le_of_lt this hcard)
  conv_rhs => rw [Lagrange.eq_interpolate hinj hdegImpl]
  rw [Lagrange.eval_interpolate_not_at_node _ elimNode,
    coeffIdentity_288 n s _ m fun k hk => (hs k hk).1.le]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have h1 := hs k hk
  rw [iooIdentity, if_pos (by omega), Nat.cast_sub h1.1.le, lagrangeNodalWeight]
  ring

lemma elimSplitEqZero {n m : ℕ} (hpn : p = 2 * n + 1) (h1 : n < m) (h2 : m < p) :
    (elimSplit K n).eval (m : K) = 0 := by
  rw [elimSplitEqIcc]
  refine prod_eq_zero (i := p - m) (by rw [mem_Icc]; omega) ?_
  rw [← Nat.cast_add, Nat.add_sub_cancel' h2.le, CharP.cast_eq_zero]

lemma elimSplitNeZero {n : ℕ} (hpn : p = 2 * n + 1) : (elimSplit K n).eval 0 ≠ 0 := by
  rw [elimSplitEqIcc, prod_ne_zero_iff]
  intro j hj
  rw [mem_Icc] at hj
  rw [zero_add, ne_eq, CharP.cast_eq_zero_iff K p]
  intro hd
  have := Nat.le_of_dvd (by omega) hd
  omega

lemma natDegreeLeN_15 (n N : ℕ) (s : Finset ℕ) (hs : ∀ k ∈ s, k ≤ N) : (homogenizeMul K n s).natDegree ≤ N :=
  natDegree_sum_le_of_forall_le _ _ fun k hk => (natDegree_C_mul_X_pow_le _ _).trans (hs k hk)

lemma coeffIdentity_226 (n : ℕ) (s : Finset ℕ) : (homogenizeMul K n s).coeff 0 = if 0 ∈ s then lagrangeNodalWeight n s 0 else 0 := by
  simp only [homogenizeMul, finset_sum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]

lemma lagrangeNeZero (s : Finset ℕ) (m : ℕ) (hs : ∀ k ∈ s, k < m ∧ m < k + p) :
    (Lagrange.nodal s (fun k : ℕ => (k : K))).eval (m : K) ≠ 0 :=
  Lagrange.eval_nodal_not_at_node fun k hk => charPNatCastEqNatCastNe (K := K) p (hs k hk).1 (hs k hk).2

theorem natDegreeDistinct_2 {n : ℕ} (hpn : p = 2 * n + 1) : ∃ (b a r : Fin 2 → K[X]) (κ : K), κ ≠ 0 ∧
    (∀ i : Fin 2, (b i).natDegree ≤ n + i ∧ (a i).natDegree ≤ n + i ∧ (r i).natDegree ≤ n + i ∧
      b i * ioo_2 p = a i + X ^ p * r i) ∧
    b 1 * a 0 - b 0 * a 1 = C κ * X ^ p := by
  have hn : 1 ≤ n := by have := hp.out.two_le; omega
  set s0 : Finset ℕ := range (n + 1)
  set s1 : Finset ℕ := Icc 1 (n + 1)
  set b0Impl := homogenizeMul K n s0
  set b1Impl := homogenizeMul K n s1
  have hb0Impl : b0Impl.natDegree ≤ n := natDegreeLeN_15 n n s0 fun k hk => by
    simp only [s0, mem_range] at hk; omega
  have hb1 : b1Impl.natDegree ≤ n + 1 := natDegreeLeN_15 n (n + 1) s1 fun k hk => by
    simp only [s1, mem_Icc] at hk; omega
  have hl := iooLeP (K := K) p
  have hMemRangeIdentity_2 : ∀ k ∈ s0, k < p := fun k hk => by simp only [s0, mem_range] at hk; omega
  have hMemIccIdentity_6 : ∀ k ∈ s1, k < p := fun k hk => by simp only [s1, mem_Icc] at hk; omega
  have hc0 : n < s0.card := by simp [s0]
  have hc1 : n < s1.card := by simp [s1]
  have mulEqNorm_3 : ∀ m, n < m → m < p → (b0Impl * ioo_2 p).coeff m = 0 := by
    intro m h1 h2
    have hs : ∀ k ∈ s0, k < m ∧ m < k + p := fun k hk => by simp only [s0, mem_range] at hk; omega
    have key := lagrangeEqElimSplit (K := K) p n s0 m hMemRangeIdentity_2 hc0 hs
    rw [elimSplitEqZero p hpn h1 h2] at key
    exact (mul_eq_zero.mp key).resolve_left (lagrangeNeZero p s0 m hs)
  have hIooIdentity_5 : ∀ m, n + 1 < m → m < p → (b1Impl * ioo_2 p).coeff m = 0 := by
    intro m h1 h2
    have hs : ∀ k ∈ s1, k < m ∧ m < k + p := fun k hk => by simp only [s1, mem_Icc] at hk; omega
    have key := lagrangeEqElimSplit (K := K) p n s1 m hMemIccIdentity_6 hc1 hs
    rw [elimSplitEqZero p hpn (by omega) h2] at key
    exact (mul_eq_zero.mp key).resolve_left (lagrangeNeZero p s1 m hs)
  have hIooDistinct : (b1Impl * ioo_2 p).coeff p ≠ 0 := by
    have hs : ∀ k ∈ s1, k < p ∧ p < k + p := fun k hk => by simp only [s1, mem_Icc] at hk; omega
    have key := lagrangeEqElimSplit (K := K) p n s1 p hMemIccIdentity_6 hc1 hs
    rw [CharP.cast_eq_zero] at key
    intro h0
    rw [h0, mul_zero] at key
    exact elimSplitNeZero p hpn key.symm
  have e0 := fEqLow (b0Impl * ioo_2 p) (show n < p by omega)
    ((natDegree_mul_le).trans (by omega)) mulEqNorm_3
  have e1 := fEqLow (b1Impl * ioo_2 p) (show n + 1 < p by omega)
    ((natDegree_mul_le).trans (by omega)) hIooIdentity_5
  set a0 := low (b0Impl * ioo_2 p) n
  set tendstoGtAtTop := high p (b0Impl * ioo_2 p) n
  set a1 := low (b1Impl * ioo_2 p) (n + 1)
  set r1 := high p (b1Impl * ioo_2 p) (n + 1)
  set g := b0Impl * r1 - b1Impl * tendstoGtAtTop
  have hdetImpl : b1Impl * a0 - b0Impl * a1 = X ^ p * g := by
    simp only [g]; linear_combination (-b1Impl) * e0 + b0Impl * e1
  have hdegImpl : (b1Impl * a0 - b0Impl * a1).natDegree ≤ p := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (by have : a0.natDegree ≤ n := lowBound_10 _ _; omega)
    · exact natDegree_mul_le.trans (by have : a1.natDegree ≤ n + 1 := lowBound_10 _ _; omega)
  have hg : g = C (g.coeff 0) := by
    by_cases hg0 : g = 0
    · rw [hg0]; simp
    · apply eq_C_of_natDegree_eq_zero
      rw [hdetImpl, natDegree_mul (pow_ne_zero _ X_ne_zero) hg0, natDegree_X_pow] at hdegImpl
      omega
  have hκ : g.coeff 0 ≠ 0 := by
    have hCoeffEqCoeffIdentity : b1Impl.coeff 0 = 0 := by rw [coeffIdentity_226]; simp [s1]
    have hCoeffDistinct_5 : b0Impl.coeff 0 ≠ 0 := by
      rw [coeffIdentity_226, if_pos (by simp [s0]), lagrangeNodalWeight]
      refine mul_ne_zero (Lagrange.nodalWeight_ne_zero (injOnGtZMod p s0 hMemRangeIdentity_2) (by simp [s0])) ?_
      simpa using elimSplitNeZero (K := K) p hpn
    have hCoeffIdentity_12 : r1.coeff 0 = (b1Impl * ioo_2 p).coeff p := by
      simp only [r1, high, finset_sum_coeff, coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq]; simp
    simp only [g, coeff_sub, mul_coeff_zero, hCoeffEqCoeffIdentity, zero_mul, sub_zero, hCoeffIdentity_12]
    exact mul_ne_zero hCoeffDistinct_5 hIooDistinct
  refine ⟨![b0Impl, b1Impl], ![a0, a1], ![tendstoGtAtTop, r1], g.coeff 0, hκ, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨hb0Impl, lowBound_10 _ _, natDegreeBound_35 _ _ _, e0⟩
    · exact ⟨hb1, lowBound_10 _ _, natDegreeBound_35 _ _ _, e1⟩
  · show b1Impl * a0 - b0Impl * a1 = C (g.coeff 0) * X ^ p
    rw [hdetImpl, mul_comm]
    exact congrArg (· * X ^ p) hg

end CharP

lemma natDegreeBound_31 (f : K[X]) : (f.comp (X + 1)).natDegree ≤ f.natDegree := by
  refine natDegree_comp_le.trans ?_
  rw [show (X + 1 : K[X]) = X + C 1 by simp, natDegree_X_add_C, mul_one]

lemma homogenizeEqMvPolynomial (p : ℕ) :
    ((X + 1 : K[X]) ^ p).homogenize p = (MvPolynomial.X 0 + MvPolynomial.X 1) ^ p := by
  apply homogenize_eq_of_isHomogeneous
  · simpa using ((MvPolynomial.isHomogeneous_X K (0 : Fin 2)).add
      (MvPolynomial.isHomogeneous_X K (1 : Fin 2))).pow p
  · simp

lemma subEqPow_9 (p : ℕ) [hp : Fact p.Prime] [CharP K p] :
    ∀ j, j < p → (((p - 1).choose j : ℕ) : K) = (-1) ^ j := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have h1 : ((p.choose (j + 1) : ℕ) : K) = 0 := by
      rw [CharP.cast_eq_zero_iff K p]
      exact hp.out.dvd_choose_self (by omega) hj
    have h2 : p.choose (j + 1) = (p - 1).choose j + (p - 1).choose (j + 1) := by
      have := Nat.choose_succ_succ' (p - 1) j
      rwa [Nat.sub_add_cancel hp.out.one_lt.le] at this
    rw [h2, Nat.cast_add] at h1
    rw [pow_succ, ← ih (by omega)]
    linear_combination h1

lemma wittVectorEqCoeff_38 (p : ℕ) [hp : Fact p.Prime] (k : ℕ) :
    (p : ℤ) * ((WittVector.teichmuller p (X - 1 : ℤ[X]) + 1).coeff 1).coeff k =
      ((X - 1 : ℤ[X]) ^ p + 1 - X ^ p).coeff k := by
  set z := WittVector.teichmuller p (X - 1 : ℤ[X]) + 1
  have hg : WittVector.ghostComponent 1 z = (X - 1) ^ p + 1 := by
    simp [z, WittVector.ghostComponent_teichmuller]
  rw [WittVector.ghostComponent_apply, wittPolynomial_one] at hg
  have h0 : z.coeff 0 = X := by
    simp [z, WittVector.add_coeff_zero, WittVector.teichmuller_coeff_zero]
  simp only [map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, map_pow, h0] at hg
  have h3 : (p : ℤ[X]) * z.coeff 1 = (X - 1) ^ p + 1 - X ^ p := by
    rw [← hg]; simp
  rw [← h3, show (p : ℤ[X]) = C (p : ℤ) by simp, coeff_C_mul]

lemma mvPolynomialEqIoo (hSC : PrimeDepCondition_10) (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    MvPolynomial.aeval ![(X - 1 : (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)[X]), 1] (depInProof_6 p) = ioo_2 p := by
  have haddImpl := ((hSC p hp2).2 (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)[X] (WittVector.teichmuller p (X - 1)) 1).1
  have t1 : (WittVector.teichmuller p (X - 1 : (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)[X])).coeff 1 = 0 := by
    apply WittVector.teichmuller_coeff_pos; norm_num
  have t2 : (1 : WittVector p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)[X]).coeff 1 = 0 := by
    apply WittVector.one_coeff_eq_of_pos; norm_num
  rw [t1, t2, WittVector.teichmuller_coeff_zero, WittVector.one_coeff_zero, zero_add, zero_add] at haddImpl
  rw [← haddImpl]
  have hmapImpl : WittVector.map (Polynomial.mapRingHom (Int.castRingHom (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)))
      (WittVector.teichmuller p (X - 1 : ℤ[X]) + 1) = WittVector.teichmuller p (X - 1) + 1 := by
    simp [WittVector.map_teichmuller]
  rw [← hmapImpl, WittVector.map_coeff]
  ext k
  simp only [Polynomial.coe_mapRingHom, Polynomial.coeff_map, eq_intCast]
  set aevalIdentity_14 := ((WittVector.teichmuller p (X - 1 : ℤ[X]) + 1).coeff 1).coeff k
  have hk := wittVectorEqCoeff_38 p k
  have hc : ((X - 1 : ℤ[X]) ^ p).coeff k = (-1) ^ (p - k) * (p.choose k : ℤ) := by
    rw [show (X - 1 : ℤ[X]) = X + C (-1) by simp [sub_eq_add_neg], coeff_X_add_C_pow]
  rw [coeff_sub, coeff_add, hc, coeff_one, coeff_X_pow] at hk
  have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hodd : Odd p := hp.out.odd_of_ne_two hp2
  rw [iooIdentity]
  split_ifs with h
  · obtain ⟨q, hq⟩ := hp.out.dvd_choose_self (show k ≠ 0 by omega) h.2
    have hz : aevalIdentity_14 = (-1) ^ (p - k) * q := by
      rw [if_neg (by omega), if_neg (by omega), hq] at hk
      apply mul_left_cancel₀ hpz
      push_cast at hk ⊢
      linear_combination hk
    have hq2Impl : (p - 1).choose (k - 1) = q * k := by
      have := Nat.add_one_mul_choose_eq (p - 1) (k - 1)
      rw [Nat.sub_add_cancel hp.out.one_lt.le, Nat.sub_add_cancel (by omega : 1 ≤ k), hq] at this
      exact Nat.eq_of_mul_eq_mul_left hp.out.pos (by rw [this]; ring)
    have h1 := subEqPow_9 (K := ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) p (k - 1) (by omega)
    rw [hq2Impl] at h1
    push_cast at h1
    apply eq_inv_of_mul_eq_one_left
    rw [hz]
    push_cast
    have h4 : ((-1 : ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) ^ (p - k)) * (-1) ^ (k - 1) = 1 := by
      rw [← pow_add, show p - k + (k - 1) = p - 1 by omega]
      exact (Nat.Odd.sub_odd hodd odd_one).neg_one_pow
    linear_combination ((-1 : ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) ^ (p - k)) * h1 + h4
  · have hz : aevalIdentity_14 = 0 := by
      refine (mul_eq_zero.mp ?_).resolve_left hpz
      rw [hk]
      by_cases h0 : k = 0
      · subst h0
        simp [hodd.neg_one_pow, hp.out.ne_zero.symm]
      · by_cases hkp : k = p
        · subst hkp; simp [h0]
        · have : p < k := by omega
          simp [h0, hkp, Nat.choose_eq_zero_of_lt this]
    simp [hz]

lemma mvPolynomialIdentity_583 (q : MvPolynomial (Fin 2) K) :
    (MvPolynomial.aeval ![(X - 1 : K[X]), 1] q).comp (X + 1) = MvPolynomial.aeval ![X, 1] q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [add_comp, hf, hg]
  | mul_X f i hf =>
    simp only [map_mul, mul_comp, hf, MvPolynomial.aeval_X]
    fin_cases i <;> simp

lemma depEqIoo (hSC : PrimeDepCondition_10) (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    depInProof_6 p = ((ioo_2 p : (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)[X]).comp (X + 1)).homogenize p := by
  symm
  apply homogenize_eq_of_isHomogeneous ((hSC p hp2).1)
  rw [← mvPolynomialEqIoo hSC p hp2, mvPolynomialIdentity_583]

end SymbolCondition

open SymbolCondition Polynomial in
theorem outPrime_18 : SymbolCondition := by
  intro hSC p _ hp2
  obtain ⟨n, hpn⟩ : ∃ n, p = 2 * n + 1 :=
    ⟨p / 2, by have := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp2; omega⟩
  obtain ⟨b, a, r, κ, hκ, h, hdetImpl⟩ := natDegreeDistinct_2 (K := ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) p hpn
  have hl : ((ioo_2 p : (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)[X]).comp (X + 1)).natDegree ≤ p :=
    (natDegreeBound_31 _).trans (iooLeP p)
  have hX : ((X + 1 : (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)[X]) ^ p).natDegree ≤ p :=
    natDegree_pow_le.trans (by rw [show (X + 1 : (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)[X]) = X + C 1 by simp,
      natDegree_X_add_C, mul_one])
  refine ⟨fun i => ((b i).comp (X + 1)).homogenize (n + i),
    fun i => ((a i).comp (X + 1)).homogenize (n + i), κ, hκ, fun i => ⟨?_, ?_⟩, ?_⟩
  · have := i.isLt
    exact ⟨n + i, isHomogeneous_homogenize _, isHomogeneous_homogenize _, by omega, by omega⟩
  · obtain ⟨hb, ha, hr, e⟩ := h i
    have e' : (b i).comp (X + 1) * (ioo_2 p).comp (X + 1) =
        (a i).comp (X + 1) + (X + 1) ^ p * (r i).comp (X + 1) := by
      have h2 : (b i * ioo_2 p).comp (X + 1) = (a i + X ^ p * r i).comp (X + 1) := by rw [e]
      rwa [mul_comp, add_comp, mul_comp, X_pow_comp] at h2
    rw [depEqIoo hSC p hp2]
    refine ⟨-((r i).comp (X + 1)).homogenize (n + i), ?_⟩
    rw [← homogenize_one, ← homogenize_mul _ _ (by simp) ((natDegreeBound_31 _).trans ha),
      ← homogenize_mul _ _ ((natDegreeBound_31 _).trans hb) hl, add_comm (n + (i : ℕ)) p,
      ← homogenize_sub, ← homogenizeEqMvPolynomial, mul_neg, ← homogenize_mul _ _ hX
        ((natDegreeBound_31 _).trans hr), ← homogenize_neg]
    congr 1
    linear_combination (-1 : (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)[X]) * e'
  · obtain ⟨hb0Impl, ha0, -, -⟩ := h 0
    obtain ⟨hb1, ha1Impl, -, -⟩ := h 1
    simp only [Fin.val_zero, Fin.val_one, add_zero] at hb0Impl ha0 hb1 ha1Impl ⊢
    rw [← homogenize_mul _ _ ((natDegreeBound_31 _).trans hb1)
        ((natDegreeBound_31 _).trans ha0),
      ← homogenize_mul _ _ ((natDegreeBound_31 _).trans hb0Impl)
        ((natDegreeBound_31 _).trans ha1Impl),
      show n + 1 + n = p by omega, show n + (n + 1) = p by omega, ← homogenize_sub,
      ← homogenizeEqMvPolynomial, ← homogenize_C_mul]
    congr 1
    have h2 : (b 1 * a 0 - b 0 * a 1).comp (X + 1) = (C κ * X ^ p).comp (X + 1) := by rw [hdetImpl]
    rwa [sub_comp, mul_comp, mul_comp, mul_comp, C_comp, X_pow_comp] at h2

end Arithmetic.Flat.SlopeTwoReduction
