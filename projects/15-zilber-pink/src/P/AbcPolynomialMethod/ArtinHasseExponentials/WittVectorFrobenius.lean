module
public import P.AbcPolynomialMethod.ArtinHasseExponentials.WittVectorRangeCoeffToZModData
public import P.AbcPolynomialMethod.WittCoordinatePolynomials.PderivEqZero

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ProdEqOneDepTheory
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {c : ℕ → ℕ} {S : Type} [CommRing S]

theorem iccLePow (h0 : c 0 = 1) {N : ℕ} (hN : N ≠ 0) :
    ∑ i ∈ Finset.range N, (c i : S) * 0 ^ i = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hN
  simp [Finset.sum_range_succ', h0]

theorem powNeZero_4 (n : ℕ) : p ^ n ≠ 0 := (pow_pos (Fact.out : p.Prime).pos n).ne'

theorem wittVectorEqOne_2 (h0 : c 0 = 1) (n : ℕ) (ν : S) : rangeCoeff_3 c n (0 : WittVector p S) ν = 1 := by
  simp only [rangeCoeff_3, WittVector.zero_coeff, zero_mul]
  exact Finset.prod_eq_one fun _ _ => iccLePow h0 (powNeZero_4 n)

theorem oneIdentity_47 (h0 : c 0 = 1) (n : ℕ) (ξ : WittVector p S) : rangeCoeff_3 c n ξ 0 = 1 := by
  simp only [rangeCoeff_3, zero_pow (powNeZero_4 _), mul_zero]
  exact Finset.prod_eq_one fun _ _ => iccLePow h0 (powNeZero_4 n)

theorem outPrimeEq (h0 : c 0 = 1) {n n' : ℕ} (hn : n ≤ n') (ξ : WittVector p S) {ν : S}
    (hν : ν ^ p ^ n = 0) : rangeCoeff_3 c n' ξ ν = rangeCoeff_3 c n ξ ν := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hvImpl : ∀ i, p ^ n ≤ i → ν ^ i = 0 := fun i hi => pow_eq_zero_of_le hi hν
  unfold rangeCoeff_3
  rw [← Finset.prod_range_mul_prod_Ico _ hn, Finset.prod_eq_one (s := Finset.Ico n n'), mul_one]
  · refine Finset.prod_congr rfl fun k _ => ?_
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.pow_le_pow_right hp hn),
      Finset.sum_eq_zero (s := Finset.Ico _ _), add_zero]
    intro i hi
    rw [mul_pow, ← pow_mul, hvImpl _ ((Finset.mem_Ico.1 hi).1.trans
      (Nat.le_mul_of_pos_left i (pow_pos hp k))), mul_zero, mul_zero]
  · intro k hk
    rw [hvImpl _ (Nat.pow_le_pow_right hp (Finset.mem_Ico.1 hk).1), mul_zero]
    exact iccLePow h0 (powNeZero_4 n')

theorem mulEqOne_36 (hc : WittVectorRangeCoeffToZModData p c) (hp : (p : S) = 0) {n : ℕ} {ν : S} (hν : ν ^ p ^ n = 0)
    (ξ : WittVector p S) : rangeCoeff_3 c n ξ ν * rangeCoeff_3 c n (-ξ) ν = 1 := by
  have h := hc.add S hp n ν hν ξ (-ξ)
  rwa [add_neg_cancel, wittVectorEqOne_2 hc.zero, eq_comm] at h

theorem rangeIdentity_59 (h0 : c 0 = 1) {n j : ℕ} (hj : j < n) {ξ : WittVector p S}
    (hξ : ∀ k ≠ j, ξ.coeff k = 0) (ν : S) :
    rangeCoeff_3 c n ξ ν = ∑ i ∈ Finset.range (p ^ n), (c i : S) * (ξ.coeff j * ν ^ p ^ j) ^ i := by
  unfold rangeCoeff_3
  refine Finset.prod_eq_single_of_mem j (Finset.mem_range.2 hj) fun k _ hk => ?_
  simp only [hξ k hk, zero_mul]
  exact iccLePow h0 (powNeZero_4 n)

variable {K : Type} [CommRing K] [Algebra K S]

theorem toRingHomIdentity (h0 : c 0 = 1) (n : ℕ) (ξ : WittVector p K) (ν : S) :
    ∃ g : Polynomial K, g.coeff 0 = 1 ∧
      rangeCoeff_3 c n (WittVector.map (algebraMap K S) ξ) ν = Polynomial.aeval ν g := by
  refine ⟨rangeCoeff_3 c n (WittVector.map Polynomial.C ξ) Polynomial.X, ?_, ?_⟩
  · rw [Polynomial.coeff_zero_eq_eval_zero]
    simp only [rangeCoeff_3, Polynomial.eval_prod, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_natCast, WittVector.map_coeff, Polynomial.eval_C,
      Polynomial.eval_X]
    exact oneIdentity_47 h0 n ξ
  · simp only [rangeCoeff_3, map_prod, map_sum, map_mul, map_pow, map_natCast, WittVector.map_coeff,
      Polynomial.aeval_C, Polynomial.aeval_X]

theorem aevalMemAdjoin {N : Submodule K S} {ν : S} (h : ∀ s, ν ^ s ∈ N) (g : Polynomial K) :
    Polynomial.aeval ν g ∈ N := by
  refine Polynomial.induction_on' g (fun f f' hf hf' => ?_) (fun s a => ?_)
  · rw [map_add]
    exact N.add_mem hf hf'
  · rw [Polynomial.aeval_monomial, ← Algebra.smul_def]
    exact N.smul_mem a (h s)

theorem polynomialMemN {N : Submodule K S} {ν : S} (h : ∀ s, ν ^ (s + 1) ∈ N)
    {g : Polynomial K} (hg : g.coeff 0 = 1) : Polynomial.aeval ν g - 1 ∈ N := by
  have h' : ∀ s, ν ^ s ∈ N.comap (LinearMap.mulLeft K ν) := fun s => by
    simpa only [Submodule.mem_comap, LinearMap.mulLeft_apply, ← pow_succ'] using h s
  rw [← Polynomial.X_mul_divX_add g, hg, map_one, map_add, map_mul, Polynomial.aeval_X, map_one,
    add_sub_cancel_right]
  exact aevalMemAdjoin h' g.divX

theorem wittVectorMemN (h0 : c 0 = 1) {N : Submodule K S} {ν : S} (h : ∀ s, ν ^ s ∈ N) (n : ℕ)
    (z : ℤ) : rangeCoeff_3 c n (z : WittVector p S) ν ∈ N := by
  obtain ⟨g, -, hg⟩ := toRingHomIdentity h0 n (z : WittVector p K) ν
  rw [map_intCast] at hg
  exact hg ▸ aevalMemAdjoin h g

theorem wittVectorMemN_2 (h0 : c 0 = 1) {N : Submodule K S} {ν : S}
    (h : ∀ s, ν ^ (s + 1) ∈ N) (n : ℕ) (z : ℤ) : rangeCoeff_3 c n (z : WittVector p S) ν - 1 ∈ N := by
  obtain ⟨g, hg0, hg⟩ := toRingHomIdentity h0 n (z : WittVector p K) ν
  rw [map_intCast] at hg
  exact hg ▸ polynomialMemN h hg0

theorem wittVectorEqRange (K : Type) [CommRing K] [CharP K p] [Algebra K S] (h0 : c 0 = 1) {n j : ℕ}
    (hj : j < n) (ν : S) :
    rangeCoeff_3 c n ((((p : ℤ) ^ j : ℤ)) : WittVector p S) ν =
      ∑ i ∈ Finset.range (p ^ n), (c i : S) * (ν ^ p ^ j) ^ i := by
  have hz : ((((p : ℤ) ^ j : ℤ)) : WittVector p S) =
      WittVector.map (algebraMap K S) ((p : WittVector p K) ^ j) := by
    simp
  rw [hz, rangeIdentity_59 h0 hj]
  · simp only [WittVector.map_coeff, WittVector.coeff_p_pow, map_one, one_mul]
  · intro k hk
    rw [WittVector.map_coeff, WittVector.coeff_p_pow_eq_zero p K hk, map_zero]

theorem wittVectorFrobenius (hp : (p : S) = 0) (ξ : WittVector p S) (i k : ℕ) :
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[i] ξ).coeff k = ξ.coeff k ^ p ^ i := by
  nontriviality S
  haveI : CharP S p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hp
  exact WittVector.iterate_frobenius_coeff ξ i k

theorem wittVectorFrobenius_2 (z : ℤ) (i : ℕ) :
    (⇑(WittVector.frobenius (p := p) (R := S)))^[i] (z : WittVector p S) = z := by
  induction i <;> simp [Function.iterate_succ_apply', *]

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ProdEqOneDepTheory
