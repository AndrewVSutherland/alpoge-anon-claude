import P.NumberFieldHouses.HomogeneousProjections.IsAlgClosedPrimeCondition2

noncomputable section
namespace Arithmetic.IntegralPoints
open Arithmetic.D hiding MonicMonicDegDerivativeData subringInProof_5 k1Impl arithmeticInProof_3 PrimeCharPCondition_25 IsAlgClosedPrimeCondition_4 IsAlgClosedPrimeCondition IsAlgClosedPrimeCondition_3 IsAlgClosedPrimeCondition_2 IsAlgClosedPrimeCondition_5
open Polynomial

private theorem uEqCoeff {K : Type} [Field K] (u : K[X][X]) (h : K[X]) :
    ∃ m ρ : K[X][X], u = C h * m + ρ ∧ ∀ i, ρ.coeff i = u.coeff i % h := by
  refine ⟨∑ i ∈ u.support, monomial i (u.coeff i / h), ∑ i ∈ u.support, monomial i (u.coeff i % h), ?_,
    fun j => ?_⟩
  · ext1 j
    rw [coeff_add, coeff_C_mul, finset_sum_coeff, finset_sum_coeff]
    simp only [coeff_monomial, Finset.sum_ite_eq, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with hj
    · exact (EuclideanDomain.div_add_mod _ _).symm
    · rw [notMem_support_iff.1 hj]; simp
  · rw [finset_sum_coeff]
    simp only [coeff_monomial, Finset.sum_ite_eq, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with hj
    · rfl
    · rw [notMem_support_iff.1 hj, EuclideanDomain.zero_mod]

private theorem xEqY_45 {K : Type} [Field K] {G x y : K[X][X]} (h : G ∣ x - y)
    (hx : x.degree < G.degree) (hy : y.degree < G.degree) : x = y :=
  sub_eq_zero.1 (eq_zero_of_dvd_of_degree_lt h ((degree_sub_le x y).trans_lt (max_lt hx hy)))

theorem unfoldHmono_2 (h0 : MvPolynomialCondition_3) : IsAlgClosedPrimeCondition_7 := by
  unfold IsAlgClosedPrimeCondition_7
  intro K _ _ p _ _ a N G b c Δ hA hp q qs cardLeIntermediateField R R' hrep hsmImpl
  unfold MvPolynomialCondition_3 at h0
  obtain ⟨hmul, haddImpl, hmono, hdt, hderImpl, hmodImpl, hCmul, hmonImpl⟩ := h0 K a
  obtain ⟨r1, r2⟩ := hrep
  obtain ⟨isLocalizationMk, hAdjoinRoot_10⟩ := hsmImpl
  have hG := hA.monic
  have hpp : p.Prime := Fact.out
  have hG1Impl : G ≠ 1 := by
    intro h; have h1 := hA.deg; rw [h, natDegree_one] at h1; have := hA.N2; omega
  have hEqImpl : (Δ ^ p).natDegree = p * Δ.natDegree := natDegree_pow _ _
  have hAevalDistinct_2 : (Δ ^ p).natDegree ≠ 0 := by
    have := hA.nLtNatDegree
    have : 0 < p * Δ.natDegree := Nat.mul_pos hpp.pos (by omega)
    omega
  have listHeightLog : Δ ^ p ≠ 0 := fun h => hAevalDistinct_2 (by rw [h, natDegree_zero])
  rw [← hEqImpl] at isLocalizationMk hAdjoinRoot_10
  have hp' : (30 : ℤ) * a * N ^ 2 < p := by exact_mod_cast hp
  have ha1Impl : (1 : ℤ) ≤ a := by exact_mod_cast hA.a1
  have hN2 : (2 : ℤ) ≤ N := by exact_mod_cast hA.N2
  have haN : (0 : ℤ) ≤ a * N := by positivity
  have key : (a : ℤ) * N < p := by
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ 30 * N by linarith) haN]
  have hMulIdentity_52 : (0 : ℤ) ≤ p * a * N := by positivity
  have hMulEqOneLeIffNeZero : (1 : ℤ) ≤ a * (N - 1) := by nlinarith
  have hValueNeZero_18 : (0 : ℤ) ≤ subringIdentity p N := Nat.cast_nonneg _
  have uniformPointsIffValuationSubring : submoduleInProof_3 a 0 (1 : K[X][X]) := by simpa using hmonImpl 0 0
  have hSubmoduleEqBy_21 : ∀ (k : ℕ) (n : ℤ) (x : K[X][X]), submoduleInProof_3 a n x → submoduleInProof_3 a (k * n) (x ^ k) := by
    intro k n x hx
    induction k with
    | zero => simpa using uniformPointsIffValuationSubring
    | succ k ih =>
      rw [pow_succ, show ((k + 1 : ℕ) : ℤ) * n = k * n + n by push_cast; ring]
      exact hmul _ _ _ _ ih hx
  have DetSubmoduleCondition : submoduleInProof_3 a (a * N - a) (derivative G) := hderImpl _ _ hA.mvPolynomialEval_5
  have hSubmoduleIdentity_40 : submoduleInProof_3 a (a * N - 1) (vandermondeGtDet G) := hdt _ _ hA.mvPolynomialEval_5
  have primesPrime_2 : ∀ (n : ℤ) (x Y : K[X][X]), C (Δ ^ p) * x = Y → submoduleInProof_3 a n Y →
      submoduleInProof_3 a (n - (Δ ^ p).natDegree) x := fun n x Y hExpEqTransLe hY =>
    (hCmul (n - (Δ ^ p).natDegree) (Δ ^ p) x listHeightLog).1 (by rw [sub_add_cancel, hExpEqTransLe]; exact hY)
  obtain ⟨m, ρ, hu, hρ⟩ := uEqCoeff ((b ^ p * qs) %ₘ G) (Δ ^ p)
  have hSubmoduleEqBy_10 : submoduleInProof_3 a ((Δ ^ p).natDegree - 1 + a * ((N : ℤ) - 1)) ρ := by
    intro i hi
    have hui : ((b ^ p * qs) %ₘ G).coeff i ≠ 0 := by
      intro h; apply hi; rw [hρ, h, EuclideanDomain.zero_mod]
    have h1 : (ρ.coeff i).natDegree < (Δ ^ p).natDegree := by
      rw [hρ]; exact natDegree_mod_lt _ hAevalDistinct_2
    have h2 := le_natDegree_of_ne_zero hui
    have h3 := natDegree_modByMonic_lt (b ^ p * qs) hG hG1Impl
    rw [hA.deg] at h3
    have h4 : ((ρ.coeff i).natDegree : ℤ) + 1 ≤ (Δ ^ p).natDegree := by exact_mod_cast h1
    have h5 : (i : ℤ) + 1 ≤ N := by exact_mod_cast (show i + 1 ≤ N by omega)
    nlinarith
  have hmkImpl : ∀ x : K[X][X], AdjoinRoot.mk G (x %ₘ G) = AdjoinRoot.mk G x := fun x =>
    AdjoinRoot.mk_eq_mk.2 ⟨-(x /ₘ G), by linear_combination modByMonic_add_div x G⟩
  have hD : AdjoinRoot.mk G (C Δ) ^ p = AdjoinRoot.mk G b ^ p * AdjoinRoot.mk G (derivative G) ^ p := by
    rw [AdjoinRoot.mk_eq_mk.2 hA.hb, map_mul, mul_pow]
  have e1 := AdjoinRoot.mk_eq_zero.2 r1
  have e2 := AdjoinRoot.mk_eq_zero.2 r2
  have euImpl := congrArg (AdjoinRoot.mk G) hu
  simp only [map_sub, map_mul, map_pow, map_add, hmkImpl] at e1 e2 euImpl
  have hlt : ∀ x : K[X][X], (C (Δ ^ p) * (x %ₘ G)).degree < G.degree := fun x => by
    rw [degree_C_mul listHeightLog]; exact degree_modByMonic_lt _ hG
  have hq : C (Δ ^ p) * ((q - c * m) %ₘ G) = (R + c * ρ) %ₘ G := by
    refine xEqY_45 ?_ (hlt _) (degree_modByMonic_lt _ hG)
    rw [← AdjoinRoot.mk_eq_zero]; simp only [map_sub, map_mul, map_pow, map_add, hmkImpl]
    linear_combination e1 + AdjoinRoot.mk G c * euImpl
  have hs : C (Δ ^ p) * ((qs - derivative G ^ p * m) %ₘ G) = (derivative G ^ p * ρ) %ₘ G := by
    refine xEqY_45 ?_ (hlt _) (degree_modByMonic_lt _ hG)
    rw [← AdjoinRoot.mk_eq_zero]; simp only [map_sub, map_mul, map_pow, map_add, hmkImpl]
    linear_combination AdjoinRoot.mk G qs * hD + AdjoinRoot.mk G (derivative G) ^ p * euImpl
  have ht : C (Δ ^ p) * ((cardLeIntermediateField - vandermondeGtDet G ^ p * m) %ₘ G) = (R' + vandermondeGtDet G ^ p * ρ) %ₘ G := by
    refine xEqY_45 ?_ (hlt _) (degree_modByMonic_lt _ hG)
    rw [← AdjoinRoot.mk_eq_zero]; simp only [map_sub, map_mul, map_pow, map_add, hmkImpl]
    linear_combination e2 + AdjoinRoot.mk G (vandermondeGtDet G) ^ p * euImpl
  have hRangeNotMem : ∀ x : K[X][X], G ∣ x %ₘ G - x := fun x => AdjoinRoot.mk_eq_mk.1 (hmkImpl x)
  refine ⟨(q - c * m) %ₘ G, (qs - derivative G ^ p * m) %ₘ G, (cardLeIntermediateField - vandermondeGtDet G ^ p * m) %ₘ G, ρ, And.intro ?_ ?_, ?_, ?_, ?_,
    hmono _ _ _ (by rw [hEqImpl]; linarith) hSubmoduleEqBy_10, by rw [hq]; exact hRangeNotMem _, by rw [hs]; exact hRangeNotMem _, by rw [ht]; exact hRangeNotMem _⟩
  · rw [← AdjoinRoot.mk_eq_zero]; simp only [map_sub, map_mul, map_pow, hmkImpl]
    linear_combination e1 - AdjoinRoot.mk G c * AdjoinRoot.mk G m * hD
  · rw [← AdjoinRoot.mk_eq_zero]; simp only [map_sub, map_mul, map_pow, hmkImpl]
    linear_combination e2 - AdjoinRoot.mk G (vandermondeGtDet G) ^ p * AdjoinRoot.mk G m * hD
  · have hSubmoduleIdentity_30 : submoduleInProof_3 a (p * a * N + ((Δ ^ p).natDegree - 1 + a * ((N : ℤ) - 1))) R :=
      hmono _ _ _ (by linarith) isLocalizationMk
    have W := primesPrime_2 _ _ _ hq (hmodImpl N _ G _ hG hA.deg hA.mvPolynomialEval_5 (haddImpl _ _ _ hSubmoduleIdentity_30 (hmul _ _ _ _ hA.analyticAtEqDet hSubmoduleEqBy_10)).1).1
    refine hmono _ _ _ ?_ W
    unfold D.arithmeticInProof_3; push_cast; nlinarith
  · have W := primesPrime_2 _ _ _ hs (hmodImpl N _ G _ hG hA.deg hA.mvPolynomialEval_5 (hmul _ _ _ _ (hSubmoduleEqBy_21 p _ _ DetSubmoduleCondition) hSubmoduleEqBy_10)).1
    refine hmono _ _ _ ?_ W
    unfold D.arithmeticInProof_3; push_cast; nlinarith
  · have hSubmoduleIdentity_30 : submoduleInProof_3 a (p * (a * N - 1) + ((Δ ^ p).natDegree - 1 + a * ((N : ℤ) - 1))) R' :=
      hmono _ _ _ (by nlinarith) hAdjoinRoot_10
    have W := primesPrime_2 _ _ _ ht
      (hmodImpl N _ G _ hG hA.deg hA.mvPolynomialEval_5 (haddImpl _ _ _ hSubmoduleIdentity_30 (hmul _ _ _ _ (hSubmoduleEqBy_21 p _ _ hSubmoduleIdentity_40) hSubmoduleEqBy_10)).1).1
    refine hmono _ _ _ ?_ W
    unfold D.arithmeticInProof_3; push_cast; nlinarith

end Arithmetic.IntegralPoints
