import P.AbcPolynomialMethod.CurveEquationsModP.ArithmeticDeductionConditionMul

noncomputable section
namespace ExplicitBounds.CurvesImpl
open Polynomial

private theorem uEqCoeff {K : Type} [Field K] (u : K[X][X]) (h : K[X]) :
    ∃ m ρ : K[X][X], u = C h * m + ρ ∧ ∀ i, ρ.coeff i = u.coeff i % h := by
  refine ⟨∑ i ∈ u.support, monomial i (u.coeff i / h),
    ∑ i ∈ u.support, monomial i (u.coeff i % h), ?_, fun j => ?_⟩
  · ext1 j
    rw [coeff_add, coeff_C_mul, finsetSum_coeff, finsetSum_coeff]
    simp only [coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with hj
    · exact (EuclideanDomain.div_add_mod _ _).symm
    · rw [notMem_support_iff.1 hj]; simp
  · rw [finsetSum_coeff]
    simp only [coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with hj
    · rfl
    · rw [notMem_support_iff.1 hj, EuclideanDomain.zero_mod]

private theorem succPowSucc_12 {K : Type} [Field K] {a : ℕ} {n : ℤ} {x : K[X][X]}
    (hx : ArithmeticDeductionCondition a n x) (k : ℕ) : ArithmeticDeductionCondition a (k * n) (x ^ k) := by
  induction k with
  | zero => simpa using ArithmeticDeductionCondition.sizeLePow_6 (K := K) (a := a) 0 0
  | succ k ih => simpa [pow_succ, add_mul] using ih.mul hx

theorem existsMonicPrime {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime]
    [CharP K p] {a N : ℕ} {G b c : K[X][X]} {Δ : K[X]} (hA : OneLeTwoLeMonicAdjoinRootData p a N G b c Δ)
    (hp : 12 * a * N ^ 2 < p) {q qs cardLeIntermediateField R R' : K[X][X]}
    (h : ExplicitBoundsCondition_2 p G b c Δ q qs cardLeIntermediateField R R') (hR : ExplicitBoundsCurvesCondition p a N 0 R R') :
    ∃ q' inlConditionSubmodule_2 inlConditionSubmodule : K[X][X], ExplicitBoundsCondition_2 p G b c Δ q' inlConditionSubmodule_2 inlConditionSubmodule R R' ∧
      ArithmeticDeductionCondition a (explicitBoundsCurves_9 p a N : ℕ) q' ∧
      ArithmeticDeductionCondition a ((explicitBoundsCurves_9 p a N : ℤ) - (a + 1) * p) inlConditionSubmodule_2 ∧
      ArithmeticDeductionCondition a ((explicitBoundsCurves_9 p a N : ℤ) - 2 * p) inlConditionSubmodule := by
  obtain ⟨r1, r2⟩ := h
  obtain ⟨isLocalizationMk, hAdjoinRoot_10⟩ := hR
  have hG := hA.monic
  have hpp : p.Prime := Fact.out
  have ha1Impl := hA.one_le
  have hN2 := hA.two_le
  have hG1Impl : G ≠ 1 := by
    rintro rfl; have := hA.natDegree_eq; rw [natDegree_one] at this; omega
  have hEqImpl : (Δ ^ p).natDegree = p * (a * N * (N - 1)) := by
    rw [natDegree_pow, hA.hNatDegreeEqMul_2]
  have hAevalDistinct_2 : (Δ ^ p).natDegree ≠ 0 := by
    rw [hEqImpl]
    exact (Nat.mul_pos hpp.pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))).ne'
  have listHeightLog : Δ ^ p ≠ 0 := fun h => hAevalDistinct_2 (by rw [h, natDegree_zero])
  rw [← hEqImpl] at isLocalizationMk hAdjoinRoot_10
  have hp' : (12 : ℤ) * a * N ^ 2 < p := by exact_mod_cast hp
  have hOneBound_43 : (1 : ℤ) ≤ a := by exact_mod_cast ha1Impl
  have hPowEqPowLePowRight_8 : (2 : ℤ) ≤ N := by exact_mod_cast hN2
  have haN : (0 : ℤ) ≤ a * N := by positivity
  have key : (a : ℤ) * N < p := by
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ 12 * N by linarith) haN]
  have hMulIdentity_52 : (0 : ℤ) ≤ p * a * N := by positivity
  have hMulEqOneLeIffNeZero : (1 : ℤ) ≤ a * (N - 1) := by nlinarith
  have DetSubmoduleCondition : ArithmeticDeductionCondition a (a * N - a) (derivative G) := hA.adjoinRoot_6.sizeLePow_3
  have hSubmoduleIdentity_40 : ArithmeticDeductionCondition a (a * N - 1) (sumMonomial G) := hA.adjoinRoot_6.sumMonomial_3
  have primesPrime_2 : ∀ (n : ℤ) (x Y : K[X][X]), C (Δ ^ p) * x = Y → ArithmeticDeductionCondition a n Y →
      ArithmeticDeductionCondition a (n - (Δ ^ p).natDegree) x := fun n x Y hExpEqTransLe hY =>
    (ArithmeticDeductionCondition.submoduleIff_21 listHeightLog).1 (by rw [sub_add_cancel, hExpEqTransLe]; exact hY)
  have hmodImpl : ∀ {n : ℤ} {u : K[X][X]}, ArithmeticDeductionCondition a n u → ArithmeticDeductionCondition a n (u %ₘ G) := fun hu =>
    (ArithmeticDeductionCondition.submoduleInProof_227 hG hA.natDegree_eq hA.adjoinRoot_6 hu).1
  obtain ⟨m, ρ, hu, hρ⟩ := uEqCoeff ((b ^ p * qs) %ₘ G) (Δ ^ p)
  have hSubmoduleEqBy_10 : ArithmeticDeductionCondition a ((Δ ^ p).natDegree - 1 + a * ((N : ℤ) - 1)) ρ := by
    intro i hi
    have hui : ((b ^ p * qs) %ₘ G).coeff i ≠ 0 := by
      intro h; apply hi; rw [hρ, h, EuclideanDomain.zero_mod]
    have h1 : (ρ.coeff i).natDegree < (Δ ^ p).natDegree := by
      rw [hρ]; exact natDegree_mod_lt _ hAevalDistinct_2
    have h2 := le_natDegree_of_ne_zero hui
    have h3 := natDegree_modByMonic_lt (b ^ p * qs) hG hG1Impl
    rw [hA.natDegree_eq] at h3
    have h4 : ((ρ.coeff i).natDegree : ℤ) + 1 ≤ (Δ ^ p).natDegree := by exact_mod_cast h1
    have h5 : (i : ℤ) + 1 ≤ N := by exact_mod_cast (show i + 1 ≤ N by omega)
    nlinarith
  have hmkImpl : ∀ x : K[X][X], AdjoinRoot.mk G (x %ₘ G) = AdjoinRoot.mk G x := fun x =>
    AdjoinRoot.mk_eq_mk.2 ⟨-(x /ₘ G), by linear_combination modByMonic_add_div x G⟩
  have hD : AdjoinRoot.mk G (C Δ) ^ p =
      AdjoinRoot.mk G b ^ p * AdjoinRoot.mk G (derivative G) ^ p := by
    rw [AdjoinRoot.mk_eq_mk.2 hA.hGDvdDerivative, map_mul, mul_pow]
  have e1 := AdjoinRoot.mk_eq_zero.2 r1
  have e2 := AdjoinRoot.mk_eq_zero.2 r2
  have euImpl := congrArg (AdjoinRoot.mk G) hu
  simp only [map_sub, map_mul, map_pow, map_add, hmkImpl] at e1 e2 euImpl
  have hlt : ∀ x : K[X][X], (C (Δ ^ p) * (x %ₘ G)).degree < G.degree := fun x => by
    rw [degree_C_mul listHeightLog]; exact degree_modByMonic_lt _ hG
  have heq : ∀ x y : K[X][X], AdjoinRoot.mk G (C (Δ ^ p) * x - y) = 0 →
      C (Δ ^ p) * (x %ₘ G) = y %ₘ G := fun x y hxy => by
    refine sub_eq_zero.1 (eq_zero_of_dvd_of_degree_lt ?_
      ((degree_sub_le _ _).trans_lt (max_lt (hlt x) (degree_modByMonic_lt _ hG))))
    rw [← AdjoinRoot.mk_eq_zero]; simpa only [map_sub, map_mul, hmkImpl] using hxy
  have hq : C (Δ ^ p) * ((q - c * m) %ₘ G) = (R + c * ρ) %ₘ G := heq _ _ (by
    simp only [map_sub, map_mul, map_pow, map_add]
    linear_combination e1 + AdjoinRoot.mk G c * euImpl)
  have hs : C (Δ ^ p) * ((qs - derivative G ^ p * m) %ₘ G) = (derivative G ^ p * ρ) %ₘ G :=
    heq _ _ (by
      simp only [map_sub, map_mul, map_pow]
      linear_combination AdjoinRoot.mk G qs * hD + AdjoinRoot.mk G (derivative G) ^ p * euImpl)
  have ht : C (Δ ^ p) * ((cardLeIntermediateField - sumMonomial G ^ p * m) %ₘ G) = (R' + sumMonomial G ^ p * ρ) %ₘ G :=
    heq _ _ (by
      simp only [map_sub, map_mul, map_pow, map_add]
      linear_combination e2 + AdjoinRoot.mk G (sumMonomial G) ^ p * euImpl)
  refine ⟨(q - c * m) %ₘ G, (qs - derivative G ^ p * m) %ₘ G, (cardLeIntermediateField - sumMonomial G ^ p * m) %ₘ G,
    ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [← AdjoinRoot.mk_eq_zero]; simp only [map_sub, map_mul, map_pow, hmkImpl]
    linear_combination e1 - AdjoinRoot.mk G c * AdjoinRoot.mk G m * hD
  · rw [← AdjoinRoot.mk_eq_zero]; simp only [map_sub, map_mul, map_pow, hmkImpl]
    linear_combination e2 - AdjoinRoot.mk G (sumMonomial G) ^ p * AdjoinRoot.mk G m * hD
  · have hSubmoduleIdentity_30 : ArithmeticDeductionCondition a (p * a * N + ((Δ ^ p).natDegree - 1 + a * ((N : ℤ) - 1))) R :=
      isLocalizationMk.mono (by linarith)
    refine (primesPrime_2 _ _ _ hq (hmodImpl (hSubmoduleIdentity_30.add (hA.adjoinRoot_8.mul hSubmoduleEqBy_10)))).mono ?_
    unfold explicitBoundsCurves_9; push_cast; nlinarith
  · refine (primesPrime_2 _ _ _ hs (hmodImpl ((succPowSucc_12 DetSubmoduleCondition p).mul hSubmoduleEqBy_10))).mono ?_
    unfold explicitBoundsCurves_9; push_cast; nlinarith
  · have hSubmoduleIdentity_30 : ArithmeticDeductionCondition a (p * (a * N - 1) + ((Δ ^ p).natDegree - 1 + a * ((N : ℤ) - 1))) R' :=
      hAdjoinRoot_10.mono (by nlinarith)
    refine (primesPrime_2 _ _ _ ht (hmodImpl (hSubmoduleIdentity_30.add ((succPowSucc_12 hSubmoduleIdentity_40 p).mul hSubmoduleEqBy_10)))).mono ?_
    unfold explicitBoundsCurves_9; push_cast; nlinarith

end ExplicitBounds.CurvesImpl
