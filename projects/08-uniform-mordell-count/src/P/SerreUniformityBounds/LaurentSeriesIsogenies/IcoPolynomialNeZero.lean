module

public import P.SerreUniformityBounds.LaurentSeriesIsogenies.CorollariesCondition3
public import P.SerreUniformityBounds.LaurentSeriesIsogenies.PowIdentity

@[expose] public section

namespace Corollaries

open scoped PowerSeries Polynomial

variable {K : Type} [Field K]

private noncomputable def derivationMvPolynomial_5 (K : Type) [Field K] (P : K⟦X⟧[X]) : K⟦X⟧[X] :=
  PolynomialModule.equivPolynomialSelf ((PowerSeries.derivative (R := K)).mapCoeffs P)

private theorem coeffEqPowerSeries (P : K⟦X⟧[X]) (n : ℕ) :
    (derivationMvPolynomial_5 K P).coeff n = PowerSeries.derivative (R := K) (P.coeff n) :=
  rfl

private theorem addIdentity_732 (P Q : K⟦X⟧[X]) :
    derivationMvPolynomial_5 K (P + Q) = derivationMvPolynomial_5 K P + derivationMvPolynomial_5 K Q := by
  ext n
  simp only [Polynomial.coeff_add, coeffEqPowerSeries, map_add]

private theorem subIdentity_243 (P Q : K⟦X⟧[X]) :
    derivationMvPolynomial_5 K (P - Q) = derivationMvPolynomial_5 K P - derivationMvPolynomial_5 K Q := by
  ext n
  simp only [Polynomial.coeff_sub, coeffEqPowerSeries, map_sub]

private theorem mulEqAdd_112 (P Q : K⟦X⟧[X]) :
    derivationMvPolynomial_5 K (P * Q) = P * derivationMvPolynomial_5 K Q + Q * derivationMvPolynomial_5 K P := by
  simp only [derivationMvPolynomial_5, Derivation.leibniz, map_add, LinearEquiv.map_smul, smul_eq_mul]

private theorem polynomialIdentity_68 (a : K⟦X⟧) :
    derivationMvPolynomial_5 K (Polynomial.C a) = Polynomial.C (PowerSeries.derivative (R := K) a) := by
  ext n
  rw [coeffEqPowerSeries, Polynomial.coeff_C, Polynomial.coeff_C]
  split_ifs <;> simp

private theorem mvPolynomialEqZero_55 : derivationMvPolynomial_5 K (Polynomial.X : K⟦X⟧[X]) = 0 := by
  ext n
  rw [coeffEqPowerSeries, Polynomial.coeff_X]
  split_ifs <;> simp

private theorem polynomialIdentity_121 (P : K⟦X⟧[X]) :
    derivationMvPolynomial_5 K (Polynomial.derivative P) =
      Polynomial.derivative (derivationMvPolynomial_5 K P) := by
  ext n
  rw [coeffEqPowerSeries, Polynomial.coeff_derivative, Polynomial.coeff_derivative,
    coeffEqPowerSeries]
  have h : ((n : K⟦X⟧) + 1) = ((n + 1 : ℕ) : K⟦X⟧) := by push_cast; ring
  rw [h, Derivation.leibniz, Derivation.map_natCast, smul_zero, zero_add, smul_eq_mul, mul_comm]

private noncomputable def ratFuncLaurentSeries (K : Type) [Field K] :
    K⟦X⟧[X] →+* RatFunc (LaurentSeries K) :=
  (algebraMap (LaurentSeries K)[X] (RatFunc (LaurentSeries K))).comp
    (Polynomial.mapRingHom (HahnSeries.ofPowerSeries ℤ K))

private theorem injectiveInProof_123 : Function.Injective (ratFuncLaurentSeries K) :=
  (IsFractionRing.injective (LaurentSeries K)[X] (RatFunc (LaurentSeries K))).comp
    (Polynomial.map_injective _ HahnSeries.ofPowerSeries_injective)

private theorem valueNeZero_446 {P : K⟦X⟧[X]} (hP : P ≠ 0) : ratFuncLaurentSeries K P ≠ 0 := by
  rw [Ne, ← map_zero (ratFuncLaurentSeries K)]
  exact fun h => hP (injectiveInProof_123 h)

private theorem polynomialEqRatFunc : ratFuncLaurentSeries K Polynomial.X = RatFunc.X := by
  simp [ratFuncLaurentSeries, RatFunc.algebraMap_X]

private theorem polynomialEqRatFunc_2 (a : K⟦X⟧) :
    ratFuncLaurentSeries K (Polynomial.C a) = RatFunc.C (HahnSeries.ofPowerSeries ℤ K a) := by
  simp [ratFuncLaurentSeries, RatFunc.algebraMap_C]

private theorem polynomialIdentity_118 (n q : K⟦X⟧[X]) (hq : q ≠ 0) :
    ratFunc_22 (ratFuncLaurentSeries K n / ratFuncLaurentSeries K q) =
      ratFuncLaurentSeries K (Polynomial.derivative n * q - n * Polynomial.derivative q) /
        ratFuncLaurentSeries K q ^ 2 := by
  have hq' : q.map (HahnSeries.ofPowerSeries ℤ K) ≠ 0 :=
    (Polynomial.map_ne_zero_iff HahnSeries.ofPowerSeries_injective).mpr hq
  have h := algebraMapIdentity_209 (n.map (HahnSeries.ofPowerSeries ℤ K))
    (q.map (HahnSeries.ofPowerSeries ℤ K)) hq'
  simp only [Polynomial.derivative_map] at h
  simp only [ratFuncLaurentSeries, RingHom.comp_apply, Polynomial.coe_mapRingHom, map_sub, map_mul]
  exact h

private theorem sumEqErase {F : Type} [Field F] (s : Finset ℕ) (u v : ℕ → F)
    (hvImpl : ∀ k ∈ s, v k ≠ 0) :
    ∑ k ∈ s, u k / v k = (∑ k ∈ s, u k * ∏ j ∈ s.erase k, v j) / ∏ k ∈ s, v k := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hP : ∏ j ∈ s.erase k, v j ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj => hvImpl j (Finset.mem_of_mem_erase hj)
  rw [← Finset.mul_prod_erase s v hk, mul_div_mul_right _ _ hP]

private noncomputable def icoPolynomial_2 (p : ℕ) (x : ℕ → K⟦X⟧) : K⟦X⟧[X] :=
  ∏ k ∈ Finset.Ico 1 p, (Polynomial.X - Polynomial.C (x k)) ^ 2

private noncomputable def icoPolynomial (A B : K⟦X⟧) (p : ℕ) (x : ℕ → K⟦X⟧) : K⟦X⟧[X] :=
  ∑ k ∈ Finset.Ico 1 p,
    (Polynomial.C (3 * x k ^ 2 + A) * (Polynomial.X - Polynomial.C (x k)) +
        Polynomial.C (2 * (x k ^ 3 + A * x k + B))) *
      ∏ j ∈ (Finset.Ico 1 p).erase k, (Polynomial.X - Polynomial.C (x j)) ^ 2

private theorem polynomialEqHahnSeries_2 (A B : K⟦X⟧) (p : ℕ) (x : ℕ → K⟦X⟧) :
    ratFuncLaurentSeries K (Polynomial.X * icoPolynomial_2 p x + icoPolynomial A B p x) /
        ratFuncLaurentSeries K (icoPolynomial_2 p x) =
      ratFunc_29 (HahnSeries.ofPowerSeries ℤ K A) (HahnSeries.ofPowerSeries ℤ K B) p
        (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) := by
  have he : ∀ k, ratFuncLaurentSeries K (Polynomial.X - Polynomial.C (x k)) =
      RatFunc.X - RatFunc.C (HahnSeries.ofPowerSeries ℤ K (x k)) := by
    intro k
    rw [map_sub, polynomialEqRatFunc, polynomialEqRatFunc_2]
  have hNeInProof : ∀ k, RatFunc.X - RatFunc.C (HahnSeries.ofPowerSeries ℤ K (x k)) ≠ 0 := by
    intro k
    rw [← he]
    exact valueNeZero_446 (Polynomial.X_sub_C_ne_zero _)
  have hQ : ratFuncLaurentSeries K (icoPolynomial_2 p x) ≠ 0 := by
    rw [icoPolynomial_2, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => by rw [map_pow, he]; exact pow_ne_zero 2 (hNeInProof k)
  unfold ratFunc_29
  rw [map_add, add_div, map_mul, mul_div_assoc, div_self hQ, mul_one, polynomialEqRatFunc]
  congr 1
  have htermImpl : ∀ k ∈ Finset.Ico 1 p,
      RatFunc.C (3 * HahnSeries.ofPowerSeries ℤ K (x k) ^ 2 + HahnSeries.ofPowerSeries ℤ K A) /
          (RatFunc.X - RatFunc.C (HahnSeries.ofPowerSeries ℤ K (x k))) +
        2 * RatFunc.C (HahnSeries.ofPowerSeries ℤ K (x k) ^ 3 +
            HahnSeries.ofPowerSeries ℤ K A * HahnSeries.ofPowerSeries ℤ K (x k) +
              HahnSeries.ofPowerSeries ℤ K B) /
          (RatFunc.X - RatFunc.C (HahnSeries.ofPowerSeries ℤ K (x k))) ^ 2 =
      ratFuncLaurentSeries K (Polynomial.C (3 * x k ^ 2 + A) * (Polynomial.X - Polynomial.C (x k)) +
          Polynomial.C (2 * (x k ^ 3 + A * x k + B))) /
        ratFuncLaurentSeries K ((Polynomial.X - Polynomial.C (x k)) ^ 2) := by
    intro k _
    have h1 := hNeInProof k
    simp only [map_add, map_mul, map_pow, map_sub, polynomialEqRatFunc_2, polynomialEqRatFunc, map_ofNat] at h1 ⊢
    field_simp
  rw [Finset.sum_congr rfl htermImpl, sumEqErase _ _ _ fun k _ => valueNeZero_446
    (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero _)), icoPolynomial, icoPolynomial_2, map_sum, map_prod]
  simp only [map_mul, map_prod]

private theorem icoPolynomialMonic (p : ℕ) (x : ℕ → K⟦X⟧) : (icoPolynomial_2 p x).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun k _ => (Polynomial.monic_X_sub_C (x k)).pow 2

private theorem polynomialEqCard (s : Finset ℕ) (x : ℕ → K⟦X⟧) :
    (∏ j ∈ s, (Polynomial.X - Polynomial.C (x j)) ^ 2).natDegree = 2 * s.card := by
  rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ => (Polynomial.monic_X_sub_C (x k)).pow 2]
  simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, Finset.sum_const,
    smul_eq_mul]
  ring

private theorem icoPolynomialLeIco (A B : K⟦X⟧) (p : ℕ) (x : ℕ → K⟦X⟧) :
    (icoPolynomial A B p x).natDegree ≤ 2 * (Finset.Ico 1 p).card - 1 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  have hc := Finset.card_erase_of_mem hk
  have hpos : 0 < (Finset.Ico 1 p).card := Finset.card_pos.mpr ⟨k, hk⟩
  have h1 : (Polynomial.C (3 * x k ^ 2 + A) * (Polynomial.X - Polynomial.C (x k)) +
      Polynomial.C (2 * (x k ^ 3 + A * x k + B))).natDegree ≤ 1 := by
    compute_degree
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [polynomialEqCard, hc]
  omega

private theorem polynomialNeZero_13 (A B : K⟦X⟧) (p : ℕ) (x : ℕ → K⟦X⟧) :
    Polynomial.derivative (Polynomial.X * icoPolynomial_2 p x + icoPolynomial A B p x) *
        icoPolynomial_2 p x -
      (Polynomial.X * icoPolynomial_2 p x + icoPolynomial A B p x) *
        Polynomial.derivative (icoPolynomial_2 p x) ≠ 0 := by
  have hmonImpl : (icoPolynomial_2 p x).Monic := icoPolynomialMonic p x
  have hdegImpl : (icoPolynomial_2 p x).natDegree = 2 * (Finset.Ico 1 p).card :=
    polynomialEqCard _ x
  have htail := icoPolynomialLeIco A B p x
  set Q := icoPolynomial_2 p x with hQ
  set M := icoPolynomial A B p x with hM
  have hW : Polynomial.derivative (Polynomial.X * Q + M) * Q -
        (Polynomial.X * Q + M) * Polynomial.derivative Q =
      Q ^ 2 + (Polynomial.derivative M * Q - M * Polynomial.derivative Q) := by
    simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_X]
    ring
  rw [hW]
  intro h0
  have h1 : (Q ^ 2).coeff (2 * Q.natDegree) = 1 := by
    have h := (hmonImpl.pow 2).coeff_natDegree
    rwa [hmonImpl.natDegree_pow 2] at h
  have h2 : (Polynomial.derivative M * Q - M * Polynomial.derivative Q).coeff
      (2 * Q.natDegree) = 0 := by
    rcases Nat.eq_zero_or_pos (Finset.Ico 1 p).card with hs | hs
    · have hM0Impl : M = 0 := by
        rw [hM, icoPolynomial, Finset.card_eq_zero.mp hs, Finset.sum_empty]
      simp [hM0Impl]
    · apply Polynomial.coeff_eq_zero_of_natDegree_lt
      refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · refine Polynomial.natDegree_mul_le.trans_lt ?_
        have := Polynomial.natDegree_derivative_le M
        omega
      · refine Polynomial.natDegree_mul_le.trans_lt ?_
        have := Polynomial.natDegree_derivative_le Q
        omega
  have hc := congrArg (fun P => Polynomial.coeff P (2 * Q.natDegree)) h0
  simp only [Polynomial.coeff_add, h1, h2, add_zero, Polynomial.coeff_zero] at hc
  exact one_ne_zero hc

private theorem polynomialPowerSeries (A B BallSigCondition CardBallCondition : K⟦X⟧) (N Q f W M : K⟦X⟧[X])
    (hf : f = Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B)
    (hWEqPolynomial : W = Polynomial.derivative N * Q - N * Polynomial.derivative Q)
    (hMdImpl : M = derivationMvPolynomial_5 K N * Q - N * derivationMvPolynomial_5 K Q) (hW : W ≠ 0)
    (hP : f * W ^ 2 = Q * (N ^ 3 + Polynomial.C BallSigCondition * N * Q ^ 2 + Polynomial.C CardBallCondition * Q ^ 3)) :
    Q * (Polynomial.C (PowerSeries.derivative (R := K) BallSigCondition) * N * Q ^ 2 +
        Polynomial.C (PowerSeries.derivative (R := K) CardBallCondition) * Q ^ 3) =
      (Polynomial.C (PowerSeries.derivative (R := K) A) * Polynomial.X +
          Polynomial.C (PowerSeries.derivative (R := K) B)) * W ^ 2 +
        2 * f * W * Polynomial.derivative M - Polynomial.derivative f * W * M -
          2 * f * Polynomial.derivative W * M := by
  have h1 := congrArg (derivationMvPolynomial_5 K) hP
  have h2 := congrArg Polynomial.derivative hP
  subst hf hWEqPolynomial hMdImpl
  apply mul_left_cancel₀ hW
  simp only [pow_two, pow_three, addIdentity_732, subIdentity_243, mulEqAdd_112,
    polynomialIdentity_68, mvPolynomialEqZero_55, polynomialIdentity_121, Polynomial.derivative_add,
    Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_X,
    Polynomial.derivative_C] at h1 h2 ⊢
  linear_combination
    (-(Polynomial.derivative N * Q - N * Polynomial.derivative Q)) * h1 +
      4 * (Polynomial.derivative N * derivationMvPolynomial_5 K Q -
        derivationMvPolynomial_5 K N * Polynomial.derivative Q) * hP +
      (derivationMvPolynomial_5 K N * Q - N * derivationMvPolynomial_5 K Q) * h2

theorem icoPolynomialNeZero : CharZeroHahnSeriesCondition := by
  intro K _ _ A B p x H
  have hI := polynomialEqHahnSeries_2 A B p x
  have hAevalGtElim : icoPolynomial_2 p x ≠ 0 := (icoPolynomialMonic p x).ne_zero
  have hPolynomialGtAlgebraMap := polynomialNeZero_13 A B p x
  have frameInProof_4 : HahnSeries.ofPowerSeries ℤ K (icoInProof_4 A p x) =
      icoInProof_4 (HahnSeries.ofPowerSeries ℤ K A) p (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) := by
    simp only [icoInProof_4, map_sub, map_mul, map_sum, map_add, map_pow, map_ofNat]
  have hPowLeA_2 : HahnSeries.ofPowerSeries ℤ K (icoInProof_3 A B p x) =
      icoInProof_3 (HahnSeries.ofPowerSeries ℤ K A) (HahnSeries.ofPowerSeries ℤ K B) p
        (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) := by
    simp only [icoInProof_3, map_sub, map_mul, map_sum, map_add, map_pow, map_ofNat]
  set Q := icoPolynomial_2 p x
  set N := Polynomial.X * Q + icoPolynomial A B p x
  set W := Polynomial.derivative N * Q - N * Polynomial.derivative Q with hWEqPolynomial
  set f : K⟦X⟧[X] := Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B with hf
  set M := derivationMvPolynomial_5 K N * Q - N * derivationMvPolynomial_5 K Q with hMdImpl
  set BallSigCondition := icoInProof_4 A p x
  set CardBallCondition := icoInProof_3 A B p x
  have rEqZero : f ≠ 0 := by
    intro h
    have h3 : f.coeff 3 = 1 := by
      rw [hf]
      simp
    rw [h, Polynomial.coeff_zero] at h3
    exact zero_ne_one h3
  have hPolynomialIdentity_6 : ratFuncLaurentSeries K f =
      ratFunc_24 (HahnSeries.ofPowerSeries ℤ K A) (HahnSeries.ofPowerSeries ℤ K B) := by
    simp [hf, ratFunc_24, polynomialEqRatFunc, polynomialEqRatFunc_2]
  have hderImpl : ratFunc_22 (ratFuncLaurentSeries K N / ratFuncLaurentSeries K Q) =
      ratFuncLaurentSeries K W / ratFuncLaurentSeries K Q ^ 2 := polynomialIdentity_118 N Q hAevalGtElim
  have hq := valueNeZero_446 hAevalGtElim
  have hw := valueNeZero_446 hPolynomialGtAlgebraMap
  have hfq := valueNeZero_446 rEqZero
  unfold RatFuncRatFuncCondition at H
  rw [← hI, ← frameInProof_4, ← hPowLeA_2, ← hPolynomialIdentity_6, hderImpl, ← polynomialEqRatFunc_2, ← polynomialEqRatFunc_2] at H
  have hP : f * W ^ 2 = Q * (N ^ 3 + Polynomial.C BallSigCondition * N * Q ^ 2 + Polynomial.C CardBallCondition * Q ^ 3) := by
    apply injectiveInProof_123
    field_simp at H
    simp only [map_mul, map_add, map_pow]
    linear_combination H
  have hT := congrArg (ratFuncLaurentSeries K) (polynomialPowerSeries A B BallSigCondition CardBallCondition N Q f W M hf hWEqPolynomial hMdImpl hPolynomialGtAlgebraMap hP)
  refine ⟨ratFuncLaurentSeries K M / ratFuncLaurentSeries K (f * W), ?_⟩
  have hPi := congrArg (ratFuncLaurentSeries K) hP
  have hd : Polynomial.derivative f = 3 * Polynomial.X ^ 2 + Polynomial.C A := by
    rw [hf, Polynomial.derivative_add, Polynomial.derivative_add, Polynomial.derivative_X_pow,
      Polynomial.derivative_C_mul_X, Polynomial.derivative_C, add_zero]
    simp only [Nat.cast_ofNat, Nat.reduceSub, map_ofNat]
  have hf' : ratFuncLaurentSeries K (Polynomial.derivative f) =
      3 * RatFunc.X ^ 2 + RatFunc.C (HahnSeries.ofPowerSeries ℤ K A) := by
    rw [hd]
    simp only [map_add, map_mul, map_pow, map_ofNat, polynomialEqRatFunc, polynomialEqRatFunc_2]
  have h2 : (2 : RatFunc (LaurentSeries K)) ≠ 0 := by
    have h2' : (2 : K⟦X⟧[X]) ≠ 0 := by
      intro h
      have h0 : ((2 : ℕ) : K⟦X⟧[X]) = 0 := by exact_mod_cast h
      have h' := congrArg (fun P : K⟦X⟧[X] => PowerSeries.constantCoeff (R := K) (P.coeff 0)) h0
      simp only [Polynomial.natCast_coeff_zero, map_natCast, Polynomial.coeff_zero, map_zero] at h'
      exact two_ne_zero (by exact_mod_cast h' : (2 : K) = 0)
    rw [← map_ofNat (ratFuncLaurentSeries K) 2]
    exact valueNeZero_446 h2'
  rw [← hI]
  unfold ratFunc_33
  rw [← hPolynomialIdentity_6, polynomialIdentity_118 M (f * W) (mul_ne_zero rEqZero hPolynomialGtAlgebraMap), ← hf']
  simp only [← polynomialEqRatFunc_2, ← polynomialEqRatFunc]
  simp only [map_mul, map_add, map_sub, map_pow, map_ofNat] at hT
  simp only [map_mul, map_add, map_pow] at hPi
  simp only [Polynomial.derivative_mul, map_mul, map_add, map_sub]
  have hg : (ratFuncLaurentSeries K N / ratFuncLaurentSeries K Q) ^ 3 +
      ratFuncLaurentSeries K (Polynomial.C BallSigCondition) * (ratFuncLaurentSeries K N / ratFuncLaurentSeries K Q) +
        ratFuncLaurentSeries K (Polynomial.C CardBallCondition) =
      ratFuncLaurentSeries K f * ratFuncLaurentSeries K W ^ 2 / ratFuncLaurentSeries K Q ^ 4 := by
    rw [eq_div_iff (pow_ne_zero 4 hq)]
    field_simp
    linear_combination (-1 : RatFunc (LaurentSeries K)) * hPi
  rw [hg]
  field_simp
  linear_combination hT

end Corollaries
