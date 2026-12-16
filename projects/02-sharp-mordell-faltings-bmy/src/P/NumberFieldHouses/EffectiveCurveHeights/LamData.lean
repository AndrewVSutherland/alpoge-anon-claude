import P.NumberFieldHouses.HomogeneousProjections.CoeffIsHomogeneousCondition

noncomputable section
namespace Arithmetic.D
open Polynomial

theorem addEqMul_73 {a N : ℕ} (hN : 1 ≤ N) : a * (N - 1) * (N - 1) + (a * N - a) = a * N * (N - 1) := by
  have haN : a ≤ a * N := Nat.le_mul_of_pos_right a hN
  zify [hN, haN]
  ring

theorem addIdentity_1105 {p a N : ℕ} (hN : 1 ≤ N) (hD : (a + 1) * p ≤ arithmeticInProof_3 p a N) :
    p + p * (a * (N - 1) * (N - 1)) + (arithmeticInProof_3 p a N - (a + 1) * p) + p * (a * N) =
      p * (a * N * (N - 1)) + arithmeticInProof_3 p a N := by
  zify [hN, hD]
  simp only [arithmeticInProof_3]
  push_cast
  ring

theorem addIdentity_990 {p a N : ℕ} (hN : 1 ≤ N) (haN : 1 ≤ a * N) (hD : (a + 1) * p ≤ arithmeticInProof_3 p a N)
    (h2 : 2 * p ≤ p * (a * N * (N - 1)) + arithmeticInProof_3 p a N) :
    p * (a * (N - 1) * (N - 1)) + (arithmeticInProof_3 p a N - (a + 1) * p) + p * (a * N - 1) =
      p * (a * N * (N - 1)) + arithmeticInProof_3 p a N - 2 * p := by
  zify [hN, haN, hD, h2]
  simp only [arithmeticInProof_3]
  push_cast
  ring

theorem lamData (h0 : MvPolynomialCondition_3)
    (hres : ∀ {F : Type} [Field F] {a N w : ℕ} {G H : (subringInProof_4 F)[X]}, SubfieldWittVectorCondition a N G →
      (∀ i, (H.coeff i).IsHomogeneous (w - a * i)) → (∀ i, w < a * i → H.coeff i = 0) →
      (finrankBound G H).IsHomogeneous (N * w)) : PrimeIsAlgClosedCondition_7 := by
  intro p _ K _ _ _ a N EvalBallCondition C0 b hL _ hA q qs cardLeIntermediateField R R' hunitInProof_4 hValuationIdentity_2 hq hqs hqt
  obtain ⟨α, β, lam, algebraMapInProof_152⟩ := hL.data
  have hform := algebraMapInProof_152.form
  have hHmonic_4 := hL.hom
  have hw1 := hL.w1Impl
  obtain ⟨ha1Impl, hN2, hmonic, hdegImpl, hwG, -, -, hHmonic_6, hwb, hHmonic_8, hwc, -, -, -⟩ := hA
  obtain ⟨hmul, haddImpl, hmono, hdt, hderImpl, hdivImpl, hCwImpl, -⟩ := h0 K a
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hN1 : 1 ≤ N := by omega
  have hMulEqOneLeIffNeZero : 1 ≤ a * N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hMulEqLeMulOfPosRight_3 : a ≤ a * N := Nat.le_mul_of_pos_right a (by omega)
  have hF1Impl : (a + 1) * p ≤ arithmeticInProof_3 p a N := by
    simp only [arithmeticInProof_3]
    nlinarith
  have hFibIdentity_2 : 2 * p ≤ arithmeticInProof_3 p a N := by
    simp only [arithmeticInProof_3]
    nlinarith
  have hPowBound_86 : a * N ≤ a * N * (N - 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hMap_2 := addIdentity_1105 hN1 hF1Impl
  have hPowEqMulLeMulOfNonnegLeft_5 : 2 * p ≤ p * (a * N * (N - 1)) + arithmeticInProof_3 p a N := by omega
  have hmapSpan := addIdentity_990 hN1 hMulEqOneLeIffNeZero hF1Impl hPowEqMulLeMulOfNonnegLeft_5
  have frameCondition_2 := addEqMul_73 (a := a) hN1
  simp only [rangeCast]
  unfold subringInProof_5 at hValuationIdentity_2
  generalize evalRingHomInProof_6 : EvalBallCondition.map (MvPolynomial.map (isReducedIdeal (p := p) (K := K))) = subgroupInProof_15 at *
  generalize hG : aevalNeZero subgroupInProof_15 = G at *
  generalize hc : mvPolynomialAeval_18 C0 = c at *
  generalize hΔ : mvPolynomialAeval_8 (finrankBound subgroupInProof_15 (derivative subgroupInProof_15)) = Δ at *
  generalize hD : arithmeticInProof_3 p a N = D at *
  generalize hδ : a * N * (N - 1) = δ at *
  generalize getDInProof_2 : a * (N - 1) * (N - 1) = evalIdentity at *
  generalize hk : k1Impl p N = k at *
  have hPowEqMulLeMulOfNonnegLeft_3 : a * N ≤ p * δ + D - 2 * p := by
    have : a * N ≤ p * δ := le_trans hPowBound_86 (Nat.le_mul_of_pos_left δ hp1)
    omega
  have hSubmoduleIdentity_71 : ∀ {n m : ℤ} {u : K[X][X]}, n = m → submoduleInProof_3 a n u → submoduleInProof_3 a m u := fun h hu => h ▸ hu
  have finsuppLeN : ∀ {n m : ℤ} {u : K[X][X]}, n ≤ m → submoduleInProof_3 a n u → submoduleInProof_3 a m u := fun h hu => hmono _ _ _ h hu
  have hSubmoduleIdentity_77 : ∀ {n m : ℕ} {u v : K[X][X]}, submoduleInProof_3 a n u → submoduleInProof_3 a m v → submoduleInProof_3 a ((n + m : ℕ) : ℤ) (u * v) :=
    fun hu hvImpl => hSubmoduleIdentity_71 (by push_cast; ring) (hmul _ _ _ _ hu hvImpl)
  have hSubmoduleIdentity_61 : ∀ {n : ℕ} {u v : K[X][X]}, submoduleInProof_3 a n u → submoduleInProof_3 a n v → submoduleInProof_3 a n (u - v) :=
    fun hu hvImpl => (haddImpl _ _ _ hu hvImpl).2
  have hSubmoduleEqBy_36 : submoduleInProof_3 a ((0 : ℕ) : ℤ) (1 : K[X][X]) := by
    intro i hi
    rcases eq_or_ne i 0 with rfl | h
    · simp
    · simp [Polynomial.coeff_one, h] at hi
  have hSubmoduleEqBy_28 : ∀ {n : ℕ} {u : K[X][X]} (m : ℕ), submoduleInProof_3 a n u → submoduleInProof_3 a ((m * n : ℕ) : ℤ) (u ^ m) := by
    intro n u m hu
    induction m with
    | zero => simpa using hSubmoduleEqBy_36
    | succ m ih => rw [pow_succ, Nat.succ_mul]; exact hSubmoduleIdentity_77 ih hu
  have hSubmoduleEqCastSub : submoduleInProof_3 a ((D - (a + 1) * p : ℕ) : ℤ) qs := hSubmoduleIdentity_71 (by push_cast [Nat.cast_sub hF1Impl]; ring) hqs
  have hSubmoduleEqCastSub_2 : submoduleInProof_3 a ((D - 2 * p : ℕ) : ℤ) cardLeIntermediateField := hSubmoduleIdentity_71 (by push_cast [Nat.cast_sub hFibIdentity_2]; ring) hqt
  have isIntegralAdjoin_72 : submoduleInProof_3 a (evalIdentity : ℕ) b := hSubmoduleIdentity_71 (by rw [← getDInProof_2]; push_cast [Nat.cast_sub hN1]; ring) hwb
  have cardInProof_126 : submoduleInProof_3 a ((p * (a * N) : ℕ) : ℤ) c := hSubmoduleIdentity_71 (by push_cast; ring) hwc
  have encodeInProof_9 : submoduleInProof_3 a ((a * N : ℕ) : ℤ) G := hSubmoduleIdentity_71 (by push_cast; ring) hwG
  have hCoeffLeN : submoduleInProof_3 a ((a * N - a : ℕ) : ℤ) (derivative G) :=
    hSubmoduleIdentity_71 (by push_cast [Nat.cast_sub hMulEqLeMulOfPosRight_3]; ring) (hderImpl _ _ encodeInProof_9)
  have hMatrixConditionIdentity_7 : submoduleInProof_3 a ((a * N - 1 : ℕ) : ℤ) (vandermondeGtDet G) :=
    hSubmoduleIdentity_71 (by push_cast [Nat.cast_sub hMulEqOneLeIffNeZero]; ring) (hdt _ _ encodeInProof_9)
  have hInlDistinct : Δ ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hHmonic_6
    omega
  have hNBound_11 : submoduleInProof_3 a (δ : ℕ) (C Δ) := by
    have h' := (hCwImpl ((0 : ℕ) : ℤ) Δ 1 hInlDistinct).2 hSubmoduleEqBy_36
    rw [mul_one, hHmonic_6] at h'
    exact hSubmoduleIdentity_71 (by simp) h'
  have hk0Impl : (0 : ℤ) ≤ k := Nat.cast_nonneg k
  have hD0 : (0 : ℤ) ≤ D := Nat.cast_nonneg D
  have commuteInProof_56 : submoduleInProof_3 a ((p * δ + D : ℕ) : ℤ) R := by
    refine finsuppLeN ?_ hValuationIdentity_2.1
    push_cast
    linarith
  have hSubmoduleEqBy_33 : submoduleInProof_3 a ((p * δ + D - 2 * p : ℕ) : ℤ) R' := by
    refine finsuppLeN ?_ hValuationIdentity_2.2
    push_cast [Nat.cast_sub hPowEqMulLeMulOfNonnegLeft_5]
    linarith
  obtain ⟨hb1, hHmonic_7⟩ := hHmonic_8
  have hSubmoduleEqBy_35 : submoduleInProof_3 a ((δ - a * N : ℕ) : ℤ) hb1 := by
    have hnum : submoduleInProof_3 a (δ : ℕ) (C Δ - b * derivative G) := hSubmoduleIdentity_61 hNBound_11 (hSubmoduleIdentity_71 (by rw [frameCondition_2]) (hSubmoduleIdentity_77 isIntegralAdjoin_72 hCoeffLeN))
    have h' := (hdivImpl N _ G _ hmonic hdegImpl hwG hnum).2
    rw [hHmonic_7, Polynomial.mul_divByMonic_cancel_left _ hmonic] at h'
    exact hSubmoduleIdentity_71 (by push_cast [Nat.cast_sub hPowBound_86]; ring) h'
  obtain ⟨h1, hh1Impl⟩ := hunitInProof_4.1
  have hSubmoduleEqBy_19 : submoduleInProof_3 a ((p * δ + D - a * N : ℕ) : ℤ) h1 := by
    have t1 : submoduleInProof_3 a ((p * δ + D : ℕ) : ℤ) (C (Δ ^ p) * q) := by
      rw [C_pow]
      exact hSubmoduleIdentity_77 (hSubmoduleEqBy_28 p hNBound_11) hq
    have t2 : submoduleInProof_3 a ((p * δ + D : ℕ) : ℤ) (b ^ p * c * qs) :=
      finsuppLeN (by rw [← hMap_2]; push_cast; linarith) (hSubmoduleIdentity_77 (hSubmoduleIdentity_77 (hSubmoduleEqBy_28 p isIntegralAdjoin_72) cardInProof_126) hSubmoduleEqCastSub)
    have h' := (hdivImpl N _ G _ hmonic hdegImpl hwG (hSubmoduleIdentity_61 (hSubmoduleIdentity_61 t1 t2) commuteInProof_56)).2
    rw [hh1Impl, Polynomial.mul_divByMonic_cancel_left _ hmonic] at h'
    exact hSubmoduleIdentity_71 (by push_cast [Nat.cast_sub (le_trans hPowEqMulLeMulOfNonnegLeft_3 (Nat.sub_le _ _))]; ring) h'
  obtain ⟨h2, hh2Impl⟩ := hunitInProof_4.2
  have hAddIdentity_15 : submoduleInProof_3 a ((p * δ + D - 2 * p - a * N : ℕ) : ℤ) h2 := by
    have t1 : submoduleInProof_3 a ((p * δ + D - 2 * p : ℕ) : ℤ) (C (Δ ^ p) * cardLeIntermediateField) := by
      rw [C_pow]
      exact hSubmoduleIdentity_71 (by congr 1; omega) (hSubmoduleIdentity_77 (hSubmoduleEqBy_28 p hNBound_11) hSubmoduleEqCastSub_2)
    have t2 : submoduleInProof_3 a ((p * δ + D - 2 * p : ℕ) : ℤ) (b ^ p * vandermondeGtDet G ^ p * qs) :=
      hSubmoduleIdentity_71 (by rw [← hmapSpan]; push_cast; ring) (hSubmoduleIdentity_77 (hSubmoduleIdentity_77 (hSubmoduleEqBy_28 p isIntegralAdjoin_72) (hSubmoduleEqBy_28 p hMatrixConditionIdentity_7)) hSubmoduleEqCastSub)
    have h' := (hdivImpl N _ G _ hmonic hdegImpl hwG (hSubmoduleIdentity_61 (hSubmoduleIdentity_61 t1 t2) hSubmoduleEqBy_33)).2
    rw [hh2Impl, Polynomial.mul_divByMonic_cancel_left _ hmonic] at h'
    exact hSubmoduleIdentity_71 (by push_cast [Nat.cast_sub hPowEqMulLeMulOfNonnegLeft_3]; ring) h'
  have hp0 : 0 < p := hp1
  have hCF : CoeffIsHomogeneousCondition_2 a (a * N) subgroupInProof_15 := by
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · rcases Nat.lt_or_ge N i with h | h
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hform.deg]; exact h)]
        exact MvPolynomial.isHomogeneous_zero _ _ _
      · rw [← Nat.mul_sub]
        exact hform.hom i h
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hform.deg]; exact Nat.lt_of_mul_lt_mul_left hi)
  have hHmonic := hCF.derivPowerSeries
  have hHmonic_2 := hCF.natDegreeBound
  have hFinrankBoundEqBy : (finrankBound subgroupInProof_15 (derivative subgroupInProof_15)).IsHomogeneous δ := by
    have h' := hres hform hHmonic.1 hHmonic.2
    rwa [show N * (a * N - a) = δ by rw [← hδ]; zify [hMulEqLeMulOfPosRight_3, hN1]; ring] at h'
  have hHmonic_5 := isWeightedHomogeneous_3 hCF
  have hW1Impl : (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittVector p K) (mvPolynomialInProof_175 EvalBallCondition)).coeff 1 =
      ∑ j, mvPolynomialInProof_77 K (MvPolynomial.pderiv j (mvPolynomialInProof_175 subgroupInProof_15) ^ p) * MvPolynomial.X (j, 1) + mvPolynomialInProof_77 K C0 := by
    rw [hw1, mvPolynomialIdentity_117, evalRingHomInProof_6]
  have ev : ∀ ξ : Fin 3 × Fin 2 → K, ξ (0, 0) ≠ 0 →
      MvPolynomial.eval ξ (mvPolynomialInProof_77 K (mvPolynomialInProof_175 subgroupInProof_15)) =
        ξ (0, 0) ^ (a * N) * aevalIdentity_25 G (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (mvPolynomialInProof_77 K (MvPolynomial.pderiv 1 (mvPolynomialInProof_175 subgroupInProof_15))) =
        ξ (0, 0) ^ (a * N - a) * aevalIdentity_25 (derivative G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (mvPolynomialInProof_77 K (MvPolynomial.pderiv 2 (mvPolynomialInProof_175 subgroupInProof_15))) =
        ξ (0, 0) ^ (a * N - 1) * aevalIdentity_25 (vandermondeGtDet G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (mvPolynomialInProof_77 K C0) =
        ξ (0, 0) ^ (p * (a * N)) * aevalIdentity_25 c (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (mvPolynomialInProof_77 K (MvPolynomial.rename ![(0 : Fin 3), 2] (finrankBound subgroupInProof_15 (derivative subgroupInProof_15)))) =
        ξ (0, 0) ^ δ * Δ.eval (ξ (2, 0) / ξ (0, 0)) := by
    intro ξ hx
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [mvPolynomialEqAevalIdentity_5 hCF ξ hx, hG]
    · rw [mvPolynomialEqDerivative, mvPolynomialEqAevalIdentity_5 hHmonic ξ hx, derivativeIdentity_3, hG]
    · rw [mvPolynomialIdentity_105, mvPolynomialEqAevalIdentity_5 hHmonic_2 ξ hx, polynomialCoeffMapEq, hG]
    · rw [mvPolynomialEqAevalIdentity_4 hHmonic_4 ξ hx, hc]
    · rw [mvPolynomialEqEval_19 hFinrankBoundEqBy ξ hx, hΔ]
  have hEqImpl : mvPolynomialInProof_77 K (MvPolynomial.rename ![(0 : Fin 3), 2] (finrankBound subgroupInProof_15 (derivative subgroupInProof_15))) -
      sumMvPolynomial_2 a evalIdentity b * mvPolynomialInProof_77 K (MvPolynomial.pderiv 1 (mvPolynomialInProof_175 subgroupInProof_15)) = mvPolynomialInProof_77 K (mvPolynomialInProof_175 subgroupInProof_15) * sumMvPolynomial_2 a (δ - a * N) hb1 := by
    apply fIdentity_21 ((0 : Fin 3), (0 : Fin 2))
    intro ξ hx
    obtain ⟨e0, eyImpl, -, -, hEvalEqAeval⟩ := ev ξ hx
    have haff := congrArg (fun u => aevalIdentity_25 u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) hHmonic_7
    simp only [aevalIdentityIdentity_64, aevalIdentityIdentity_89, aevalIdentityEqEval] at haff
    rw [map_sub, map_mul, map_mul, hEvalEqAeval, eyImpl, e0, mvPolynomialEqAevalIdentity isIntegralAdjoin_72 ξ hx, mvPolynomialEqAevalIdentity hSubmoduleEqBy_35 ξ hx]
    have k1Impl : ξ (0, 0) ^ evalIdentity * ξ (0, 0) ^ (a * N - a) = ξ (0, 0) ^ δ := by rw [← pow_add, frameCondition_2]
    have k2Impl : ξ (0, 0) ^ (a * N) * ξ (0, 0) ^ (δ - a * N) = ξ (0, 0) ^ δ := by
      rw [← pow_add, Nat.add_sub_cancel' hPowBound_86]
    linear_combination ξ (0, 0) ^ δ * haff -
      (aevalIdentity_25 b (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
        aevalIdentity_25 (derivative G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * k1Impl -
      (aevalIdentity_25 G (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
        aevalIdentity_25 hb1 (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * k2Impl
  have hB1 : mvPolynomialInProof_77 K (MvPolynomial.rename ![(0 : Fin 3), 2] (finrankBound subgroupInProof_15 (derivative subgroupInProof_15))) ^ p * sumMvPolynomial_2 a D q -
      MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ p * sumMvPolynomial_2 a evalIdentity b ^ p * sumMvPolynomial_2 a (D - (a + 1) * p) qs * mvPolynomialInProof_77 K C0 -
      sumMvPolynomial_2 a (p * δ + D) R = mvPolynomialInProof_77 K (mvPolynomialInProof_175 subgroupInProof_15) * sumMvPolynomial_2 a (p * δ + D - a * N) h1 := by
    apply fIdentity_21 ((0 : Fin 3), (0 : Fin 2))
    intro ξ hx
    obtain ⟨e0, -, -, eCImpl, hEvalEqAeval⟩ := ev ξ hx
    have haff := congrArg (fun u => aevalIdentity_25 u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) hh1Impl
    simp only [aevalIdentityIdentity_64, aevalIdentityIdentity_89, aevalIdentityIdentity_81, aevalIdentityEqEval, Polynomial.eval_pow] at haff
    simp only [map_sub, map_mul, map_pow, MvPolynomial.eval_X]
    rw [hEvalEqAeval, e0, eCImpl, mvPolynomialEqAevalIdentity hq ξ hx, mvPolynomialEqAevalIdentity isIntegralAdjoin_72 ξ hx, mvPolynomialEqAevalIdentity hSubmoduleEqCastSub ξ hx, mvPolynomialEqAevalIdentity commuteInProof_56 ξ hx,
      mvPolynomialEqAevalIdentity hSubmoduleEqBy_19 ξ hx]
    have k1Impl : (ξ (0, 0) ^ δ) ^ p * ξ (0, 0) ^ D = ξ (0, 0) ^ (p * δ + D) := by
      rw [← pow_mul, ← pow_add, mul_comm δ p]
    have k2Impl : ξ (0, 0) ^ p * (ξ (0, 0) ^ evalIdentity) ^ p * ξ (0, 0) ^ (D - (a + 1) * p) * ξ (0, 0) ^ (p * (a * N)) =
        ξ (0, 0) ^ (p * δ + D) := by
      rw [← hMap_2]
      ring
    have k3 : ξ (0, 0) ^ (a * N) * ξ (0, 0) ^ (p * δ + D - a * N) = ξ (0, 0) ^ (p * δ + D) := by
      rw [← pow_add]
      congr 1
      omega
    linear_combination ξ (0, 0) ^ (p * δ + D) * haff +
      ((Δ.eval (ξ (2, 0) / ξ (0, 0))) ^ p * aevalIdentity_25 q (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * k1Impl -
      (aevalIdentity_25 b (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ^ p *
        aevalIdentity_25 qs (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
        aevalIdentity_25 c (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * k2Impl -
      (aevalIdentity_25 G (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
        aevalIdentity_25 h1 (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * k3
  have hB2 : mvPolynomialInProof_77 K (MvPolynomial.rename ![(0 : Fin 3), 2] (finrankBound subgroupInProof_15 (derivative subgroupInProof_15))) ^ p * sumMvPolynomial_2 a (D - 2 * p) cardLeIntermediateField -
      sumMvPolynomial_2 a evalIdentity b ^ p * sumMvPolynomial_2 a (D - (a + 1) * p) qs * mvPolynomialInProof_77 K (MvPolynomial.pderiv 2 (mvPolynomialInProof_175 subgroupInProof_15)) ^ p -
      sumMvPolynomial_2 a (p * δ + D - 2 * p) R' = mvPolynomialInProof_77 K (mvPolynomialInProof_175 subgroupInProof_15) * sumMvPolynomial_2 a (p * δ + D - 2 * p - a * N) h2 := by
    apply fIdentity_21 ((0 : Fin 3), (0 : Fin 2))
    intro ξ hx
    obtain ⟨e0, -, ez, -, hEvalEqAeval⟩ := ev ξ hx
    have haff := congrArg (fun u => aevalIdentity_25 u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) hh2Impl
    simp only [aevalIdentityIdentity_64, aevalIdentityIdentity_89, aevalIdentityIdentity_81, aevalIdentityEqEval, Polynomial.eval_pow] at haff
    simp only [map_sub, map_mul, map_pow]
    rw [hEvalEqAeval, e0, ez, mvPolynomialEqAevalIdentity hSubmoduleEqCastSub_2 ξ hx, mvPolynomialEqAevalIdentity isIntegralAdjoin_72 ξ hx, mvPolynomialEqAevalIdentity hSubmoduleEqCastSub ξ hx, mvPolynomialEqAevalIdentity hSubmoduleEqBy_33 ξ hx,
      mvPolynomialEqAevalIdentity hAddIdentity_15 ξ hx]
    have k1Impl : (ξ (0, 0) ^ δ) ^ p * ξ (0, 0) ^ (D - 2 * p) = ξ (0, 0) ^ (p * δ + D - 2 * p) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      have := Nat.mul_comm δ p
      omega
    have k2Impl : (ξ (0, 0) ^ evalIdentity) ^ p * ξ (0, 0) ^ (D - (a + 1) * p) * (ξ (0, 0) ^ (a * N - 1)) ^ p =
        ξ (0, 0) ^ (p * δ + D - 2 * p) := by
      rw [← hmapSpan]
      ring
    have k3 : ξ (0, 0) ^ (a * N) * ξ (0, 0) ^ (p * δ + D - 2 * p - a * N) = ξ (0, 0) ^ (p * δ + D - 2 * p) := by
      rw [← pow_add]
      congr 1
      omega
    linear_combination ξ (0, 0) ^ (p * δ + D - 2 * p) * haff +
      ((Δ.eval (ξ (2, 0) / ξ (0, 0))) ^ p * aevalIdentity_25 cardLeIntermediateField (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * k1Impl -
      (aevalIdentity_25 b (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ^ p *
        aevalIdentity_25 qs (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
        aevalIdentity_25 (vandermondeGtDet G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ^ p) * k2Impl -
      (aevalIdentity_25 G (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
        aevalIdentity_25 h2 (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * k3
  have argumentInProof_42 : mvPolynomialInProof_77 K (MvPolynomial.rename ![(0 : Fin 3), 2] (finrankBound subgroupInProof_15 (derivative subgroupInProof_15))) ^ p = sumMvPolynomial_2 a evalIdentity b ^ p * mvPolynomialInProof_77 K (MvPolynomial.pderiv 1 (mvPolynomialInProof_175 subgroupInProof_15)) ^ p + mvPolynomialInProof_77 K (mvPolynomialInProof_175 subgroupInProof_15) ^ p * sumMvPolynomial_2 a (δ - a * N) hb1 ^ p := by
    rw [show mvPolynomialInProof_77 K (MvPolynomial.rename ![(0 : Fin 3), 2] (finrankBound subgroupInProof_15 (derivative subgroupInProof_15))) = sumMvPolynomial_2 a evalIdentity b * mvPolynomialInProof_77 K (MvPolynomial.pderiv 1 (mvPolynomialInProof_175 subgroupInProof_15)) + mvPolynomialInProof_77 K (mvPolynomialInProof_175 subgroupInProof_15) * sumMvPolynomial_2 a (δ - a * N) hb1 by linear_combination hEqImpl, add_pow_char, mul_pow, mul_pow]
  have modularGroup_2 : MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ p * (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittVector p K) (mvPolynomialInProof_175 EvalBallCondition)).coeff 1 - mvPolynomialInProof_77 K (MvPolynomial.pderiv 1 (mvPolynomialInProof_175 subgroupInProof_15)) ^ p * mvPolynomialRangeCast p a - mvPolynomialInProof_77 K (MvPolynomial.pderiv 2 (mvPolynomialInProof_175 subgroupInProof_15)) ^ p * LieCastCondition p - MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ p * mvPolynomialInProof_77 K C0 =
      ((a * N : ℕ) : MatrixDetCondition K) * MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) * mvPolynomialInProof_77 K (mvPolynomialInProof_175 subgroupInProof_15) ^ p := by
    rw [hW1Impl]
    exact mvPolynomialIdentity_47 C0 hHmonic_5
  have key : mvPolynomialInProof_77 K (MvPolynomial.rename ![(0 : Fin 3), 2] (finrankBound subgroupInProof_15 (derivative subgroupInProof_15))) ^ p * (sumMvPolynomial_2 a D q + sumMvPolynomial_2 a (D - (a + 1) * p) qs * mvPolynomialRangeCast p a + sumMvPolynomial_2 a (D - 2 * p) cardLeIntermediateField * LieCastCondition p) =
      sumMvPolynomial_2 a (p * δ + D) R + sumMvPolynomial_2 a (p * δ + D - 2 * p) R' * LieCastCondition p + mvPolynomialInProof_77 K (mvPolynomialInProof_175 subgroupInProof_15) * (sumMvPolynomial_2 a (p * δ + D - a * N) h1 + sumMvPolynomial_2 a (p * δ + D - 2 * p - a * N) h2 * LieCastCondition p) +
      mvPolynomialInProof_77 K (mvPolynomialInProof_175 subgroupInProof_15) ^ p * (sumMvPolynomial_2 a (δ - a * N) hb1 ^ p * sumMvPolynomial_2 a (D - (a + 1) * p) qs * mvPolynomialRangeCast p a - ((a * N : ℕ) : MatrixDetCondition K) * MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) * sumMvPolynomial_2 a evalIdentity b ^ p * sumMvPolynomial_2 a (D - (a + 1) * p) qs) +
      (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittVector p K) (mvPolynomialInProof_175 EvalBallCondition)).coeff 1 * (MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ p * sumMvPolynomial_2 a evalIdentity b ^ p * sumMvPolynomial_2 a (D - (a + 1) * p) qs) := by
    linear_combination hB1 + LieCastCondition p * hB2 + (sumMvPolynomial_2 a (D - (a + 1) * p) qs * mvPolynomialRangeCast p a) * argumentInProof_42 - (sumMvPolynomial_2 a evalIdentity b ^ p * sumMvPolynomial_2 a (D - (a + 1) * p) qs) * modularGroup_2
  refine ⟨?_, ?_, ?_⟩
  ·
    have wt : ∀ {φ : MatrixDetCondition K} {m n : ℕ}, m = n → φ.IsWeightedHomogeneous (mvPolynomialEval a p) m →
        φ.IsWeightedHomogeneous (mvPolynomialEval a p) n := fun h hφ => h ▸ hφ
    have hX : ∀ (v : Fin 3 × Fin 2) (n : ℕ),
        ((MvPolynomial.X v : MatrixDetCondition K) ^ n).IsWeightedHomogeneous (mvPolynomialEval a p) (n * mvPolynomialEval a p v) :=
      fun v n => (MvPolynomial.isWeightedHomogeneous_X K (mvPolynomialEval a p) v).pow n
    have arithmeticSubmoduleMatrix_87 : (MvPolynomial.C (a : K) : MatrixDetCondition K) = (a : MatrixDetCondition K) := map_natCast _ _
    have hS1 : (mvPolynomialRangeCast p a : MatrixDetCondition K).IsWeightedHomogeneous (mvPolynomialEval a p) (p + p * a) := by
      rw [mvPolynomialRangeCast, ← arithmeticSubmoduleMatrix_87, ← pow_one (MvPolynomial.X ((1 : Fin 3), (1 : Fin 2)) : MatrixDetCondition K),
        ← pow_one (MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) : MatrixDetCondition K)]
      exact (wt (by simp [mvPolynomialEval, submoduleExpSym]) ((hX (0, 0) p).mul (hX (1, 1) 1))).sub
        (wt (by simp [mvPolynomialEval, submoduleExpSym] <;> ring) (((MvPolynomial.isWeightedHomogeneous_C (mvPolynomialEval a p) (a : K)).mul
          (hX (1, 0) p)).mul (hX (0, 1) 1)))
    have coefficientNormInProof : (LieCastCondition p : MatrixDetCondition K).IsWeightedHomogeneous (mvPolynomialEval a p) (2 * p) := by
      rw [LieCastCondition, ← pow_one (MvPolynomial.X ((2 : Fin 3), (1 : Fin 2)) : MatrixDetCondition K),
        ← pow_one (MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) : MatrixDetCondition K)]
      exact (wt (by simp [mvPolynomialEval, submoduleExpSym] <;> ring) ((hX (0, 0) p).mul (hX (2, 1) 1))).sub
        (wt (by simp [mvPolynomialEval, submoduleExpSym] <;> ring) ((hX (2, 0) p).mul (hX (0, 1) 1)))
    have hap : (a + 1) * p = p + p * a := by ring
    have e2 := wt (n := D) (by omega) ((isWeightedHomogeneous_8 p hSubmoduleEqCastSub).mul hS1)
    have e3Impl := wt (n := D) (by omega) ((isWeightedHomogeneous_8 p hSubmoduleEqCastSub_2).mul coefficientNormInProof)
    exact ((isWeightedHomogeneous_8 p hq).add e2).add e3Impl
  ·
    obtain ⟨A1, hA1⟩ := mvPolynomialDivisibility hValuationIdentity_2.1 (D + k) (e := p * δ + D) (by push_cast; linarith)
    obtain ⟨A2, hA2⟩ := mvPolynomialDivisibility hValuationIdentity_2.2 (D + k) (e := p * δ + D - 2 * p) (by push_cast [Nat.cast_sub hPowEqMulLeMulOfNonnegLeft_5]; linarith)
    rw [key, hA1, hA2]
    have m0 : MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ (D + k) ∈ Ideal.span {MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ (D + k), mvPolynomialInProof_77 K (mvPolynomialInProof_175 subgroupInProof_15), (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittVector p K) (mvPolynomialInProof_175 EvalBallCondition)).coeff 1} := Ideal.subset_span (Set.mem_insert _ _)
    have hSubgroupMemIdeal : mvPolynomialInProof_77 K (mvPolynomialInProof_175 subgroupInProof_15) ∈ Ideal.span {MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ (D + k), mvPolynomialInProof_77 K (mvPolynomialInProof_175 subgroupInProof_15), (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittVector p K) (mvPolynomialInProof_175 EvalBallCondition)).coeff 1} :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have hMvPolynomialMemIdeal : (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittVector p K) (mvPolynomialInProof_175 EvalBallCondition)).coeff 1 ∈ Ideal.span {MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ (D + k), mvPolynomialInProof_77 K (mvPolynomialInProof_175 subgroupInProof_15), (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittVector p K) (mvPolynomialInProof_175 EvalBallCondition)).coeff 1} :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    exact add_mem (add_mem (add_mem (add_mem (Ideal.mul_mem_right _ _ m0)
      (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ m0))) (Ideal.mul_mem_right _ _ hSubgroupMemIdeal))
      (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hSubgroupMemIdeal p hp0))) (Ideal.mul_mem_right _ _ hMvPolynomialMemIdeal)
  ·
    intro ξ hmonicInProof_2 hmonicInProof_3 hx _ hCardLeR hQ
    have hk' := congrArg (MvPolynomial.eval ξ) key
    simp only [map_add, map_mul, map_sub, map_pow, hQ, hmonicInProof_2, hmonicInProof_3, mul_zero, zero_mul, add_zero,
      zero_pow hp0.ne'] at hk'
    rw [mvPolynomialEqAevalIdentity commuteInProof_56 ξ hx, mvPolynomialEqAevalIdentity hSubmoduleEqBy_33 ξ hx] at hk'
    apply hCardLeR
    have hClosedBallMembership : ξ (0, 0) ^ (p * δ + D - 2 * p) ≠ 0 := pow_ne_zero _ hx
    have hX2 : ξ (0, 0) ^ (2 * p) ≠ 0 := pow_ne_zero _ hx
    have k4 : ξ (0, 0) ^ (p * δ + D) = ξ (0, 0) ^ (p * δ + D - 2 * p) * ξ (0, 0) ^ (2 * p) := by
      rw [← pow_add]
      congr 1
      omega
    rw [k4] at hk'
    have h5 : ξ (0, 0) ^ (p * δ + D - 2 * p) * (ξ (0, 0) ^ (2 * p) * aevalIdentity_25 R (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) +
        aevalIdentity_25 R' (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) * MvPolynomial.eval ξ (LieCastCondition p)) = 0 := by
      linear_combination -hk'
    have h6Impl := (mul_eq_zero.mp h5).resolve_left hClosedBallMembership
    field_simp
    linear_combination h6Impl

end Arithmetic.D
