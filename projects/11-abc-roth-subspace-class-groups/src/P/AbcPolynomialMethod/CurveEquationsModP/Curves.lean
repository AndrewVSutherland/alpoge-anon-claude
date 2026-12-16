import P.AbcPolynomialMethod.CurveEquationsModP.CoeffIsHomogeneousCondition
import P.AbcPolynomialMethod.CurveEquationsModP.IsWeightedHomogeneousZeroPowerBasis
import P.AbcPolynomialMethod.CurveEquationsModP.ArithmeticDeductionConditionMul

noncomputable section

namespace ExplicitBounds.CurvesImpl

open NumberField Polynomial Module ArithmeticProofFramework Arithmetic Arithmetic.D ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

private theorem addEqMul_57 {a N : ℕ} (hN : 1 ≤ N) :
    a * (N - 1) * (N - 1) + (a * N - a) = a * N * (N - 1) := by
  have haN : a ≤ a * N := Nat.le_mul_of_pos_right a hN
  zify [hN, haN]
  ring

private theorem addIdentity_1147 {p a N : ℕ} (hN : 1 ≤ N) (hD : (a + 1) * p ≤
    explicitBoundsCurves_9 p a N) :
    p + p * (a * (N - 1) * (N - 1)) + (explicitBoundsCurves_9 p a N - (a + 1) * p) + p * (a * N) =
      p * (a * N * (N - 1)) + explicitBoundsCurves_9 p a N := by
  zify [hN, hD]
  simp only [explicitBoundsCurves_9]
  push_cast
  ring

private theorem addIdentity_988 {p a N : ℕ} (hN : 1 ≤ N) (haN : 1 ≤ a * N)
    (hD : (a + 1) * p ≤ explicitBoundsCurves_9 p a N) (h2 : 2 * p ≤ p * (a * N * (N - 1)) +
        explicitBoundsCurves_9 p a N) :
    p * (a * (N - 1) * (N - 1)) + (explicitBoundsCurves_9 p a N - (a + 1) * p) + p * (a * N - 1) =
      p * (a * N * (N - 1)) + explicitBoundsCurves_9 p a N - 2 * p := by
  zify [hN, haN, hD, h2]
  simp only [explicitBoundsCurves_9]
  push_cast
  ring

theorem curvesInProof_3 : CurvesImpl.PrimeIsAlgClosedCondition_7 := by
  intro p _ K _ _ _ a N EvalBallCondition C0 b hL _ hA q qs cardLeIntermediateField R R' hunitInProof_4 hValuationIdentity_2 hq hqs hqt
  obtain ⟨α, β, lam, algebraMapInProof_152⟩ := hL.lamArithmetic
  have hform := algebraMapInProof_152.wittVector_56
  obtain ⟨ha1Impl, hN2, hmonic, hdegImpl, hwG, -, -, hHmonic_6, hwb, hHmonic_8, hwc, -, -, -⟩ := hA
  obtain ⟨hmul, haddImpl, hmono, hdt, hderImpl, hdivImpl, hCwImpl, -⟩ := CurvesImpl.submoduleMono_3 K a
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hN1 : 1 ≤ N := by omega
  have hMulEqOneLeIffNeZero : 1 ≤ a * N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hMulEqLeMulOfPosRight_3 : a ≤ a * N := Nat.le_mul_of_pos_right a (by omega)
  have hF1Impl : (a + 1) * p ≤ explicitBoundsCurves_9 p a N :=
      by simp only [explicitBoundsCurves_9]; nlinarith
  have hFibIdentity_2 : 2 * p ≤ explicitBoundsCurves_9 p a N := by simp only [explicitBoundsCurves_9]; nlinarith
  have hPowBound_86 : a * N ≤ a * N * (N - 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hMap_2 := addIdentity_1147 hN1 hF1Impl
  have hPowEqMulLeMulOfNonnegLeft_5 : 2 * p ≤ p * (a * N * (N - 1)) + explicitBoundsCurves_9 p a N := by omega
  have hmapSpan := addIdentity_988 hN1 hMulEqOneLeIffNeZero hF1Impl hPowEqMulLeMulOfNonnegLeft_5
  have frameCondition_2 := addEqMul_57 (a := a) hN1
  simp only [mvPolynomialInProof_564]
  unfold ExplicitBoundsCurvesCondition at hValuationIdentity_2
  generalize evalRingHomInProof_6 : EvalBallCondition.map (MvPolynomial.map (wittVector_23 (p := p) (K := K))) = subgroupInProof_15 at *
  generalize hG : CurvesImpl.mvPolynomialPolynomial_5 subgroupInProof_15 = G at *
  generalize hc : mvPolynomialAeval_15 C0 = c at *
  generalize hΔ : mvPolynomialAeval_11 (finrankBound subgroupInProof_15 (derivative subgroupInProof_15)) = Δ at *
  generalize hD : explicitBoundsCurves_9 p a N = D at *
  generalize hδ : a * N * (N - 1) = δ at *
  generalize getDInProof_2 : a * (N - 1) * (N - 1) = evalIdentity at *
  generalize hk : explicitBoundsCurves_8 p N = k at *
  have hPowEqMulLeMulOfNonnegLeft_3 : a * N ≤ p * δ + D - 2 * p := by
    have : a * N ≤ p * δ := le_trans hPowBound_86 (Nat.le_mul_of_pos_left δ hp1)
    omega
  have hSubmoduleIdentity_71 : ∀ {n m : ℤ} {u : K[X][X]}, n = m → ArithmeticDeductionCondition a n u → ArithmeticDeductionCondition a m u :=
      fun h hu => h ▸ hu
  have finsuppLeN : ∀ {n m : ℤ} {u : K[X][X]}, n ≤ m → ArithmeticDeductionCondition a n u → ArithmeticDeductionCondition a m u :=
    fun h hu => hmono _ _ _ h hu
  have hSubmoduleIdentity_77 : ∀ {n m : ℕ} {u v : K[X][X]}, ArithmeticDeductionCondition a n u → ArithmeticDeductionCondition a m v →
      ArithmeticDeductionCondition a ((n + m : ℕ) : ℤ) (u * v) :=
    fun hu hvImpl => hSubmoduleIdentity_71 (by push_cast; ring) (hmul _ _ _ _ hu hvImpl)
  have hSubmoduleIdentity_61 : ∀ {n : ℕ} {u v : K[X][X]}, ArithmeticDeductionCondition a n u → ArithmeticDeductionCondition a n v → ArithmeticDeductionCondition a n (u - v) :=
    fun hu hvImpl => (haddImpl _ _ _ hu hvImpl).2
  have hSubmoduleEqBy_36 : ArithmeticDeductionCondition a ((0 : ℕ) : ℤ) (1 : K[X][X]) := by
    intro i hi
    rcases eq_or_ne i 0 with rfl | h
    · simp
    · simp [Polynomial.coeff_one, h] at hi
  have hSubmoduleEqBy_28 : ∀ {n : ℕ} {u : K[X][X]} (m : ℕ), ArithmeticDeductionCondition a n u → ArithmeticDeductionCondition a ((m * n : ℕ) : ℤ) (u ^
      m) := by
    intro n u m hu
    induction m with
    | zero => simpa using hSubmoduleEqBy_36
    | succ m ih => rw [pow_succ, Nat.succ_mul]; exact hSubmoduleIdentity_77 ih hu
  have hSubmoduleEqCastSub : ArithmeticDeductionCondition a ((D - (a + 1) * p : ℕ) : ℤ) qs :=
    hSubmoduleIdentity_71 (by push_cast [Nat.cast_sub hF1Impl]; ring) hqs
  have hSubmoduleEqCastSub_2 : ArithmeticDeductionCondition a ((D - 2 * p : ℕ) : ℤ) cardLeIntermediateField := hSubmoduleIdentity_71
      (by push_cast [Nat.cast_sub hFibIdentity_2]; ring) hqt
  have isIntegralAdjoin_72 : ArithmeticDeductionCondition a (evalIdentity : ℕ) b := hSubmoduleIdentity_71 (by rw [← getDInProof_2]; push_cast [Nat.cast_sub hN1]; ring) hwb
  have cardInProof_126 : ArithmeticDeductionCondition a ((p * (a * N) : ℕ) : ℤ) c := hSubmoduleIdentity_71 (by push_cast; ring) hwc
  have encodeInProof_9 : ArithmeticDeductionCondition a ((a * N : ℕ) : ℤ) G := hSubmoduleIdentity_71 (by push_cast; ring) hwG
  have hCoeffLeN : ArithmeticDeductionCondition a ((a * N - a : ℕ) : ℤ) (derivative G) :=
    hSubmoduleIdentity_71 (by push_cast [Nat.cast_sub hMulEqLeMulOfPosRight_3]; ring) (hderImpl _ _ encodeInProof_9)
  have hMatrixConditionIdentity_7 : ArithmeticDeductionCondition a ((a * N - 1 : ℕ) : ℤ) (sumMonomial G) :=
    hSubmoduleIdentity_71 (by push_cast [Nat.cast_sub hMulEqOneLeIffNeZero]; ring) (hdt _ _ encodeInProof_9)
  have hInlDistinct : Δ ≠ 0 := by
    rintro rfl
    rw [natDegree_zero] at hHmonic_6
    omega
  have hNBound_11 : ArithmeticDeductionCondition a (δ : ℕ) (C Δ) := by
    have h' := (hCwImpl ((0 : ℕ) : ℤ) Δ 1 hInlDistinct).2 hSubmoduleEqBy_36
    rw [mul_one, hHmonic_6] at h'
    exact hSubmoduleIdentity_71 (by simp) h'
  have commuteInProof_56 : ArithmeticDeductionCondition a ((p * δ + D : ℕ) : ℤ) R := by
    refine finsuppLeN ?_ hValuationIdentity_2.1
    push_cast
    linarith [(Nat.cast_nonneg k : (0 : ℤ) ≤ k)]
  have hSubmoduleEqBy_33 : ArithmeticDeductionCondition a ((p * δ + D - 2 * p : ℕ) : ℤ) R' := by
    refine finsuppLeN ?_ hValuationIdentity_2.2
    push_cast [Nat.cast_sub hPowEqMulLeMulOfNonnegLeft_5]
    linarith [(Nat.cast_nonneg k : (0 : ℤ) ≤ k)]
  obtain ⟨hb1, hHmonic_7⟩ := hHmonic_8
  have hSubmoduleEqBy_35 : ArithmeticDeductionCondition a ((δ - a * N : ℕ) : ℤ) hb1 := by
    have hnum : ArithmeticDeductionCondition a (δ : ℕ) (C Δ - b * derivative G) :=
      hSubmoduleIdentity_61 hNBound_11 (hSubmoduleIdentity_71 (by rw [frameCondition_2]) (hSubmoduleIdentity_77 isIntegralAdjoin_72 hCoeffLeN))
    have h' := (hdivImpl N _ G _ hmonic hdegImpl hwG hnum).2
    rw [hHmonic_7, Polynomial.mul_divByMonic_cancel_left _ hmonic] at h'
    exact hSubmoduleIdentity_71 (by push_cast [Nat.cast_sub hPowBound_86]; ring) h'
  obtain ⟨h1, hh1Impl⟩ := hunitInProof_4.1
  have hSubmoduleEqBy_19 : ArithmeticDeductionCondition a ((p * δ + D - a * N : ℕ) : ℤ) h1 := by
    have t1 : ArithmeticDeductionCondition a ((p * δ + D : ℕ) : ℤ) (C (Δ ^ p) * q) := by
      rw [C_pow]
      exact hSubmoduleIdentity_77 (hSubmoduleEqBy_28 p hNBound_11) hq
    have t2 : ArithmeticDeductionCondition a ((p * δ + D : ℕ) : ℤ) (b ^ p * c * qs) :=
      finsuppLeN (by rw [← hMap_2]; push_cast; linarith) (hSubmoduleIdentity_77 (hSubmoduleIdentity_77 (hSubmoduleEqBy_28 p isIntegralAdjoin_72) cardInProof_126) hSubmoduleEqCastSub)
    have h' := (hdivImpl N _ G _ hmonic hdegImpl hwG (hSubmoduleIdentity_61 (hSubmoduleIdentity_61 t1 t2) commuteInProof_56)).2
    rw [hh1Impl, Polynomial.mul_divByMonic_cancel_left _ hmonic] at h'
    exact hSubmoduleIdentity_71 (by push_cast [Nat.cast_sub (le_trans hPowEqMulLeMulOfNonnegLeft_3 (Nat.sub_le _ _))]; ring) h'
  obtain ⟨h2, hh2Impl⟩ := hunitInProof_4.2
  have hAddIdentity_15 : ArithmeticDeductionCondition a ((p * δ + D - 2 * p - a * N : ℕ) : ℤ) h2 := by
    have t1 : ArithmeticDeductionCondition a ((p * δ + D - 2 * p : ℕ) : ℤ) (C (Δ ^ p) * cardLeIntermediateField) := by
      rw [C_pow]
      exact hSubmoduleIdentity_71 (by congr 1; omega) (hSubmoduleIdentity_77 (hSubmoduleEqBy_28 p hNBound_11) hSubmoduleEqCastSub_2)
    have t2 : ArithmeticDeductionCondition a ((p * δ + D - 2 * p : ℕ) : ℤ) (b ^ p * sumMonomial G ^ p * qs) :=
      hSubmoduleIdentity_71 (by rw [← hmapSpan]; push_cast; ring) (hSubmoduleIdentity_77 (hSubmoduleIdentity_77 (hSubmoduleEqBy_28 p isIntegralAdjoin_72) (hSubmoduleEqBy_28 p hMatrixConditionIdentity_7)) hSubmoduleEqCastSub)
    have h' := (hdivImpl N _ G _ hmonic hdegImpl hwG (hSubmoduleIdentity_61 (hSubmoduleIdentity_61 t1 t2) hSubmoduleEqBy_33)).2
    rw [hh2Impl, Polynomial.mul_divByMonic_cancel_left _ hmonic] at h'
    exact hSubmoduleIdentity_71 (by push_cast [Nat.cast_sub hPowEqMulLeMulOfNonnegLeft_3]; ring) h'
  have hCF : CoeffIsHomogeneousCondition_2 a (a * N) subgroupInProof_15 := by
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · rcases Nat.lt_or_ge N i with h | h
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hform.deg]; exact h)]
        exact MvPolynomial.isHomogeneous_zero _ _ _
      · rw [← Nat.mul_sub]
        exact hform.hom i h
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt
        (by rw [hform.deg]; exact Nat.lt_of_mul_lt_mul_left hi)
  have hHmonic := hCF.derivPowerSeries
  have hFinrankBoundEqBy : (finrankBound subgroupInProof_15 (derivative subgroupInProof_15)).IsHomogeneous δ := by
    have h' := finrankBoundIsHomogeneous_2 hform hHmonic.1 hHmonic.2
    rwa [show N * (a * N - a) = δ by rw [← hδ]; zify [hMulEqLeMulOfPosRight_3, hN1]; ring] at h'
  have ev : ∀ ξ : Fin 3 × Fin 2 → K, ξ (0, 0) ≠ 0 →
      MvPolynomial.eval ξ (depthInProof_2 K (mvPolynomialInProof_161 subgroupInProof_15)) =
        ξ (0, 0) ^ (a * N) * evalInProof_6 G (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (depthInProof_2 K (MvPolynomial.pderiv 1 (mvPolynomialInProof_161 subgroupInProof_15))) =
        ξ (0, 0) ^ (a * N - a) *
          evalInProof_6 (derivative G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (depthInProof_2 K (MvPolynomial.pderiv 2 (mvPolynomialInProof_161 subgroupInProof_15))) =
        ξ (0, 0) ^ (a * N - 1) * evalInProof_6 (sumMonomial G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)
            ∧
      MvPolynomial.eval ξ (depthInProof_2 K C0) =
        ξ (0, 0) ^ (p * (a * N)) * evalInProof_6 c (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (depthInProof_2 K (MvPolynomial.rename ![(0 : Fin 3), 2] (finrankBound subgroupInProof_15 (derivative
          subgroupInProof_15)))) =
        ξ (0, 0) ^ δ * Δ.eval (ξ (2, 0) / ξ (0, 0)) := by
    intro ξ hx
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [mvPolynomialEqCurves hCF ξ hx, hG]
    · rw [mvPolynomialEqDerivative, mvPolynomialEqCurves hHmonic ξ hx, derivativeIdentity_3, hG]
    · rw [mvPolynomialIdentity_105, mvPolynomialEqCurves hCF.pderivLtOrGe ξ hx, polynomialCoeffMapEq, hG]
    · rw [mvPolynomialEqPow_7 hL.isWeightedHomogeneousElimInr ξ hx, hc]
    · rw [mvPolynomialEqEval_20 hFinrankBoundEqBy ξ hx, hΔ]
  have hW1Impl := hL.mvPolynomialEval_18
  rw [mvPolynomialIdentity_117, evalRingHomInProof_6] at hW1Impl
  have modularGroup_2 := mvPolynomialIdentity_47 C0 (isWeightedHomogeneous_3 hCF)
  rw [← hW1Impl] at modularGroup_2
  set uniformPointsIffValuationSubring := (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittVectorMvPolynomial_3 p K)
      (mvPolynomialInProof_161 EvalBallCondition)).coeff 1
  set matrixPderiv_2 := depthInProof_2 K (MvPolynomial.rename ![(0 : Fin 3), 2] (finrankBound subgroupInProof_15 (derivative subgroupInProof_15)))
  set submoduleInProof_24 := depthInProof_2 K (mvPolynomialInProof_161 subgroupInProof_15)
  set diagonalFMembershipDiagonal := depthInProof_2 K (MvPolynomial.pderiv 1 (mvPolynomialInProof_161 subgroupInProof_15))
  set leSuccExacts := depthInProof_2 K (MvPolynomial.pderiv 2 (mvPolynomialInProof_161 subgroupInProof_15))
  set x0 : mvPolynomialInProof_148 K := MvPolynomial.X ((0 : Fin 3), (0 : Fin 2))
  have hEqImpl : matrixPderiv_2 - mvPolynomialInProof_187 a evalIdentity b * diagonalFMembershipDiagonal = submoduleInProof_24 * mvPolynomialInProof_187 a (δ - a * N) hb1 := by
    refine fIdentity_21 ((0 : Fin 3), (0 : Fin 2)) fun ξ hx => ?_
    obtain ⟨e0, eyImpl, -, -, hEvalEqAeval⟩ := ev ξ hx
    have haff := congrArg (fun u => evalInProof_6 u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) hHmonic_7
    simp only [derivationIdentity_45, derivationIdentity_12, derivationEqMvPolynomial] at haff
    rw [map_sub, map_mul, map_mul, hEvalEqAeval, eyImpl, e0, mvPolynomialEqAevalIdentity isIntegralAdjoin_72 ξ hx, mvPolynomialEqAevalIdentity hSubmoduleEqBy_35 ξ hx]
    set x := ξ (0, 0)
    have k1Impl : x ^ evalIdentity * x ^ (a * N - a) = x ^ δ := by rw [← pow_add, frameCondition_2]
    have k2Impl : x ^ (a * N) * x ^ (δ - a * N) = x ^ δ := by rw [← pow_add, Nat.add_sub_cancel' hPowBound_86]
    linear_combination x ^ δ * haff - (evalInProof_6 b _ _ * evalInProof_6 (derivative G) _ _) * k1Impl -
      (evalInProof_6 G _ _ * evalInProof_6 hb1 _ _) * k2Impl
  have hB1 : matrixPderiv_2 ^ p * mvPolynomialInProof_187 a D q - x0 ^ p * mvPolynomialInProof_187 a evalIdentity b ^ p * mvPolynomialInProof_187 a (D - (a
      + 1) * p) qs *
      depthInProof_2 K C0 - mvPolynomialInProof_187 a (p * δ + D) R = submoduleInProof_24 * mvPolynomialInProof_187 a (p * δ + D - a * N) h1 :=
          by
    refine fIdentity_21 ((0 : Fin 3), (0 : Fin 2)) fun ξ hx => ?_
    obtain ⟨e0, -, -, eCImpl, hEvalEqAeval⟩ := ev ξ hx
    have haff := congrArg (fun u => evalInProof_6 u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) hh1Impl
    simp only [derivationIdentity_45, derivationIdentity_12, derivationIdentity_35, derivationEqMvPolynomial, Polynomial.eval_pow] at haff
    simp only [x0, map_sub, map_mul, map_pow, MvPolynomial.eval_X]
    rw [hEvalEqAeval, e0, eCImpl, mvPolynomialEqAevalIdentity hq ξ hx, mvPolynomialEqAevalIdentity isIntegralAdjoin_72 ξ hx, mvPolynomialEqAevalIdentity hSubmoduleEqCastSub ξ hx,
      mvPolynomialEqAevalIdentity commuteInProof_56 ξ hx, mvPolynomialEqAevalIdentity hSubmoduleEqBy_19 ξ hx]
    set x := ξ (0, 0)
    have k1Impl : (x ^ δ) ^ p * x ^ D = x ^ (p * δ + D) := by rw [← pow_mul, ← pow_add, mul_comm δ p]
    have k2Impl : x ^ p * (x ^ evalIdentity) ^ p * x ^ (D - (a + 1) * p) * x ^ (p * (a * N)) =
        x ^ (p * δ + D) := by
      rw [← hMap_2]
      ring
    have k3 : x ^ (a * N) * x ^ (p * δ + D - a * N) = x ^ (p * δ + D) := by
      rw [← pow_add]
      congr 1
      omega
    linear_combination x ^ (p * δ + D) * haff + (Δ.eval _ ^ p * evalInProof_6 q _ _) * k1Impl -
      (evalInProof_6 b _ _ ^ p * evalInProof_6 qs _ _ * evalInProof_6 c _ _) * k2Impl - (evalInProof_6 G _ _ * evalInProof_6 h1 _ _) *
          k3
  have hB2 : matrixPderiv_2 ^ p * mvPolynomialInProof_187 a (D - 2 * p) cardLeIntermediateField - mvPolynomialInProof_187 a evalIdentity b ^ p * mvPolynomialInProof_187 a (D -
      (a + 1) * p) qs *
      leSuccExacts ^ p - mvPolynomialInProof_187 a (p * δ + D - 2 * p) R' = submoduleInProof_24 * mvPolynomialInProof_187 a (p * δ + D - 2 * p - a *
          N) h2 := by
    refine fIdentity_21 ((0 : Fin 3), (0 : Fin 2)) fun ξ hx => ?_
    obtain ⟨e0, -, ez, -, hEvalEqAeval⟩ := ev ξ hx
    have haff := congrArg (fun u => evalInProof_6 u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) hh2Impl
    simp only [derivationIdentity_45, derivationIdentity_12, derivationIdentity_35, derivationEqMvPolynomial, Polynomial.eval_pow] at haff
    simp only [map_sub, map_mul, map_pow]
    rw [hEvalEqAeval, e0, ez, mvPolynomialEqAevalIdentity hSubmoduleEqCastSub_2 ξ hx, mvPolynomialEqAevalIdentity isIntegralAdjoin_72 ξ hx, mvPolynomialEqAevalIdentity hSubmoduleEqCastSub ξ hx,
      mvPolynomialEqAevalIdentity hSubmoduleEqBy_33 ξ hx, mvPolynomialEqAevalIdentity hAddIdentity_15 ξ hx]
    set x := ξ (0, 0)
    have k1Impl : (x ^ δ) ^ p * x ^ (D - 2 * p) = x ^ (p * δ + D - 2 * p) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      have := Nat.mul_comm δ p
      omega
    have k2Impl : (x ^ evalIdentity) ^ p * x ^ (D - (a + 1) * p) * (x ^ (a * N - 1)) ^ p =
        x ^ (p * δ + D - 2 * p) := by
      rw [← hmapSpan]
      ring
    have k3 : x ^ (a * N) * x ^ (p * δ + D - 2 * p - a * N) = x ^ (p * δ + D - 2 * p) := by
      rw [← pow_add]
      congr 1
      omega
    linear_combination x ^ (p * δ + D - 2 * p) * haff + (Δ.eval _ ^ p * evalInProof_6 cardLeIntermediateField _ _) * k1Impl -
      (evalInProof_6 b _ _ ^ p * evalInProof_6 qs _ _ * evalInProof_6 (sumMonomial G) _ _ ^ p) * k2Impl - (evalInProof_6 G _ _ *
          evalInProof_6 h2 _ _) * k3
  have argumentInProof_42 : matrixPderiv_2 ^ p = mvPolynomialInProof_187 a evalIdentity b ^ p * diagonalFMembershipDiagonal ^ p + submoduleInProof_24 ^ p * mvPolynomialInProof_187 a (δ - a * N) hb1 ^
      p := by
    rw [show matrixPderiv_2 = mvPolynomialInProof_187 a evalIdentity b * diagonalFMembershipDiagonal + submoduleInProof_24 * mvPolynomialInProof_187 a (δ - a * N) hb1
        by linear_combination hEqImpl,
      add_pow_char, mul_pow, mul_pow]
  have key : matrixPderiv_2 ^ p * (mvPolynomialInProof_187 a D q + mvPolynomialInProof_187 a (D - (a + 1) * p) qs * mvPolynomialInProof_433 p a +
        mvPolynomialInProof_187 a (D - 2 * p) cardLeIntermediateField * mvPolynomialInProof_363 p) =
      mvPolynomialInProof_187 a (p * δ + D) R + mvPolynomialInProof_187 a (p * δ + D - 2 * p) R' * mvPolynomialInProof_363 p +
        submoduleInProof_24 * (mvPolynomialInProof_187 a (p * δ + D - a * N) h1 + mvPolynomialInProof_187 a (p * δ + D - 2 * p - a * N) h2
            * mvPolynomialInProof_363 p) +
        submoduleInProof_24 ^ p * (mvPolynomialInProof_187 a (δ - a * N) hb1 ^ p * mvPolynomialInProof_187 a (D - (a + 1) * p) qs *
            mvPolynomialInProof_433 p a -
          ((a * N : ℕ) : mvPolynomialInProof_148 K) * MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) *
            mvPolynomialInProof_187 a evalIdentity b ^ p * mvPolynomialInProof_187 a (D - (a + 1) * p) qs) +
        uniformPointsIffValuationSubring * (x0 ^ p * mvPolynomialInProof_187 a evalIdentity b ^ p * mvPolynomialInProof_187 a (D - (a + 1) * p) qs) := by
    linear_combination hB1 + mvPolynomialInProof_363 p * hB2 + (mvPolynomialInProof_187 a (D - (a + 1) * p) qs * mvPolynomialInProof_433 p
        a) * argumentInProof_42 -
      (mvPolynomialInProof_187 a evalIdentity b ^ p * mvPolynomialInProof_187 a (D - (a + 1) * p) qs) * modularGroup_2
  refine ⟨?_, ?_, ?_⟩
  ·
    have wt : ∀ {φ : mvPolynomialInProof_148 K} {m n : ℕ}, m = n → φ.IsWeightedHomogeneous (explicitBoundsCurves_6 a
        p) m →
        φ.IsWeightedHomogeneous (explicitBoundsCurves_6 a p) n := fun h hφ => h ▸ hφ
    have hX : ∀ (v : Fin 3 × Fin 2) (n : ℕ),
        ((MvPolynomial.X v : mvPolynomialInProof_148 K) ^ n).IsWeightedHomogeneous (explicitBoundsCurves_6 a p) (n *
            explicitBoundsCurves_6 a p v) :=
      fun v n => (MvPolynomial.isWeightedHomogeneous_X K (explicitBoundsCurves_6 a p) v).pow n
    have hX1 : ∀ v : Fin 3 × Fin 2,
        (MvPolynomial.X v : mvPolynomialInProof_148 K).IsWeightedHomogeneous (explicitBoundsCurves_6 a p)
            (explicitBoundsCurves_6 a p v) :=
      MvPolynomial.isWeightedHomogeneous_X K (explicitBoundsCurves_6 a p)
    have arithmeticSubmoduleMatrix_87 : (MvPolynomial.C (a : K) : mvPolynomialInProof_148 K) = (a : mvPolynomialInProof_148 K) := map_natCast _ _
    have hS1 : (mvPolynomialInProof_433 p a : mvPolynomialInProof_148 K).IsWeightedHomogeneous (explicitBoundsCurves_6 a p) (p + p *
        a) := by
      rw [mvPolynomialInProof_433, ← arithmeticSubmoduleMatrix_87]
      exact (wt (by simp [explicitBoundsCurves_6, explicitBoundsCurves_5]) ((hX (0, 0) p).mul (hX1 (1, 1)))).sub
        (wt (by simp [explicitBoundsCurves_6, explicitBoundsCurves_5]; ring)
          (((MvPolynomial.isWeightedHomogeneous_C (explicitBoundsCurves_6 a p) (a : K)).mul
            (hX (1, 0) p)).mul (hX1 (0, 1))))
    have coefficientNormInProof : (mvPolynomialInProof_363 p : mvPolynomialInProof_148 K).IsWeightedHomogeneous (explicitBoundsCurves_6 a p) (2 * p) :=
        by
      rw [mvPolynomialInProof_363]
      exact (wt
          (by simp [explicitBoundsCurves_6, explicitBoundsCurves_5]; ring) ((hX (0, 0) p).mul (hX1 (2, 1)))).sub
        (wt (by simp [explicitBoundsCurves_6, explicitBoundsCurves_5]; ring) ((hX (2, 0) p).mul (hX1 (0, 1))))
    have hap : (a + 1) * p = p + p * a := by ring
    have e2 := wt (n := D) (by omega) ((isWeightedHomogeneous_8 p hSubmoduleEqCastSub).mul hS1)
    have e3Impl := wt (n := D) (by omega) ((isWeightedHomogeneous_8 p hSubmoduleEqCastSub_2).mul coefficientNormInProof)
    exact ((isWeightedHomogeneous_8 p hq).add e2).add e3Impl
  ·
    obtain ⟨A1, hA1⟩ := mvPolynomialDivisibility hValuationIdentity_2.1 (D + k) (e := p * δ + D) (by push_cast; linarith)
    obtain ⟨A2, hA2⟩ := mvPolynomialDivisibility hValuationIdentity_2.2 (D + k) (e := p * δ + D - 2 * p)
      (by push_cast [Nat.cast_sub hPowEqMulLeMulOfNonnegLeft_5]; linarith)
    rw [key, hA1, hA2]
    have m0 : x0 ^ (D + k) ∈ Ideal.span {x0 ^ (D + k), submoduleInProof_24, uniformPointsIffValuationSubring} := Ideal.subset_span (by simp)
    have hSubgroupMemIdeal : submoduleInProof_24 ∈ Ideal.span {x0 ^ (D + k), submoduleInProof_24, uniformPointsIffValuationSubring} := Ideal.subset_span (by simp)
    have hMvPolynomialMemIdeal : uniformPointsIffValuationSubring ∈ Ideal.span {x0 ^ (D + k), submoduleInProof_24, uniformPointsIffValuationSubring} := Ideal.subset_span (by simp)
    exact add_mem (add_mem (add_mem (add_mem (Ideal.mul_mem_right _ _ m0)
      (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ m0))) (Ideal.mul_mem_right _ _ hSubgroupMemIdeal))
      (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hSubgroupMemIdeal p hp1))) (Ideal.mul_mem_right _ _ hMvPolynomialMemIdeal)
  ·
    intro ξ hmonicInProof_2 hmonicInProof_3 hx _ hCardLeR hQ
    have hk' := congrArg (MvPolynomial.eval ξ) key
    simp only [map_add, map_mul, map_sub, map_pow, hQ, hmonicInProof_2, hmonicInProof_3, mul_zero, zero_mul, add_zero,
      zero_pow (Nat.pos_iff_ne_zero.mp hp1)] at hk'
    rw [mvPolynomialEqAevalIdentity commuteInProof_56 ξ hx, mvPolynomialEqAevalIdentity hSubmoduleEqBy_33 ξ hx] at hk'
    apply hCardLeR
    set x := ξ (0, 0)
    set t0 := ξ (2, 0) / x
    set s0 := ξ (1, 0) / x ^ a
    have k4 : x ^ (p * δ + D) = x ^ (p * δ + D - 2 * p) * x ^ (2 * p) := by
      rw [← pow_add]
      congr 1
      omega
    rw [k4] at hk'
    have h5 : x ^ (p * δ + D - 2 * p) *
        (x ^ (2 * p) * evalInProof_6 R t0 s0 + evalInProof_6 R' t0 s0 * MvPolynomial.eval ξ (mvPolynomialInProof_363 p)) =
            0 := by
      linear_combination -hk'
    have h6Impl := (mul_eq_zero.mp h5).resolve_left (pow_ne_zero _ hx)
    field_simp
    linear_combination h6Impl

end ExplicitBounds.CurvesImpl
