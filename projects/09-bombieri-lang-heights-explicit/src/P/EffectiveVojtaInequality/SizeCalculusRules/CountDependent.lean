module

public import P.EffectiveVojtaInequality.SizeCalculusRules.Count

@[expose] public section

noncomputable section

namespace Arithmetic.V.EffectiveForm.SizeCalculus

variable {G H K : ℕ → ℕ}

private lemma addBound_598 (hG : ValuationCondition G) (b : ℕ) : 2 * (b + 1) ≤ G b := by
  have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 := hG.2 b
  nlinarith

private lemma powBoundInProof_6 (hG : ValuationCondition G) {m n : ℕ} (h : m ≤ n) (b : ℕ) : G^[m] b ≤ G^[n] b :=
  Function.monotone_iterate_of_id_le (fun x => by have := addBound_598 hG x; simp only [id]; omega) h b

private lemma bLePow (hG : ValuationCondition G) {n : ℕ} (hn : 1 ≤ n) (b : ℕ) : G b ≤ G^[n] b := by
  simpa using powBoundInProof_6 hG hn b

private lemma powBoundInProof_1194 (hG : ValuationCondition G) (k b : ℕ) : 2 ^ k ≤ G^[k] b + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    have := addBound_598 hG (G^[k] b)
    omega

private lemma powLeMax_4 (hG : ValuationCondition G) {i : ℕ} (hi : i ≤ 9) (b : ℕ) : 99 ^ i ≤ G^[99] b := by
  have h1 : 99 ^ i ≤ 99 ^ 9 := Nat.pow_le_pow_right (by norm_num) hi
  have h2 : (99 : ℕ) ^ 9 < 2 ^ 99 := by norm_num
  exact Nat.lt_succ_iff.mp ((h1.trans_lt h2).trans_le (powBoundInProof_1194 hG 99 b))

private lemma valuationCondition_26 (hG : ValuationCondition G) {n : ℕ} (hn : 1 ≤ n) : ValuationCondition G^[n] :=
  ⟨hG.1.iterate n, fun b => (hG.2 b).trans (bLePow hG hn b)⟩

private lemma powLeJump_4 (hG : ValuationCondition G) {i : ℕ} (hi : i ≤ 9) (b : ℕ) : G^[99 ^ i] b ≤ jump G b :=
  powBoundInProof_6 hG (powLeMax_4 hG hi b) b

private lemma xLeJump (hG : ValuationCondition G) (b : ℕ) : G b ≤ jump G b := by
  simpa using powLeJump_4 hG (i := 0) (Nat.zero_le 9) b

private lemma valuationConditionJump_2 (hG : ValuationCondition G) : ValuationCondition (jump G) :=
  ⟨fun a _ hab => (powBoundInProof_6 hG (hG.1.iterate 99 hab) a).trans (hG.1.iterate _ hab),
    fun b => (hG.2 b).trans (xLeJump hG b)⟩

private lemma powBoundInProof_363 (hK : Monotone K) (h : ∀ b, H b ≤ K b) (n b : ℕ) : H^[n] b ≤ K^[n] b := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (h _).trans (hK ih)

private lemma jumpBound_7 (hK : ValuationCondition K) (h : ∀ b, H b ≤ K b) (b : ℕ) : jump H b ≤ jump K b :=
  (powBoundInProof_363 hK.1 h _ b).trans (powBoundInProof_6 hK (powBoundInProof_363 hK.1 h 99 b) b)

private lemma liftInProof_6 (hG : ValuationCondition G) (i : ℕ) : Lift G^[99 ^ i] G^[99 ^ (i + 1)] :=
  ⟨valuationCondition_26 hG (Nat.one_le_pow _ _ (by norm_num)), fun b => by rw [← Function.iterate_mul, pow_succ]⟩

theorem countDependent_2 : LiftConditionCondition_5 := by
  intro algOfSizeNatAbs mvPolynomialDistinct count dependent countDependent_4 aevalAevalEqZero_3 countDependent_3 cramer countDependent_5 quot span simple deriv norm
    etaleIntegral polynomialMvPolynomial_13 etale finiteDimensionalIffFg mvPolynomialAeval_7 integral residueNeEval G G' hJImpl
  obtain ⟨hG, hTop⟩ := hJImpl
  have hJ1 := valuationConditionJump_2 hG
  have hJ2 := valuationConditionJump_2 hJ1
  have hLiftIdentity_8 := liftInProof_6 hG
  have hLiftIdentity_14 := liftInProof_6 hJ2
  have hJumpIdentity_22 : ∀ j ≤ 9, ∀ i, ClosedConditionDimCondition 1 G^[99 ^ j] (jump (jump G))^[99 ^ i] := fun j hj i =>
    ⟨valuationCondition_26 hG (Nat.one_le_pow _ _ (by norm_num)), fun b =>
      (jumpBound_7 hJ1 (powLeJump_4 hG hj) b).trans
        (bLePow hJ2 (Nat.one_le_pow _ _ (by norm_num)) b)⟩
  have zMod_118 : ∀ i ≤ 8, Lift (jump (jump G))^[99 ^ i] G' := fun i hi =>
    ⟨(hLiftIdentity_14 i).1, fun b => ((hLiftIdentity_14 i).2 b).trans
      ((powLeJump_4 hJ2 (by omega) b).trans (hTop b))⟩
  have hPowIdentity_943 : ClosedConditionDimCondition 1 G^[99 ^ 1] G' :=
    ⟨valuationCondition_26 hG (by norm_num), fun b => (jumpBound_7 hJ1 (powLeJump_4 hG (by norm_num)) b).trans
      ((xLeJump hJ2 b).trans (hTop b))⟩
  have hDependent_17 := algOfSizeNatAbs _ _ (hLiftIdentity_8 0)
  have hCountIdentity_4 := count _ _ (hLiftIdentity_8 0)
  have hDependentIdentity_2 := dependent _ _ (hLiftIdentity_8 1) hDependent_17 hCountIdentity_4
  have hDependent_20 := algOfSizeNatAbs _ _ (hLiftIdentity_8 2)
  have hDependent_4 := countDependent_4 _ _ (hLiftIdentity_8 2) hDependentIdentity_2
  have hJumpIdentity_25 : ∀ i, AlgOfSizeQuotOfSizeCondition (jump (jump G))^[99 ^ i] := fun i =>
    mvPolynomialDistinct _ _ (hJumpIdentity_22 1 (by norm_num) i) hDependent_17
  have hDependent_18 := finiteDimensionalIffFg _ _ (hJumpIdentity_22 3 (by norm_num) 5) hDependent_20 hDependent_4
  have hDependent_8 := algOfSizeNatAbs _ _ (hLiftIdentity_14 0)
  have hDependent_14 := algOfSizeNatAbs _ _ (hLiftIdentity_14 1)
  have hCountIdentity_2 := count _ _ (hLiftIdentity_14 1)
  have hDependent_16 := aevalAevalEqZero_3 _ _ (hLiftIdentity_14 1)
  have hCramerIdentity_4 := cramer _ _ (hLiftIdentity_14 1) hDependent_8 (hJumpIdentity_25 1)
  have hDependent_7 := algOfSizeNatAbs _ _ (hLiftIdentity_14 2)
  have hCountIdentity_6 := count _ _ (hLiftIdentity_14 2)
  have hDependent_11 := aevalAevalEqZero_3 _ _ (hLiftIdentity_14 2)
  have hDependentIdentity := dependent _ _ (hLiftIdentity_14 2) hDependent_14 hCountIdentity_2
  have hDependent_12 := countDependent_3 _ _ (hLiftIdentity_14 2) hDependent_16
  have hCramerIdentity_3 := cramer _ _ (hLiftIdentity_14 2) hDependent_14 (hJumpIdentity_25 2)
  have hDependent_9 := countDependent_5 _ _ (hLiftIdentity_14 2) hDependent_14 hCramerIdentity_4
  have hDependent_10 := algOfSizeNatAbs _ _ (hLiftIdentity_14 3)
  have hCountIdentity_5 := count _ _ (hLiftIdentity_14 3)
  have hDependentIdentity_3 := dependent _ _ (hLiftIdentity_14 3) hDependent_7 hCountIdentity_6
  have hDependent_15 := countDependent_3 _ _ (hLiftIdentity_14 3) hDependent_11
  have hCramerIdentity_2 := cramer _ _ (hLiftIdentity_14 3) hDependent_7 (hJumpIdentity_25 3)
  have hDependent_6 := countDependent_5 _ _ (hLiftIdentity_14 3) hDependent_7 hCramerIdentity_3
  have hQuotIdentity_3 := quot _ _ (hLiftIdentity_14 3) (hJumpIdentity_25 3) hDependentIdentity hDependent_12 hDependent_9
  have hDependent_13 := algOfSizeNatAbs _ _ (hLiftIdentity_14 4)
  have hCountIdentity_8 := count _ _ (hLiftIdentity_14 4)
  have hSimpleIdentity := simple _ _ (hLiftIdentity_14 4)
  have hDependentIdentity_4 := dependent _ _ (hLiftIdentity_14 4) hDependent_10 hCountIdentity_5
  have hDependent_5 := countDependent_4 _ _ (hLiftIdentity_14 4) hDependentIdentity_3
  have hDependent_2 := countDependent_3 _ _ (hLiftIdentity_14 4) (aevalAevalEqZero_3 _ _ (hLiftIdentity_14 3))
  have hCramerIdentity := cramer _ _ (hLiftIdentity_14 4) hDependent_10 (hJumpIdentity_25 4)
  have hDependent_21 := countDependent_5 _ _ (hLiftIdentity_14 4) hDependent_10 hCramerIdentity_2
  have hQuotIdentity_2 := quot _ _ (hLiftIdentity_14 4) (hJumpIdentity_25 4) hDependentIdentity_3 hDependent_15 hDependent_6
  have hDependent_3 := etaleIntegral _ _ (hLiftIdentity_14 4) hCountIdentity_5
  have hSpanIdentity_17 := span _ _ (hLiftIdentity_14 4) hDependent_10 (hJumpIdentity_25 4) hDependentIdentity_3 hCramerIdentity_2 hDependent_6 hQuotIdentity_3
  have top := zMod_118 5 (by norm_num)
  exact ⟨algOfSizeNatAbs _ _ top, mvPolynomialDistinct _ _ hPowIdentity_943 hDependent_17, dependent _ _ top hDependent_13 hCountIdentity_8,
    countDependent_4 _ _ top hDependentIdentity_4, quot _ _ top (hJumpIdentity_25 5) hDependentIdentity_4 hDependent_2 hDependent_21,
    span _ _ top hDependent_13 (hJumpIdentity_25 5) hDependentIdentity_4 hCramerIdentity hDependent_21 hQuotIdentity_2, simple _ _ top,
    deriv _ _ top hDependent_13 (hJumpIdentity_25 5) hSimpleIdentity, norm _ _ top (hJumpIdentity_25 5),
    etale _ _ top polynomialMvPolynomial_13 hDependent_3,
    integral _ _ top mvPolynomialAeval_7 (hJumpIdentity_25 5) hDependent_5 hSpanIdentity_17 hDependent_18,
    residueNeEval _ _ top (hJumpIdentity_25 5) hDependent_5⟩

end Arithmetic.V.EffectiveForm.SizeCalculus
