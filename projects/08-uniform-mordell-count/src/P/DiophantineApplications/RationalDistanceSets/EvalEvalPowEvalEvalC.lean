module
public import P.DiophantineApplications.RationalDistanceSets.CorollariesCondition4
public import P.DiophantineApplications.RationalDistanceSets.RationalDistanceNearLineOrCircle
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

public section

namespace Corollaries.RationalDistanceSets

open Polynomial Corollaries.CharZeroTrdegCondition Corollaries.Curves Corollaries.IsSquareCosphericalTheory Corollaries.ModelValuationSubringFieldAdjoinData Arithmetic.V.EffectiveForm

theorem natDegreeNatDegreeXPowSubC_2 :
    EvalEvalCondition_2 (X ^ 2 - C X : ℚ[X][X]) ![((1 : ℚ), (1 : ℚ)), (4, 2)] := by
  have hdegImpl : (X ^ 2 - C X : ℚ[X][X]).natDegree = 2 := natDegree_X_pow_sub_C
  have hAevalGtElim_2 : ∀ x : ℚ, x ≠ 0 → EvalRingHomNatDegreeCondition (X ^ 2 - C X : ℚ[X][X]) x := fun x hx => by
    have hmapImpl : (X ^ 2 - C X : ℚ[X][X]).map (evalRingHom x) = X ^ 2 - C x := by simp
    rw [EvalRingHomNatDegreeCondition, hmapImpl, hdegImpl]
    exact ⟨natDegree_X_pow_sub_C, separable_X_pow_sub_C x (by norm_num) hx⟩
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i
    · exact ⟨by simp [evalEval_pow, evalEval_C], hAevalGtElim_2 _ (by norm_num)⟩
    · exact ⟨by simp [evalEval_pow, evalEval_C]; norm_num, hAevalGtElim_2 _ (by norm_num)⟩
  · fin_cases i <;> fin_cases j <;> simp_all [evalEval_pow, evalEval_C] <;> norm_num

theorem RationalDistanceNearLineOrCircle.mono {N N' : ℕ} (h : RationalDistanceNearLineOrCircle N) (hN : N ≤ N') :
    RationalDistanceNearLineOrCircle N' := fun S hS hlt =>
  h S hS (lt_of_le_of_lt (by exact_mod_cast hN) hlt)

theorem RationalDistanceGeneralPosition.mono {N N' : ℕ} (h : RationalDistanceGeneralPosition N) (hN : N ≤ N') :
    RationalDistanceGeneralPosition N' := fun S hS h₃ h₄ =>
  (h S hS h₃ h₄).trans (by exact_mod_cast hN)

structure CardBoundEvalEvalPowData : Prop where
  cardBound : ∀ B m t R C : ℕ, B < m ^ 2 → 10200 ≤ m → 136 * (2 * m ^ 2 + 10) ≤ t + 1 →
    NumberFieldFinrankCondition_165 (m ^ 2) 2 t R C → NumberFieldFinrankCondition_221 B (m ^ 2) (2 * m) R (C + 10)
  naturalInProof_25 : ∀ B M n R C : ℕ, NumberFieldFinrankCondition_221 B M n R C → NumberFieldFinrankCondition_136 B n (corollariesInProof_103 M R C)
  naturalInProof_26 : ∀ n d U : ℕ, NumberFieldFinrankCondition_196 (4 * (4 * n + 1) ^ 3) d U →
    NumberFieldPolynomialCondition_6 n d (corollariesInProof_107 n U)
  cluster : ∀ B n N N' : ℕ, NumberFieldFinrankCondition_136 B n N → NumberFieldPolynomialCondition_6 n 2 N' →
    NumberFieldFinrankCondition_187 B (N + 2 * n * (B + N') + 1)
  evalEqMul_2 : ∀ B : ℕ, NatDegreeSquarefreeCondition B → EncardCollinearCondition_2 (B + 2)
  finsuppEqAdd : ∀ B N : ℕ, NumberFieldFinrankCondition_187 B N → EncardCollinearCondition_2 B → RationalDistanceNearLineOrCircle (B + N + 1)
  projectiveVarieties_2 : ∀ N : ℕ, RationalDistanceNearLineOrCircle N → RationalDistanceGeneralPosition (N + 7)

theorem CardBoundEvalEvalPowData.leAddLeftLtOfLtOfLe (h : CardBoundEvalEvalPowData) {R C : ℕ → ℕ → ℕ} {U : ℕ → ℕ} {B : ℕ}
    (hE : ∀ M t, 0 < M → NumberFieldFinrankCondition_165 M 2 t (R M t) (C M t))
    (hU : ∀ c, NumberFieldFinrankCondition_196 c 2 (U c)) (hB : NatDegreeSquarefreeCondition B) :
    RationalDistanceNearLineOrCircle (corollariesInProof_175 R C U B) := by
  have hm : 10200 ≤ corollariesInProof_228 (B + 2) := Nat.le_add_left _ _
  have hlt : B + 2 < corollariesInProof_228 (B + 2) ^ 2 :=
    lt_of_lt_of_le (by simp [corollariesInProof_228]) (Nat.le_self_pow two_ne_zero _)
  exact h.finsuppEqAdd _ _ (h.cluster _ _ _ _ (h.naturalInProof_25 _ _ _ _ _ (h.cardBound _ _ _ _ _ hlt hm
    (Nat.le_succ _) (hE _ _ (by omega)))) (h.naturalInProof_26 _ _ _ (hU _))) (h.evalEqMul_2 B hB)

theorem existsRangeSingleLeSum (h : NumberFieldFinrankCondition_33) (c d : ℕ) : ∃ U, NumberFieldFinrankCondition_196 c d U := by
  choose! U hU using fun g (hg : 2 ≤ g) => h g hg d
  refine ⟨∑ g ∈ Finset.range (c + 1), U g, fun F _ _ hF K _ _ hK h₂ hc => ?_⟩
  refine (hU _ h₂ F hF K hK rfl).trans ?_
  exact_mod_cast Finset.single_le_sum (f := U) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hc))

theorem CardBoundEvalEvalPowData.soundGood (h : CardBoundEvalEvalPowData) (hLogBound_36 : EncardCondition_3)
    (naturalInProof_79 : ∀ M d t n C : ℕ, NumberFieldFinrankCondition_282 M ((4 * M + 3) * (t + 1)) d t n C →
      NumberFieldFinrankCondition_165 M d t (n + M) (4 * M ^ 2 + C)) : IsSquareCosphericalTheory.CMFieldPropertiesRangeSumCondition := by
  intro hP hH hU
  choose n C hnCImpl using fun M t => hLogBound_36 hP M ((4 * M + 3) * (t + 1)) 2 t
  choose U hU using fun c => existsRangeSingleLeSum hU c 2
  obtain ⟨B, hB⟩ := hH 6 (by norm_num) 1
  have key := h.leAddLeftLtOfLtOfLe (fun M t _ => naturalInProof_79 M 2 t _ _ (hnCImpl M t)) hU
    fun f hf hsq => hB ℚ (Module.finrank_self ℚ) f hf hsq
  exact ⟨⟨_, key⟩, ⟨_, h.projectiveVarieties_2 _ key⟩⟩

theorem addLePow_88 {G : ℕ → ℕ} (h : ValuationCondition G) : corollariesInProof_132 G + 7 ≤ G^[90] 0 := by
  have num : ∀ {i n : ℕ}, n ≤ 10 ^ 9 → 3 ≤ i → n ≤ G^[i] 0 := fun hn hi =>
    h.up (hn.trans (h.powBoundInProof_54 0)) hi
  have hB : G 7 + 2 ≤ G^[5] 0 := h.add_memInProof (h.powBoundInProof_4 (num (by norm_num) le_rfl))
    (num (by norm_num) (by norm_num))
  have hm : corollariesInProof_228 (G 7 + 2) ≤ G^[6] 0 := h.add_memInProof hB (num (by norm_num) (by norm_num))
  unfold corollariesInProof_132 corollariesInProof_175 corollariesInProof_186 corollariesInProof_103 corollariesInProof_107 corollariesInProof_97
    corollariesLogCotangent corollariesInProof_235
  beta_reduce
  generalize corollariesInProof_228 (G 7 + 2) = m at hm
  generalize G 7 + 2 = B at hB
  repeat' first
    | (with_reducible apply h.up hm; omega) | (with_reducible apply h.up hB; omega)
    | (apply num <;> omega)
    | with_reducible first | apply h.add_memInProof | apply h.mulLeMax | apply h.derivIdealSheafIterate_pow_le | apply h.powBoundInProof_4

theorem CardBoundEvalEvalPowData.keyProjectiveVarieties (h : CardBoundEvalEvalPowData) (naturalInProof_79 : CorollariesCondition_147)
    (naturalInProof_99 : ∀ G : ℕ → ℕ, NumberFieldGenusCondition G → NatDegreeSquarefreeCondition (G 7)) {G : ℕ → ℕ}
    (hG : Monotone G) (hF : CorollariesCondition_5 G) (hD : NumberFieldGenusCondition_2 G)
    (hP : NumberFieldGenusCondition G) :
    RationalDistanceNearLineOrCircle (corollariesInProof_132 G) ∧ RationalDistanceGeneralPosition (corollariesInProof_132 G + 7) := by
  have key : RationalDistanceNearLineOrCircle (corollariesInProof_132 G) :=
    h.leAddLeftLtOfLtOfLe (fun M t hM => naturalInProof_79 G M t hM hF)
      (fun c F _ _ hF K _ _ hK h₂ hc => (hD F K hK h₂).trans
        (by exact_mod_cast hG (by omega))) (naturalInProof_99 G hP)
  exact ⟨key, h.projectiveVarieties_2 _ key⟩

theorem CardBoundEvalEvalPowData.monoInProof_18 (h : CardBoundEvalEvalPowData) (naturalInProof_79 : CorollariesCondition_147)
    (naturalInProof_99 : ∀ G : ℕ → ℕ, NumberFieldGenusCondition G → NatDegreeSquarefreeCondition (G 7)) {G G' : ℕ → ℕ}
    (hL : Lift G G') (hF : CorollariesCondition_5 G) (hD : NumberFieldGenusCondition_2 G)
    (hP : NumberFieldGenusCondition G) :
    IsSquareCosphericalTheory.RationalDistanceNearLineOrCircle (G' 0) ∧ IsSquareCosphericalTheory.RationalDistanceGeneralPosition (G' 0) := by
  obtain ⟨h₁, h₂⟩ := h.keyProjectiveVarieties naturalInProof_79 naturalInProof_99 hL.1.1 hF hD hP
  have hle := (hL.1.up (addLePow_88 hL.1) (by norm_num)).trans (hL.2 0)
  exact ⟨h₁.mono (by omega), h₂.mono hle⟩

theorem CardBoundEvalEvalPowData.integralInProof_6 (h : CardBoundEvalEvalPowData) (naturalInProof_79 : CorollariesCondition_147)
    (naturalInProof_99 : ∀ G : ℕ → ℕ, NumberFieldGenusCondition G → NatDegreeSquarefreeCondition (G 7)) :
    IsSquareCosphericalTheory.CorollariesIntegralCondition := fun _ _ hJImpl hF hD hP =>
  h.monoInProof_18 naturalInProof_79 naturalInProof_99
    ⟨hJImpl.1, fun b => (hJImpl.1.powLeJump_2 (hJImpl.1.addLeMax 99 b |>.trans' (by omega))).trans
      (hJImpl.2 b)⟩ hF hD hP

end Corollaries.RationalDistanceSets
