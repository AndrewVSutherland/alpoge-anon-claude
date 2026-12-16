module
public import P.Framework.DyadicCycleBound.ParameterChoices.ChoiceSuccLeSucc

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.Choice
open LogImpl hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Fintype (card)

variable {k : FrameElimCondition} {k4 : PreData} {P : PowBoundAddBoundLamSqLeData} {g : TacticDataInProof} (h : Choice k k4 P g)
include h

section
variable (ε ψ cn)

theorem mvPolynomialCard_9 : mvPolynomialInProof_6 (card (P.matrixLst k ε ψ cn).matrixSubmodule) (P.b + g.p) := by
  simp only [MatrixSubmoduleSrcData.matrixSubmodule, Fintype.card_prod, Fintype.card_fin]
  exact mvPolynomialInProof_6.mul h.finrankEqSubmodule.H.up h.finrankEqSubmodule.π.up
theorem mvPolynomialCard_8 : mvPolynomialInProof_6 (card (P.matrixLst k ε ψ cn).matrixSubmodule_4) (g.R + 2) := by
  simp only [MatrixSubmoduleSrcData.matrixSubmodule_4, Fintype.card_sum, Fintype.card_fin]
  exact (mvPolynomialInProof_6.add h.finrankEqSubmodule.ratFuncSubmodule.up (mvPolynomialInProof_6.add h.finrankEqSubmodule.SubmoduleMatrixCondition.up h.finrankEqSubmodule.matrixInProof_10.up)).mono (by omega)
omit h in
theorem cardEqPow_14 : card (P.matrixLst k ε ψ cn).subalgebraValuationSubring = P.H * (P.π * 2 ^ P.l) := by
  simp only [MatrixSubmoduleSrcData.subalgebraValuationSubring, Fintype.card_prod, Fintype.card_fin, cardEqPow_9]
theorem mvPolynomialCard_13 : mvPolynomialInProof_6 (card (P.matrixLst k ε ψ cn).subalgebraValuationSubring) (g.Ω + 10 * g.ζ) := by
  rw [cardEqPow_14]
  choiceInProof_2 h
  submoduleMembership_14 h
theorem cardMatrixLst : idealMvPolynomial_2 (card (P.matrixLst k ε ψ cn).subalgebraValuationSubring) (g.Ω + 9 * g.ζ + g.ν) := by
  rw [cardEqPow_14]
  choiceInProof_2 h
  have hb : idealMvPolynomial_2 P.H (P.b - 1) := by
    have := h.finrankEqSubmodule.H
    unfold LogCondition_8 at this; unfold idealMvPolynomial_2
    have hb1 : 1 ≤ P.b := by topSetoid h
    obtain ⟨c, hc⟩ : ∃ c, P.b = c + 1 := ⟨P.b - 1, by omega⟩
    rw [hc, pow_succ] at this; rw [hc]; simp only [Nat.add_sub_cancel]
    have : 1 ≤ 2 ^ c := Nat.one_le_two_pow
    omega
  choiceInProof_3 h
theorem mvPolynomialCard_11 : mvPolynomialInProof_6 (card (P.matrixLst k ε ψ cn).valuationSubringInProof) (g.Ω + 11 * g.ζ) := by
  simp only [MatrixSubmoduleSrcData.valuationSubringInProof, MatrixSubmoduleSrcData.matrixSubmodule, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, cardEqPow_9]
  choiceInProof_2 h
  submoduleMembership_14 h
theorem mvPolynomialCard_6 : mvPolynomialInProof_6 (card (P.matrixLst k ε ψ cn).Cc) (g.p + 2 * g.τ) := by
  rw [show card (P.matrixLst k ε ψ cn).Cc = card P.TwoNegCondition * card (P.lstMvPolynomial k) + (card P.TwoNegCondition * card (P.lst k) +
      (P.π + (P.ratFuncSubmodule + (P.SubmoduleMatrixCondition * 2 + P.matrixInProof_10)))) * (2 + (P.T + P.T)) by
    simp only [MatrixSubmoduleSrcData.Cc, MatrixSubmoduleSrcData.ValuationSubringValuationCondition, MatrixSubmoduleSrcData.submoduleSubmonoidEnd, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]]
  macroIdent h
  submoduleMembership_14 h
end

omit h in
theorem frameFrameStrictBound : P.frameFrame k < P.r k k4 := by
  unfold PowBoundAddBoundLamSqLeData.r; omega

omit h in
theorem frameIdentity_9 {j : ℕ} (hj : P.frameFrame k ≤ j) : (P.frameInProof k).H j = P.h := by
  simp only [PowBoundAddBoundLamSqLeData.frameInProof, PowBoundAddBoundLamSqLeData.frameFrame, PowBoundAddBoundLamSqLeData.i₁] at hj ⊢
  have h1 : ¬ j < 1 + k.e * P.I₁ := by omega
  have h2 : ¬ j < 1 + k.e * P.I₁ + (P.H + 1) * P.k₁ k := by omega
  simp [h1, h2]

theorem frameLtPow (j : ℕ) : (P.frameInProof k).H j < 2 ^ P.w := by
  simp only [PowBoundAddBoundLamSqLeData.frameInProof]
  choiceInProof_2 h
  split_ifs
  · iBound h
  · iBound h
  · iBound h
  · iBound h

omit h in
theorem signTypeLePow (d : ℕ) (v : Fin (d + 1) → F) : |(signType_6 d v).2| ≤ ((2 ^ d : ℕ) : ℤ) := by
  simp only [signType_6]
  have h1 := Comp.powStrictBound v
  rw [pow_succ] at h1
  have h2 : ((Comp.normedFieldEqNorm v : ℕ) : ℤ) < 2 ^ d * 2 := by exact_mod_cast h1
  have h3 : (0 : ℤ) ≤ Comp.normedFieldEqNorm v := Nat.cast_nonneg _
  push_cast
  rw [abs_le]; constructor <;> linarith

theorem valZeroLe {φ} (hφ : ∀ v, |(φ v).2| ≤ (P.D : ℤ)) : (P.VsImpl k k4 φ).SubringLamCondition P.D 0 (P.r k k4) := by
  apply Val.SubringLamCondition.mprInProof
  · exact Val.valLo hφ (Nat.zero_le _) (by unfold PowBoundAddBoundLamSqLeData.r; omega)
  · refine Val.valLo (fun v => (signTypeLePow _ v).trans ?_) le_rfl (by unfold PowBoundAddBoundLamSqLeData.r; omega)
    exact_mod_cast (le_of_eq (h.finrankEqSubmodule.D : P.D = 2 ^ P.d).symm)

theorem cardLePow_58 (φ) : card (P.VsImpl k k4 φ).matrixInProof_55 * 2 ^ (P.VsImpl k k4 φ).a ≤ 2 ^ P.bbImpl := by
  have hr : card (P.VsImpl k k4 φ).matrixInProof_55 = P.r k k4 := by
    show card (Fin ((P.H + 1) * (P.p k k4).epImpl) ⊕ Fin (P.frameFrame k + 1)) = _
    simp only [Fintype.card_sum, Fintype.card_fin, PowBoundAddBoundLamSqLeData.r]; omega
  rw [hr]
  show P.r k k4 * 2 ^ ((8 * P.n + 8) + (P.d + 1)) ≤ 2 ^ P.bbImpl
  calc P.r k k4 * 2 ^ ((8 * P.n + 8) + (P.d + 1)) ≤ 2 ^ (12 * g.ζ) * 2 ^ ((8 * P.n + 8) + (P.d + 1)) :=
        Nat.mul_le_mul_right _ h.mvPolynomialInProof_176
    _ = 2 ^ (12 * g.ζ + ((8 * P.n + 8) + (P.d + 1))) := by rw [← pow_add]
    _ ≤ 2 ^ P.bbImpl := Nat.pow_le_pow_right (by norm_num) ?_
  rw [h.lin.bbImpl]
  choiceInProof_2 h
  iBound h

theorem mvPolynomialInProof_509 : mvPolynomialInProof_6 (P.h / P.D) (g.Ω + P.T) := by
  choiceInProof_2 h
  have := h.finrankEqSubmodule.D.lo
  submoduleMembership_14 h
theorem mvPolynomialInProof_518 : mvPolynomialInProof_6 P.bbImpl (74 * g.ζ) := by
  rw [h.lin.bbImpl]; exact h.finrankEqSubmodule.kt.up
theorem mvPolynomialInProof_600 : mvPolynomialInProof_6 (2 ^ P.bbImpl) g.Ω := by
  apply (mvPolynomialInProof_6.powLeExp_3 _).mono
  rw [h.lin.bbImpl]
  have h1 := h.sc.kt.2
  have h2 := h.sc.order.2.2.2.2.2
  omega
theorem mvPolynomialInProof_456 : mvPolynomialInProof_6 P.w (g.τ + g.ν) := by
  rw [h.lin.w]
  exact (mvPolynomialInProof_6.mul (mvPolynomialInProof_6.lamInProof_2 (mvPolynomialInProof_6.powLeExp_3 2) (by norm_num : 3 ≤ 2 ^ 2)) h.mvPolynomialInProof_158).mono (by have := h.sc.order.1; omega)

section
variable (ε ψ cn)

local macro "localMacro" : tactic => `(tactic|
  (macroIdent h
   have := h.mvPolynomialCard_9 ε ψ cn; have := h.mvPolynomialCard_8 ε ψ cn; have := h.mvPolynomialCard_13 ε ψ cn; have := h.mvPolynomialCard_11 ε ψ cn
   have := h.mvPolynomialCard_6 ε ψ cn; have := h.mvPolynomialInProof_509; have := h.mvPolynomialInProof_518; have := h.mvPolynomialInProof_600; have := h.mvPolynomialInProof_456
   have := h.mvPolynomialPre_2; have := h.mvPolynomialPre; have := h.mvPolynomialInProof_362; have := h.mvPolynomialInProof_364; have := h.mvPolynomialInProof_318; have := h.mvPolynomialInProof_176))

theorem cardLePointSubmodule : (P.k₀ + (P.H + 1) * (card (P.matrixLst k ε ψ cn).Cc + 1) +
    (k.cp * P.q ^ 2 + 1) * (card (P.matrixLst k ε ψ cn).matrixSubmodule + 1)) * P.T ^ 5 ≤ P.pointSubmodule := by
  localMacro
  iBound h
theorem pointSubmoduleBound : 20 * P.pointSubmodule * P.T ^ 4 + (P.H + 1) * ((P.p k k4).s + card (P.matrixLst k ε ψ cn).subalgebraValuationSubring) +
    10 ^ 4 * 2 ^ P.l * ((k.cp * P.q ^ 2 + P.l + P.H + 2) * card (P.matrixLst k ε ψ cn).matrixSubmodule +
      (P.l + 2) * card (P.matrixLst k ε ψ cn).matrixSubmodule_4) ≤ P.modularFormEta := by
  localMacro
  iBound h
theorem powStrictBound_26 : (10 ^ 5 * (P.modularFormEta + 2 ^ P.bbImpl) * (P.bbImpl + 1) ^ 3 + 1) * 2 ^ (P.bbImpl + P.T) + P.D < 2 ^ P.w := by
  macroIdent h
  have := h.mvPolynomialInProof_518; have := h.mvPolynomialInProof_600
  apply valuationLtOne_13
  · macroTactic
  · macroTactic_2
  · clear * - h
    have := h.sc.kt
    topSetoid h
theorem argInlEqSubmodule : 10 ^ 7 * (10 ^ 5 * (P.modularFormEta + 2 ^ P.bbImpl) * (P.bbImpl + 1) ^ 4 +
    P.r k k4 * (P.T + P.r k k4 + 1) * (P.w + P.r k k4 + 1) + P.h₀ + card (P.matrixLst k ε ψ cn).valuationSubringInProof + P.T) ≤ P.y := by
  localMacro
  iBound h
theorem pointSubmoduleLeMatrix : 3 * P.pointSubmodule * P.T ^ 2 + (P.H + 1) * (P.p k k4).α + P.T ≤ 2 ^ (P.l + 1) * P.matrixInProof_10 := by
  macroIdent h
  have := h.mvPolynomialInProof_318
  iBound h
theorem cardBound_208 : (P.k₀ + card (P.matrixLst k ε ψ cn).matrixSubmodule_4 * 2 ^ (P.l + 1) + card (P.matrixLst k ε ψ cn).matrixSubmodule * 2 ^ P.l) * 2 ^ P.T ≤
    P.g := by
  localMacro
  iBound h
theorem cardBound_160 : card P.TwoNegCondition * (card (P.lst k) * 2 ^ (P.l + 1) + P.preInProof k) * 2 ^ P.T + P.m₃ ≤ P.m₁ := by
  macroIdent h
  iBound h
theorem addBound_303 : (P.H + 3) * (P.g + P.m₁) ≤ P.c := by
  choiceInProof_2 h
  iBound h
theorem preBound : ((P.pre k).S + (P.pre k).cm + (P.p k k4).cm) * 2 ^ P.T + P.h / P.D + 1 ≤ P.m₃ := by
  macroIdent h
  have := h.mvPolynomialPre_2; have := h.mvPolynomialPre; have := h.mvPolynomialInProof_362; have := h.mvPolynomialInProof_509
  iBound h
theorem addBound_290 : (P.H + 4) * (P.g + P.m₃) + P.s ≤ P.h := by
  choiceInProof_2 h
  have hh : idealMvPolynomial_2 P.h (g.Ω + 22 * g.ζ + P.T) := by
    unfold idealMvPolynomial_2; rw [h.h, (h.finrankEqSubmodule.h₀ : P.h₀ = _), ← pow_add]; omega
  iBound h
theorem cardLePow_42 : 64 * P.r k k4 * 2 ^ (card (P.matrixLst k ε ψ cn).matrixSubmodule * 2 ^ P.l * 2 ^ P.T) ≤ 2 ^ P.s := by
  localMacro
  apply xLeY (mvPolynomialInProof_6.mul (mvPolynomialInProof_6.mul (mvPolynomialInProof_6.lamInProof_2 (mvPolynomialInProof_6.powLeExp_3 6) (by norm_num)) h.mvPolynomialInProof_176) (mvPolynomialInProof_6.powLeExp_3 _)) (idealMvPolynomial_2.powLeExp_3 _)
  iBound h
theorem cardLtPow : 4 * P.r k k4 * (2 * (P.D * P.h) + 1) ^ P.r k k4 *
    2 ^ ((P.k₀ + card (P.matrixLst k ε ψ cn).matrixSubmodule_4 * 2 ^ (P.l + 1)) * 2 ^ P.T) *
    (P.h + P.r k k4 + card (P.matrixLst k ε ψ cn).matrixSubmodule * 2 ^ P.l * 2 ^ P.T + 9) < 2 ^ P.Δ := by
  localMacro
  have hD : mvPolynomialInProof_6 (2 * (P.D * P.h) + 1) P.w := by submoduleMembership_14 h
  have hc : mvPolynomialInProof_6 (P.h + P.r k k4 + card (P.matrixLst k ε ψ cn).matrixSubmodule * 2 ^ P.l * 2 ^ P.T + 9) P.w := by submoduleMembership_14 h
  apply valuationLtOne_13 (mvPolynomialInProof_6.mul (mvPolynomialInProof_6.mul (mvPolynomialInProof_6.mul (mvPolynomialInProof_6.mul (mvPolynomialInProof_6.lamInProof_2 (mvPolynomialInProof_6.powLeExp_3 2) (by norm_num)) h.mvPolynomialInProof_176) (mvPolynomialInProof_6.pow hD _))
    (mvPolynomialInProof_6.powLeExp_3 _)) hc) (idealMvPolynomial_2.powLeExp_3 _)
  iBound h
end

theorem matrixLstFrame (ε ψ cn φ) (hφ : ∀ v, |(φ v).2| ≤ (P.D : ℤ)) : ValFrameCellsData (P.matrixLst k ε ψ cn) (P.VsImpl k k4 φ) (P.frameInProof k) (P.p k k4) P.y
    (k.e * P.I₁) (P.k₁ k) (P.r k k4) P.h P.h₀ P.pointSubmodule (k.cp * P.q ^ 2) P.c₁ P.c ((P.pre k).S + (P.pre k).cm) (P.preInProof k)
    P.g P.m₁ P.m₃ P.bbImpl P.w P.modularFormEta := by
  exact {
    hr := rfl
    hh := h.h
    H0 := by simp [PowBoundAddBoundLamSqLeData.frameInProof]
    H1 := frameIdentity_9 (by simp [PowBoundAddBoundLamSqLeData.frameFrame, PowBoundAddBoundLamSqLeData.i₁])
    H2 := frameIdentity_9 (by unfold PowBoundAddBoundLamSqLeData.r; omega)
    Hw := h.frameLtPow
    ok := h.valZeroLe hφ
    b1Impl := h.cardLePow_58 φ
    b2Impl := valuationLtOne_13 (mvPolynomialInProof_6.mul mvPolynomialInProof_6.starIdentity h.finrankEqSubmodule.D.up) (idealMvPolynomial_2.powLeExp_3 _) (by have := h.sc.kt; topSetoid h)
    cells := h.addLePow_2
    powerSeries := h.powerSeries
    traceEnd := h.powerSeriesCardLe
    x1 := h.cardLePointSubmodule ε ψ cn
    x2Impl := h.pointSubmoduleLePow
    faces := xLeY h.mvPolynomialInProof_348 (h.cardMatrixLst ε ψ cn) (by omega)
    size := h.pointSubmoduleBound ε ψ cn
    w1Impl := h.powStrictBound_26
    inlGt := h.argInlEqSubmodule ε ψ cn
    hPowLeMatrix := h.pointSubmoduleLeMatrix
    c1 := xLeY (mvPolynomialInProof_6.add h.mvPolynomialInProof_509 mvPolynomialInProof_6.ackMembership) h.finrankEqSubmodule.c₁.lo (by topSetoid h)
    g1 := h.cardBound_208 ε ψ cn
    hCardBound_3 := h.cardBound_160
    hAddLeC := h.addBound_303
    hFrameBound_2 := h.preBound
    hFrameLeH := h.addBound_290
    acc := h.cardLePow_42 ε ψ cn
    mvPolynomialInProof_4 := h.cardLtPow ε ψ cn }

end ArithmeticProofFramework.DyadicCycleBound.Choice
