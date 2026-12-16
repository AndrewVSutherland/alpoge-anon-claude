import P.CurvesOverFunctionFields.LieDerivativeTraces.Matrix
import P.CurvesOverFunctionFields.AdelicNormedSpaces.ValuationIdentityIdentity

noncomputable section

namespace Arithmetic.FunctionFieldCurves.Height

open Module

namespace DivSubOneFinrankBotTheory

theorem finrankEqGenus_8 (hL : CardInjectiveSupportMonomialPrimes) {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F]
    (X : Frame Ω F) (hg : 2 ≤ genusImpl Ω F) {c : ℤ} (hc : 2 ≤ c) :
    (finrank Ω (X.R c 0) : ℝ) = (2 * c - 1) * ((genusImpl Ω F : ℝ) - 1) := by
  have hK := hL.ratFunc_7 Ω F X
  have hdegImpl : (c • X.K + 0).asIdealEqP = c * (2 * (genusImpl Ω F : ℤ) - 2) := by
    rw [add_zero, EqnLocallyOpensToBaseData.minpolyLeNatDegree, hK]
  have hlt : 2 * (genusImpl Ω F : ℤ) - 2 < (c • X.K + 0).asIdealEqP := by
    rw [hdegImpl]
    have : (2 : ℤ) ≤ genusImpl Ω F := by exact_mod_cast hg
    nlinarith
  have h := hL.ratFunc_10 Ω F (c • X.K + 0) hlt
  rw [hdegImpl] at h
  have h' : ((finrank Ω (X.R c 0) : ℤ) : ℝ) =
      ((c * (2 * (genusImpl Ω F : ℤ) - 2) + 1 - genusImpl Ω F : ℤ) : ℝ) := by
    rw [← h]; rfl
  push_cast at h'
  rw [h']
  ring

end DivSubOneFinrankBotTheory

theorem finrankGenus : ArithmeticCondition_41 := by
  intro hL hA hB hM L Ω F _ _ _ _ _ _ t ht hg C c hc
  have hr := DivSubOneFinrankBotTheory.finrankEqGenus_8 hL C.X hg hc
  have hpos : (0 : ℝ) < finrank Ω (C.X.R c 0) := by
    rw [hr]
    have : (2 : ℝ) ≤ genusImpl Ω F := by exact_mod_cast hg
    have : (2 : ℝ) ≤ c := by exact_mod_cast hc
    nlinarith
  have hNeInProof : C.X.R c 0 ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hpos
    simp at hpos
  obtain ⟨gam_3, -⟩ := hB L Ω F t ht hg C c hc
  obtain ⟨v, hvImpl, hv0Impl, hsmImpl⟩ := (hA.degree L Ω t ht F F F).small (C.ν c) (C.X.R c 0) 1 gam_3 hNeInProof one_pos
  refine ⟨v, hvImpl, hv0Impl, ?_⟩
  rw [← (hM L Ω F t ht hg C).2.2 c hc, ← hr]
  rw [div_sub_one hpos.ne', div_le_iff₀ hpos] at hsmImpl
  linarith

end Arithmetic.FunctionFieldCurves.Height
