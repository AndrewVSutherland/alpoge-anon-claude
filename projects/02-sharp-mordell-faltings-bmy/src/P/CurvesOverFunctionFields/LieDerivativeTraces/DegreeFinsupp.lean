import P.CurvesOverFunctionFields.LieDerivativeTraces.Matrix
import P.CurvesOverFunctionFields.AdelicNormedSpaces.ValuationIdentityIdentity

noncomputable section

namespace Arithmetic.FunctionFieldCurves.Height

open Module
open scoped NNReal Classical

namespace MulCSpanSingletonEqMapTheory

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F]

theorem linearMapEqAdd_2 (hc : CardInjectiveSupportMonomialPrimes) (X : Frame Ω F) (c n : ℤ) {s : F} (hs0 : s ≠ 0) :
    (X.R n 0).map (LinearMap.mul Ω F s) = X.R (c + n) (-(evalLePow Ω s + c • X.K)) := by
  have hM := hc.unfoldVAdd
  have hI := hc.placeCondition
  have hds : ∀ P : PlaceImpl Ω F, (evalLePow Ω s + c • X.K) P = P.valuationIdentity s + c * X.K P := fun P => by
    simp [valuationIdentityIdentity_4 hc.ratFunc_4 hs0]
  ext p
  simp only [Submodule.mem_map, LinearMap.mul_apply']
  unfold Frame.R
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [hI] at hq ⊢
    intro P
    have h1 := P.algebraMapInProof_3 hM ((P.valuationIdentityIff hs0).2 le_rfl) (hq P)
    refine P.leTransInProof ?_ h1
    simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul, hds,
      add_zero, add_mul]
    omega
  · intro hp
    refine ⟨p / s, ?_, mul_div_cancel₀ p hs0⟩
    rw [hI] at hp ⊢
    intro P
    by_cases hp0 : p = 0
    · simp [hp0, PlaceImpl.inlInProof_5]
    have h1 := (P.valuationIdentityIff hp0).1 (hp P)
    refine (P.valuationIdentityIff (div_ne_zero hp0 hs0)).2 ?_
    rw [P.valuationIdentityIdentity_2 hM hp0 hs0]
    simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul, hds,
      add_zero, add_mul] at h1 ⊢
    omega

end MulCSpanSingletonEqMapTheory

open MulCSpanSingletonEqMapTheory

theorem degreeFinsupp : SchemeConditionMatrixCondition := by
  intro hc ha hb hn L Ω F _ _ _ _ _ _ t ht hg C c hc2Impl s hs hs0
  have hdl := ha.degree L Ω t ht F F F
  have hI := hc.placeCondition
  obtain ⟨E, hE⟩ : ∃ E : EqnLocallyOpensToBaseData Ω F, E = evalLePow Ω s + c • C.X.K := ⟨_, rfl⟩
  have hE0 : (0 : EqnLocallyOpensToBaseData Ω F) ≤ E := Finsupp.le_def.2 fun P => by
    have h1 := (hI Ω F _ s).1 hs P
    rw [P.valuationIdentityIff hs0] at h1
    simp only [hE, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, valuationIdentityIdentity_4 hc.ratFunc_4 hs0,
      Finsupp.coe_zero, Pi.zero_apply, add_zero] at h1 ⊢
    omega
  have hAlgebraMapIdentity_33 := hc.ratFunc_7 Ω F C.X
  have hdegImpl : E.asIdealEqP = c * (2 * genusImpl Ω F - 2) := by
    rw [hE, EqnLocallyOpensToBaseData.mLeAdd, EqnLocallyOpensToBaseData.minpolyLeNatDegree, hc.arithmeticCondition_2 Ω F s hs0, hAlgebraMapIdentity_33, zero_add]
  refine ⟨E, hE0, hdegImpl, fun n hn2 => ?_⟩
  obtain ⟨hMulC_2, -, -, -, mulC⟩ := hb L Ω F t ht hg C c hc2Impl
  obtain ⟨addGt_35, -, -, -, -⟩ := hb L Ω F t ht hg C n hn2
  obtain ⟨detLogZMod, -, -, -, -⟩ := hb L Ω F t ht hg C (c + n) (by omega)
  have hmapImpl := linearMapEqAdd_2 hc C.X c n hs0
  rw [← hE] at hmapImpl
  have hle : C.X.R (c + n) (-E) ≤ C.X.R (c + n) 0 :=
    withZeroExpLeExpLe hI (Finsupp.le_def.2 fun P => by
      have := Finsupp.le_def.1 hE0 P
      simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.coe_zero, Pi.zero_apply] at this ⊢
      omega)
  have singleCast : SubmoduleSpanCondition_2 (C.ν (c + n)) ((C.X.R n 0).map (LinearMap.mul Ω F s)) := by
    rw [hmapImpl]; exact hdl.sub _ _ _ detLogZMod hle
  have bound : ∀ b : FieldPointAbsoluteValueStrictData L t, ∀ v ∈ C.X.R c 0, ∀ q ∈ C.X.R n 0,
      C.ν (c + n) b (v * q) ≤ C.ν c b v * C.ν n b q := fun b v hvImpl q hq => (mulC n hn2 b v hvImpl q hq).1
  have pos : ∀ b : FieldPointAbsoluteValueStrictData L t, 0 < C.ν c b s := fun b => by
    obtain ⟨r, e, hspanImpl, appendInProof_8⟩ := hMulC_2.1 b
    rw [← hspanImpl] at hs
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hs
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra h
      push Not at h
      exact hs0 (by simp [h])
    rw [appendInProof_8 a]
    exact lt_of_lt_of_le (by simpa [pos_iff_ne_zero] using hi) (Finset.le_sup (Finset.mem_univ i))
  have hml := hdl.map_le (C.ν n) (C.ν (c + n)) (LinearMap.mul Ω F s) (C.X.R n 0) (fun b => C.ν c b s)
    addGt_35 singleCast pos (hdl.line (C.ν c) (C.X.R c 0) s hMulC_2 hs hs0).1
    (fun b q hq => by rw [LinearMap.mul_apply']; exact bound b s hs q hq)
  have hkerImpl : C.X.R n 0 ⊓ LinearMap.ker (LinearMap.mul Ω F s) = ⊥ := by
    rw [LinearMap.ker_eq_bot.2 (mul_right_injective₀ hs0), inf_bot_eq]
  rw [hkerImpl, (hn L Ω t ht F (C.ν n) (C.X.R n 0) 0 addGt_35).1, hmapImpl] at hml
  have hrk := hc.ratFunc_10 Ω F ((c + n) • C.X.K + -E) (by
    rw [EqnLocallyOpensToBaseData.mLeAdd, EqnLocallyOpensToBaseData.minpolyLeNatDegree, EqnLocallyOpensToBaseData.mapNegEq, hdegImpl, hAlgebraMapIdentity_33]; nlinarith)
  rw [EqnLocallyOpensToBaseData.mLeAdd, EqnLocallyOpensToBaseData.minpolyLeNatDegree, EqnLocallyOpensToBaseData.mapNegEq, hdegImpl, hAlgebraMapIdentity_33] at hrk
  have hFinrankEqGenus : (finrank Ω (C.X.R (c + n) (-E)) : ℝ) = (2 * n - 1) * (genusImpl Ω F - 1) := by
    have h2 : ((finrank Ω (C.X.R (c + n) (-E)) : ℤ) : ℝ) = ((2 * n - 1) * (genusImpl Ω F - 1) : ℤ) := by
      unfold Frame.R; rw [hrk]; ring_nf
    push_cast at h2
    exact h2
  refine ⟨?_, fun a hna => ?_⟩
  · unfold ringHomEqSupport arithmeticInProof_9
    rw [neg_zero, ← hFinrankEqGenus]
    linarith
  · have hMulC := (hn L Ω t ht F (C.ν c) (C.X.R c 0) 0 hMulC_2).2.2.2 s hs hs0
    have hsub : (Ω ∙ s) ≤ C.X.R c 0 := (Submodule.span_singleton_le_iff_mem _ _).2 hs
    have hSubmoduleEqBy_44 : SubmoduleSpanCondition_2 (C.ν (c + n)) (Submodule.map₂ (LinearMap.mul Ω F) (Ω ∙ s) (C.X.R n 0)) := by
      rw [Submodule.map₂_span_singleton_eq_map]; exact singleCast
    have ht2Impl := hdl.tensor (C.ν c) (C.ν n) (C.ν (c + n)) (LinearMap.mul Ω F) (Ω ∙ s) (C.X.R n 0) _ _
      (hdl.sub _ _ _ hMulC_2 hsub) addGt_35 hSubmoduleEqBy_44
      (fun b v hvImpl q hq => by rw [LinearMap.mul_apply']; exact bound b v (hsub hvImpl) q hq) hMulC hna
    rwa [Submodule.map₂_span_singleton_eq_map, hmapImpl, neg_add_eq_sub] at ht2Impl

end Arithmetic.FunctionFieldCurves.Height
