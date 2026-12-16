module
public import P.SmallPlaneModels.AdmissibleFamilies.ValueTriv
public import P.SmallPlaneModels.AdmissibleFamilies.SizeMaxLeJump4
public import P.SmallPlaneModels.AdmissibleFamilies.SizeMaxLePow
public import P.SmallPlaneModels.AdmissibleFamilies.Trans
public import P.SmallPlaneModels.AdmissibleFamilies.ExistsValue

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open Arithmetic.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

namespace PairHeightOneSpectrumRangeLaData

variable {s : BasisBranchData} {d : ℕ} {la : s.σ.Γ → TendstoFinsetSumCondition s.σ.g d} {X : BaseRedAlgebraMapOnFunData s.σ.g d}
  {e : Fin (corollariesLogCotangent s.σ.g d) → X.K} {C : PairHeightOneSpectrumRangeLaData la X e} {J : ℝ} {G : ℕ → ℕ} {b : ℕ}

private theorem sizeMaxLePow_8 {H : ℕ → ℕ} (hH : ValuationCondition H) {i : ℕ} {A : s.σ.Γ} {N : X.F[X][Y]} {u : X.K}
    (hE : (sizeMax X.F J).finsuppEqAdd.size (C.G A) ≤ H^[i] b) (hN : C.DegreeLtDegreeAevalAevalReduction A N u)
    (hu : C.PolyCondition J A (H^[i] b) u) : (sizeMax X.F J).finsuppEqAdd.size N ≤ H^[i + 60] b := by
  have hdegImpl : N.degree < (C.G A).natDegree := by
    rw [(C.rangeInProof A).natDegreeEqDegree s.σ.two_le]
    exact hN.degree_lt
  have hu' : SizeMaxSizeCondition X.F J (C.toAffinePoint_4 A) (C.toAffinePoint_5 A) (H^[i] b)
      (aevalAeval (C.toAffinePoint_4 A) (C.toAffinePoint_5 A) N) := by
    rw [hN.eq]
    exact hu
  exact TranscendentalTranscendentalMonic.sizeMaxLePow_3 hH (C.rangeInProof A).fieldIdentity_2 hE hdegImpl hu'

variable (hG : ValuationCondition G) (hs : s.SizePolyCentreClassesData b) (h : C.ValuationFilterCondition_3 J b)
  {A B : s.σ.Γ} {P : ModelMvPolynomialDualIsHomogeneous X.F} (hP : C.NumDenNEqReductionData A B P)
include hG hs h

omit hs in
theorem ValuationFilterCondition_3.sizeMaxLeJump_8 {N : X.F[X][Y]} {u : X.K} (hN : C.DegreeLtDegreeAevalAevalReduction A N u) (hu : C.PolyCondition J A b u) :
    (sizeMax X.F J).finsuppEqAdd.size N ≤ jump G b :=
  hG.xLeEffectiveForm (n := 0 + 60) (by norm_num) (sizeMaxLePow_8 hG (i := 0) (h.kerEqIdeal A) hN hu)

include hP

omit hs in
theorem ValuationFilterCondition_3.sizeMaxLeJump_3 : (sizeMax X.F J).finsuppEqAdd.size P.num ≤ jump^[2] G b := by
  have hH := hG.valuationConditionEffectiveForm 1
  have h1 : C.PolyCondition J A ((jump^[1] G)^[1] b) (C.existsIsRelPrimePderiv A) := h.existsIsRelPrimePderiv hG A A
  have h0 : C.PolyCondition J A ((jump^[1] G)^[1] b) (C.arithmeticInProof_58 A B 1) := (h.ratio A B 1).mono (hH.lamInProof_2 1 le_rfl)
  have hE : (sizeMax X.F J).finsuppEqAdd.size (C.G A) ≤ (jump^[1] G)^[2] b := hH.lamInProof_2 2 (h.kerEqIdeal A)
  exact hG.xLeEffectiveForm_3 (k := 1) (n := 2 + 60) (by norm_num)
    (sizeMaxLePow_8 hH hE hP.num (SizeMaxSizeCondition.mul hH h0 h1))

omit hs in
theorem ValuationFilterCondition_3.sizeMaxLeJump_6 : (sizeMax X.F J).finsuppEqAdd.size P.den ≤ jump^[2] G b := by
  have hH := hG.valuationConditionEffectiveForm 1
  have h1 : C.PolyCondition J A ((jump^[1] G)^[1] b) (C.existsIsRelPrimePderiv A) := h.existsIsRelPrimePderiv hG A A
  have h0 : C.PolyCondition J A ((jump^[1] G)^[1] b) (C.arithmeticInProof_58 A B 0) := (h.ratio A B 0).mono (hH.lamInProof_2 1 le_rfl)
  have hE : (sizeMax X.F J).finsuppEqAdd.size (C.G A) ≤ (jump^[1] G)^[2] b := hH.lamInProof_2 2 (h.kerEqIdeal A)
  exact hG.xLeEffectiveForm_3 (k := 1) (n := 2 + 60) (by norm_num)
    (sizeMaxLePow_8 hH hE hP.den (SizeMaxSizeCondition.mul hH h0 h1))

theorem ValuationFilterCondition_3.sizeMaxLeJump_2 : (sizeMax X.F J).starRingEndEqPadicAlgCl.size P.n ≤ jump G b := by
  rw [hP.n_eq]
  have hpd : s.σ.irredInProof ≤ G^[0 + 3] b := hs.model.powBoundInProof_39 (i := 0) hG
  have hE : (sizeMax X.F J).finsuppEqAdd.size (C.G A) ≤ G^[3] b := hG.lamInProof_2 3 (h.kerEqIdeal A)
  have hd : (sizeMax X.F J).starRingEndEqPadicAlgCl.size (C.metricStrictBound A) ≤ G^[3 + 9] b := (sizeMax X.F J).sizeLePow_22 hG hpd hE
  have hk : s.reductionInProof ≤ G^[3 + 9] b := hG.up (hs.powBoundInProof_485 (i := 0) hG) (by norm_num)
  exact hG.xLeEffectiveForm (n := 3 + 9 + 1) (by norm_num) ((sizeMax X.F J).starRingEndEqPadicAlgCl.derivIdealSheafIterate_pow_le hG hd hk)

theorem ValuationFilterCondition_3.sizeMaxLeJump_7 : (sizeMax X.F J).finsuppEqAdd.size P.hSizeLeN_2 ≤ jump^[2] G b := by
  have hH := hG.valuationConditionEffectiveForm 1
  have hn : (sizeMax X.F J).starRingEndEqPadicAlgCl.size P.n ≤ (jump^[1] G)^[1] b := h.sizeMaxLeJump_2 hG hs hP
  have hx : C.PolyCondition J A ((jump^[1] G)^[0 + 1] b) (C.toAffinePoint_4 A) := SizeMaxSizeCondition.left hH
  have ha := SizeMaxSizeCondition.aeval hH hx hn
  have hpd : s.σ.irredInProof ≤ (jump^[1] G)^[1] b :=
    hG.xLeEffectiveForm (n := 0 + 3) (by norm_num) (hs.model.powBoundInProof_39 (i := 0) hG)
  have h1 : C.PolyCondition J A ((jump^[1] G)^[1] b) (C.existsIsRelPrimePderiv A) := h.existsIsRelPrimePderiv hG A A
  have hp := SizeMaxSizeCondition.pow hH h1 hpd
  have hq := SizeMaxSizeCondition.evalLePow hH ha (hp.up hH (by norm_num))
  have hE : (sizeMax X.F J).finsuppEqAdd.size (C.G A) ≤ (jump^[1] G)^[1 + 5 + 1] b := hH.lamInProof_2 _ (h.kerEqIdeal A)
  exact hG.xLeEffectiveForm_3 (k := 1) (n := 1 + 5 + 1 + 60) (by norm_num) (sizeMaxLePow_8 hH hE hP.polar hq)

theorem ValuationFilterCondition_3.sizeMaxLeJump_10 : (sizeMax X.F J).finsuppEqAdd.size P.χ ≤ jump^[3] G b := by
  rw [hP.eqn]
  have hH := hG.valuationConditionEffectiveForm 2
  have hjb : jump G b ≤ (jump^[2] G)^[1] b := hG.xLeEffectiveForm_2 (k := 1) le_rfl (by norm_num)
  have hpd : s.σ.irredInProof ≤ (jump^[2] G)^[1] b :=
    (hG.xLeEffectiveForm (n := 0 + 3) (by norm_num) (hs.model.powBoundInProof_39 (i := 0) hG)).trans hjb
  have h0 : C.PolyCondition J A ((jump^[2] G)^[1] b) (C.arithmeticInProof_58 A B 0) := (h.ratio A B 0).mono (hH.lamInProof_2 1 le_rfl)
  have h1 : C.PolyCondition J A ((jump^[2] G)^[1 + 1] b) (C.existsIsRelPrimePderiv B) := (h.existsIsRelPrimePderiv hG A B).mono (hjb.trans (hH.up le_rfl (by norm_num)))
  have hu : C.PolyCondition J A ((jump^[2] G)^[1 + 1 + 1] b) (C.arithmeticInProof_65 A B) :=
    SizeMaxSizeCondition.mul hH (SizeMaxSizeCondition.pow hH h0 hpd) h1
  have hb : b ≤ (jump^[2] G)^[3] b := hH.lamInProof_2 3 le_rfl
  have hc := ValuationFilterCondition_3.sizeMaxLeJump hG (hs.mono hb) (h.mono hb) (.inl A) hu (C.fieldIdentityInl_3 A B).1
  exact hG.xLeEffectiveForm_3 (k := 2) (n := 3 + 1) (by norm_num) (hG.xLeEffectiveForm_4 (k := 2) le_rfl hc)

theorem ValuationFilterCondition_3.sizeMaxLeJump_5 : (sizeMax X.F J).starRingEndEqPadicAlgCl.size (P.lcInvCoeff ^ s.reductionInProof) ≤ jump^[4] G b := by
  have hH := hG.valuationConditionEffectiveForm 3
  have hχ : (sizeMax X.F J).finsuppEqAdd.size P.χ ≤ (jump^[3] G)^[1] b := h.sizeMaxLeJump_10 hG hs hP
  have hc0 : (sizeMax X.F J).starRingEndEqPadicAlgCl.size (P.χ.coeff 0) ≤ (jump^[3] G)^[1 + 1] b :=
    (sizeMax X.F J).starRingEndEqPadicAlgCl.aevalIdentityLeMax hH hχ 0
  have hc : (sizeMax X.F J).size P.lcInv ≤ (jump^[3] G)^[1 + 1 + 1] b := by
    rw [hP.lcInv, PairHeightOneSpectrumRangeLaData.coeffInProof_15, sizeMaxIdentity, ← hP.eqn]
    exact (sizeMax X.F J).aevalIdentityLeMax hH hc0 _
  have hm : (sizeMax X.F J).starRingEndEqPadicAlgCl.size P.lcInvCoeff ≤ (jump^[3] G)^[3 + 1] b :=
    (sizeMax X.F J).starRingEndEqPadicAlgCl.mulLeMax hH ((sizeMax X.F J).sizeLePow_2 hH hc) (hc0.trans (hH.up le_rfl (by norm_num)))
  have hk : s.reductionInProof ≤ (jump^[3] G)^[3 + 1] b :=
    hH.up (i := 1) (hG.xLeEffectiveForm_2 (k := 1)
      (hG.xLeEffectiveForm (n := 0 + 5) (by norm_num) (hs.powBoundInProof_485 (i := 0) hG)) (by norm_num)) (by norm_num)
  exact hG.xLeEffectiveForm_3 (k := 3) (n := 3 + 1 + 1) (by norm_num) ((sizeMax X.F J).starRingEndEqPadicAlgCl.derivIdealSheafIterate_pow_le hH hm hk)

end PairHeightOneSpectrumRangeLaData

end Arithmetic.CurveReduction
