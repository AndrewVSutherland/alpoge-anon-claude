module
public import P.SmallPlaneModels.AdmissibleFamilies.AevalAevalPoly
public import P.SmallPlaneModels.AdmissibleFamilies.BranchValues
public import P.SmallPlaneModels.AdmissibleFamilies.SizeSizeZero
public import P.SmallPlaneModels.AdmissibleFamilies.ComputableArithmetic
public import P.SmallPlaneModels.AdmissibleFamilies.FinitePlaceLeValue2
public import P.SmallPlaneModels.AdmissibleFamilies.SizeMaxLeJump3
public import P.SmallPlaneModels.AdmissibleFamilies.CoeffConditionLeNatDegree

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open Arithmetic.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {G : ℕ → ℕ} {hT : LogConditionLeafData} {s : BasisBranchData} {d b : ℕ} {Ω : Type}

private theorem xLeJump_3 (hG : ValuationCondition G) {x k : ℕ} (hk : k ≤ 5) (hx : x ≤ jump^[k] G ((jump^[5] G)^[1] b)) :
    x ≤ jump^[6] G b :=
  hG.xLeEffectiveForm_3 (by norm_num) (hG.xLeEffectiveForm_4 hk hx)

private theorem sizeLeJump_4 {R : Type} [CommRing R] (ν : ProjectiveVarietiesCondition_2 R) (hG : ValuationCondition G) {k : ℕ} (hk : k ≤ 5) {q : R[X]}
    (hq : ν.starRingEndEqPadicAlgCl.size q ≤ jump^[k] G ((jump^[5] G)^[1] b)) : ∀ z ∈ biUnionSupport q, ν.size z ≤ jump^[6] G b := by
  rintro _ ⟨i, rfl⟩
  exact hG.xLeEffectiveForm_3 (by norm_num) (ν.aevalIdentityLeMax (hG.valuationConditionEffectiveForm 5) (hG.xLeEffectiveForm_4 hk hq) i)

private theorem sizeLeJump_3 {R : Type} [CommRing R] (ν : ProjectiveVarietiesCondition_2 R) (hG : ValuationCondition G) {k : ℕ} (hk : k ≤ 5)
    {q : R[X][Y]} (hq : ν.finsuppEqAdd.size q ≤ jump^[k] G ((jump^[5] G)^[1] b)) :
    ∀ z ∈ rangeCoeff_4 q, ν.size z ≤ jump^[6] G b := by
  rintro _ ⟨⟨i, j⟩, rfl⟩
  exact hG.xLeEffectiveForm_3 (by norm_num)
    (ν.aevalIdentityLeMax (hG.valuationConditionEffectiveForm 5) (ν.starRingEndEqPadicAlgCl.aevalIdentityLeMax (hG.valuationConditionEffectiveForm 5) (hG.xLeEffectiveForm_4 hk hq) j) i)

theorem LamLogCardBoundAdmissibleData.SizePolyCentreClassesData.finitePlaceLeValue (hG : ValuationCondition G) (hs : s.SizePolyCentreClassesData b) (hd : d ≤ b)
    {V : LamLogCardBoundAdmissibleData hT s d Ω} (hV : V.SizePolyCentreClassesData b) {t : CoreBranchComputableGtBranchData s V.SubringCarrier}
    (ht : ∀ o, (V.C o).SpecCommRingCatCondition (V.f o) (t.toFunAdditive (V.valueImpl o)))
    (hU : ∀ o, (sizeMax (V.X o).F (V.J o)).size (V.valueImpl o t.U) ≤ b) (A B : s.σ.Γ)
    (hAB : ∀ o, ∃ l ∉ (V.X o).S, (V.C o).pair l = (A, B)) :
    ∃ P : ModelMvPolynomialDualIsHomogeneous V.SubringCarrier, ∀ o, (P.toFunAdditive (V.valueImpl o)).LeadingDenominatorCondition (t.toFunAdditive (V.valueImpl o)) A B s.reductionInProof ∧
      (∀ l ∉ (V.X o).S, (V.C o).pair l = (A, B) → FinitePlace.mk l (V.valueImpl o t.U) ≤ 1 →
        ∀ z ∈ (P.toFunAdditive (V.valueImpl o)).cardLeN (t.toFunAdditive (V.valueImpl o)) A s.reductionInProof, FinitePlace.mk l z ≤ 1) ∧
      (P.toFunAdditive (V.valueImpl o)).SizePolyCentreClassesData (sizeSizeZero _) (jump^[6] G b) ∧
      ∀ z ∈ (P.toFunAdditive (V.valueImpl o)).cardLeN (t.toFunAdditive (V.valueImpl o)) A s.reductionInProof,
        (sizeMax (V.X o).F (V.J o)).size z ≤ jump^[6] G b := by
  have key : ∀ o, CoeffNatDegreeCondition (s.σ.irredInProof * s.σ.irredInProof) ((V.C o).polynomialCoeff A B) ∧
      IsCoprime ((V.C o).polynomialCoeff A B) ((V.C o).metricStrictBound A) := by
    intro o
    obtain ⟨l, hl, hp⟩ := hAB o
    have h := (V.C o).pairInProof_6 (V.admissible o) hl
    rw [hp] at h
    obtain ⟨m, n, -, hmn, hm, hn⟩ := h.coprime
    refine ⟨h.monic, ?_⟩
    rw [← Polynomial.isCoprime_map (algebraMap (V.X o).F (V.X o).existsCharZeroIsAlgClosed_2), ← hm, ← hn]
    obtain ⟨u, v, huv⟩ := hmn
    exact ⟨u.map _, v.map _, by rw [← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, huv,
      Polynomial.map_one]⟩
  obtain ⟨P, hP⟩ := V.existsValue A B (fun o => (key o).1) (fun o => (key o).2)
  obtain ⟨w, hw, hWLeD⟩ := subringInProof_31.coeffConditionLeNatDegree P.n fun o => (hP o).nonzero.lamNeZero
  let P' : ModelMvPolynomialDualIsHomogeneous V.SubringCarrier := { P with hSizeLeN_4 := w, hNBound_2 := P.n.natDegree }
  have hcan : ∀ o, (V.C o).NumDenNEqReductionData A B (P'.toFunAdditive (V.valueImpl o)) := fun o =>
    ⟨(hP o).num, (hP o).den, (hP o).n_eq, hw.map _, (hP o).polar, (hP o).eqn, (hP o).lcInv, (hP o).wronskian,
      (hP o).degree_lt, (hP o).normIdentity_2⟩
  have hb : b ≤ (jump^[5] G)^[1] b := (hG.valuationConditionEffectiveForm 5).bLePow 1 b
  have hs' : s.SizePolyCentreClassesData ((jump^[5] G)^[1] b) := hs.mono hb
  have finsuppSingle_53 : ∀ o, (V.C o).ValuationFilterCondition_3 (V.J o) ((jump^[5] G)^[1] b) := fun o => by
    rw [Function.iterate_one]
    exact SizeLeSizeAdmissibleAdmissibleData.SizePolyCentreClassesData.jumpInProof_6 hG hs hd hV.aevalAevalInProof o
  have hn : ∀ o, (sizeMax (V.X o).F (V.J o)).starRingEndEqPadicAlgCl.size (P'.toFunAdditive (V.valueImpl o)).n ≤ jump^[6] G b := fun o =>
    xLeJump_3 hG (k := 1) (by norm_num) (PairHeightOneSpectrumRangeLaData.ValuationFilterCondition_3.sizeMaxLeJump_2 hG hs' (finsuppSingle_53 o) (hcan o))
  have hnd : P.n.natDegree ≤ jump^[6] G b := subringInProof_31.valueGt.minpolyBound fun o =>
    ((sizeMax (V.X o).F (V.J o)).natDegreeLeSize _).trans (hn o)
  refine ⟨P', fun o => ⟨PairHeightOneSpectrumRangeLaData.NumDenNEqReductionData.fieldIdentityChart (hcan o) (ht o) (key o).1, fun l hl hp hU' z hz => ?_,
    ?_, fun z hz => ?_⟩⟩
  · have hf : ∀ i, V.f o i ∈ (V.X o).iffLinearIndependentSubmodule l hl i.1.1 := fun i => by
      rw [← (V.C o).matrixCardIdentity_2 (V.admissible o) hl hT]
      exact FrameFrameHeightOneSpectrumTrivData.tailGtIff.1 ((V.reduced o i.1).mem i.2) l
    have hc : (V.C o).NumDenNEqReductionData ((V.C o).pair l).1 ((V.C o).pair l).2 (P'.toFunAdditive (V.valueImpl o)) := by
      rw [hp]
      exact hcan o
    have hle := PairHeightOneSpectrumRangeLaData.NumDenNEqReductionData.finitePlaceLeOne (V.admissible o) hl hc (ht o) hf hU'
    rw [hp] at hle
    exact hle z hz
  · set ν := sizeMax (V.X o).F (V.J o)
    refine ⟨(sizeBound_24 ν _).trans
        (xLeJump_3 hG (by norm_num) (PairHeightOneSpectrumRangeLaData.ValuationFilterCondition_3.sizeMaxLeJump_3 hG (finsuppSingle_53 o) (hcan o))),
      (sizeBound_24 ν _).trans
        (xLeJump_3 hG (by norm_num) (PairHeightOneSpectrumRangeLaData.ValuationFilterCondition_3.sizeMaxLeJump_6 hG (finsuppSingle_53 o) (hcan o))),
      (sizeBound_24 ν _).trans
        (xLeJump_3 hG (by norm_num) (PairHeightOneSpectrumRangeLaData.ValuationFilterCondition_3.sizeMaxLeJump_7 hG hs' (finsuppSingle_53 o) (hcan o))),
      (sizeBound_24 ν _).trans
        (xLeJump_3 hG (by norm_num) (PairHeightOneSpectrumRangeLaData.ValuationFilterCondition_3.sizeMaxLeJump_9 hG hs' (finsuppSingle_53 o) (hcan o))),
      (sizeBound_25 ν _).trans (hn o), ?_, hnd,
      (sizeBound_25 ν _).trans
        (xLeJump_3 hG (by norm_num) (PairHeightOneSpectrumRangeLaData.ValuationFilterCondition_3.sizeMaxLeJump_12 hG hs' (finsuppSingle_53 o) (hcan o) (key o).1.orderEqLeadingCoeff)),
      (sizeBound_24 ν _).trans
        (xLeJump_3 hG (by norm_num) (PairHeightOneSpectrumRangeLaData.ValuationFilterCondition_3.sizeMaxLeJump_10 hG hs' (finsuppSingle_53 o) (hcan o))),
      sizeLeN _⟩
    rw [sizeEqNatDegree]
    exact natDegree_map_le.trans (hWLeD.trans hnd)
  · set ν := sizeMax (V.X o).F (V.J o)
    simp only [ModelMvPolynomialDualIsHomogeneous.cardLeN, Set.mem_insert_iff, Set.mem_union, Set.mem_iUnion] at hz
    rcases hz with rfl | ((((((((hz | hz) | hz) | hz) | hz) | hz) | hz) | hz) | ⟨i, hz⟩)
    · exact hG.xLeEffectiveForm_5 6 (hU o)
    · rw [(ht o).kerEqIdeal A] at hz
      exact sizeLeJump_3 ν hG (k := 0) (by norm_num) (hG.xLeEffectiveForm_5 0 ((finsuppSingle_53 o).kerEqIdeal A)) z hz
    · exact sizeLeJump_3 ν hG (by norm_num) (PairHeightOneSpectrumRangeLaData.ValuationFilterCondition_3.sizeMaxLeJump_3 hG (finsuppSingle_53 o) (hcan o)) z hz
    · exact sizeLeJump_3 ν hG (by norm_num) (PairHeightOneSpectrumRangeLaData.ValuationFilterCondition_3.sizeMaxLeJump_6 hG (finsuppSingle_53 o) (hcan o)) z hz
    · exact sizeLeJump_3 ν hG (by norm_num)
        (PairHeightOneSpectrumRangeLaData.ValuationFilterCondition_3.sizeMaxLeJump_7 hG hs' (finsuppSingle_53 o) (hcan o)) z hz
    · exact sizeLeJump_3 ν hG (by norm_num)
        (PairHeightOneSpectrumRangeLaData.ValuationFilterCondition_3.sizeMaxLeJump_9 hG hs' (finsuppSingle_53 o) (hcan o)) z hz
    · exact sizeLeJump_4 ν hG (k := 1) (by norm_num) (PairHeightOneSpectrumRangeLaData.ValuationFilterCondition_3.sizeMaxLeJump_2 hG hs' (finsuppSingle_53 o) (hcan o)) z hz
    · exact sizeLeJump_4 ν hG (by norm_num)
        (PairHeightOneSpectrumRangeLaData.ValuationFilterCondition_3.sizeMaxLeJump_12 hG hs' (finsuppSingle_53 o) (hcan o) (key o).1.orderEqLeadingCoeff) z hz
    · exact sizeLeJump_4 ν hG (by norm_num)
        (PairHeightOneSpectrumRangeLaData.ValuationFilterCondition_3.sizeMaxLeJump_5 hG hs' (finsuppSingle_53 o) (hcan o)) z hz
    · exact sizeLeJump_3 ν hG (by norm_num) (PairHeightOneSpectrumRangeLaData.ValuationFilterCondition_3.sizeMaxLeJump_11 hG hs' (finsuppSingle_53 o) (ht o)
        (fun a => (hV.basis o a).mono hb) A i) z hz

end Arithmetic.CurveReduction
