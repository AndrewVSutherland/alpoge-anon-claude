import P.CanonicalClassInequality.LatticeChernInequality.StatementEqProofType
import P.CanonicalClassInequality.LatticeChernInequality.FixedDegree

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace placeInlIdentity

section
variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F] (hC : CardInjectiveSupportMonomialPrimes)
include hC

theorem valuationIdentityIdentity_48 {E : EqnLocallyOpensToBaseData Ω F} {a : F} (ha0 : a ≠ 0) (P : PlaceImpl Ω F) :
    P.valuationIdentity (a * P.aevalIff_4 ^ E P) = P.valuationIdentity a + E P := by
  rw [hC.unfoldVAdd Ω F P _ _ ha0 (zpow_ne_zero _ (P.aevalIffNeZero hC.ratFunc_3)),
    P.valuationIdentityIdentity hC.unfoldVAdd (P.aevalIffNeZero hC.ratFunc_3), P.evalIdentity_6 hC.ratFunc_3, mul_one]

theorem valueNonneg_3 {E : EqnLocallyOpensToBaseData Ω F} {a : F} (ha : a ∈ pImpl Ω E) (ha0 : a ≠ 0) (P : PlaceImpl Ω F) :
    0 ≤ P.valuationIdentity a + E P := by
  have h := aevalIff_24 hC ha P
  rwa [P.valuationIdentityIff (mul_ne_zero ha0 (zpow_ne_zero _ (P.aevalIffNeZero hC.ratFunc_3))),
    valuationIdentityIdentity_48 hC ha0] at h

theorem iffAlgebraMapUnfoldVAdd {E : EqnLocallyOpensToBaseData Ω F} {a : F} (ha : a ∈ pImpl Ω E) (ha0 : a ≠ 0) (P : PlaceImpl Ω F) :
    P.val (a * P.aevalIff_4 ^ E P) = 0 ↔ P.valuationIdentity a + E P ≠ 0 := by
  have hy : a * P.aevalIff_4 ^ E P ≠ 0 :=
    mul_ne_zero ha0 (zpow_ne_zero _ (P.aevalIffNeZero hC.ratFunc_3))
  have h0 := valueNonneg_3 hC ha ha0 P
  constructor
  · intro h
    have h1 := P.algebraMapInProof_8 hC.ratFunc_2 (aevalIff_24 hC ha P)
    rw [h, map_zero, sub_zero, P.valuationIdentityIff hy, valuationIdentityIdentity_48 hC ha0] at h1
    omega
  · intro h
    apply P.aevalEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2
    rw [map_zero, sub_zero, P.valuationIdentityIff hy, valuationIdentityIdentity_48 hC ha0]
    omega

theorem valueEqZero_2 (P : PlaceImpl Ω F) : P.val (0 : F) = 0 := by
  simpa using P.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (0 : Ω)

theorem algebraMapEqSum {ι : Type} (s : Finset ι) (c : ι → Ω) (f : ι → F) (P : PlaceImpl Ω F)
    (hf : ∀ i ∈ s, P.oneLeFinrank 0 (f i)) :
    P.oneLeFinrank 0 (∑ i ∈ s, algebraMap Ω F (c i) * f i) ∧
      P.val (∑ i ∈ s, algebraMap Ω F (c i) * f i) = ∑ i ∈ s, c i * P.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using P.inlInProof_5 0, by simpa using valueEqZero_2 hC P⟩
  | insert j s hj ih =>
    obtain ⟨hg, hvImpl⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hFEqMvPolynomial := hf j (Finset.mem_insert_self j s)
    have hm : P.oneLeFinrank 0 (algebraMap Ω F (c j) * f j) := by
      simpa using P.algebraMapInProof_3 hC.unfoldVAdd (P.algebraMapInProof_4 hC.ratFunc (c j)) hFEqMvPolynomial
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    refine ⟨hC.addValuationWithTop Ω F P 0 _ _ hm hg, ?_⟩
    rw [P.addNePadicValRat hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 hm hg, hvImpl,
      P.algebraMapInProof_2 hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (P.algebraMapInProof_4 hC.ratFunc (c j)) hFEqMvPolynomial,
      P.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2]

theorem supportIffAevalIff {E : EqnLocallyOpensToBaseData Ω F} {a : F} (ha : a ∈ pImpl Ω E) (ha0 : a ≠ 0) (P : PlaceImpl Ω F) :
    P ∈ (evalLePow Ω a + E).support ↔ P.val (a * P.aevalIff_4 ^ E P) = 0 := by
  rw [Finsupp.mem_support_iff, Finsupp.add_apply, valuationIdentityIdentity_4 hC.ratFunc_4 ha0,
    iffAlgebraMapUnfoldVAdd hC ha ha0]

end

section
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F]

variable (Ω) in
def gramEqDet (S : Finset F) (l : S → L) : F := ∑ i : S, coeffEqSupport Ω (l i) * (i : F)

def inlIdentity (S : Finset F) (P : PlaceImpl Ω F) (i : S) : Ω := P.val ((i : F) * P.aevalIff_4 ^ natDegreeBound Ω S P)

omit [IrreducibleSubmoduleCondition Ω F] in
theorem addMemIcc {S : Finset F} (hS : ∀ s ∈ S, s ∈ pImpl Ω (natDegreeBound Ω S)) (l : S → L) :
    gramEqDet Ω S l ∈ pImpl Ω (natDegreeBound Ω S) := by
  refine Submodule.sum_mem _ fun i _ => ?_
  show algebraMap Ω F (algebraMap L Ω (l i)) * (i : F) ∈ pImpl Ω (natDegreeBound Ω S)
  rw [← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (hS i i.2)

theorem aevalAevalEqAlgebraMap (hC : CardInjectiveSupportMonomialPrimes) {S : Finset F} (hS : ∀ s ∈ S, s ∈ pImpl Ω (natDegreeBound Ω S)) (l : S → L)
    (P : PlaceImpl Ω F) :
    P.val (gramEqDet Ω S l * P.aevalIff_4 ^ natDegreeBound Ω S P) = ∑ i, algebraMap L Ω (l i) * inlIdentity S P i := by
  simp only [gramEqDet, Finset.sum_mul, mul_assoc]
  exact (algebraMapEqSum hC Finset.univ (fun i => algebraMap L Ω (l i))
    (fun i : S => (i : F) * P.aevalIff_4 ^ natDegreeBound Ω S P) P fun i _ => aevalIff_24 hC (hS i i.2) P).2

omit [IrreducibleSubmoduleCondition Ω F] in
theorem detLogEqUniv {S : Finset F} (P : PlaceImpl Ω F) (h : natDegreeBound Ω S P = -low (fun s : S => (s : F)) P)
    (b : Valuation Ω ℝ≥0) :
    detLog (fun s : S => (s : F)) P b = Finset.univ.sup fun i => b (inlIdentity S P i) := by
  simp only [detLog, inlIdentity, h, zpow_neg, div_eq_mul_inv]

end

end placeInlIdentity

theorem placeInlIdentity : BaseValuationConditionCondition := by
  intro hB hAv hLe L Ω K _ _ _ _ _ t x hL hx F _ _ _ _ _ S hS hdegImpl Q hQ
  have hC := hB.1
  obtain ⟨hBallMembership, -, hValueNonneg_33⟩ := hLe Ω F
  obtain ⟨hmem, -, hRangeNotMem⟩ := hBallMembership S hS
  obtain ⟨hA1, hA2, hA3⟩ := hAv L Ω t hL S
  have := hL.isAlgClosedInProof_2
  have periodPair : ∀ P : PlaceImpl Ω F, placeInlIdentity.inlIdentity S P ≠ 0 := by
    intro P h
    obtain ⟨-, s, hs, hs0, hordImpl⟩ := hRangeNotMem P
    exact (placeInlIdentity.iffAlgebraMapUnfoldVAdd hC (hmem s hs) hs0 P).mp (congrFun h ⟨s, hs⟩) (by omega)
  obtain ⟨z0, hz0Impl, hLogEqBy_6⟩ := hA2 F (fun i : S => (i : F)) hS.evalIffFilter
  obtain ⟨analyticAtInProof, hAlgebraMapNeZero⟩ := hA1 (insert z0 Q) (by
    rw [Finset.mem_insert, not_or]; exact ⟨fun h => hz0Impl h.symm, hQ⟩)
  have hs0 : placeInlIdentity.gramEqDet Ω S analyticAtInProof ≠ 0 := by
    have := hLogEqBy_6 analyticAtInProof (hAlgebraMapNeZero z0 (Finset.mem_insert_self _ _))
    simp only [Algebra.smul_def] at this
    exact this
  have hAnalyticAtIdentity_23 := placeInlIdentity.addMemIcc hmem analyticAtInProof
  have hZ0 := placeInlIdentity.supportIffAevalIff hC hAnalyticAtIdentity_23 hs0
  obtain ⟨BinaryPolynomialImpl, hP2⟩ : (evalLePow Ω (placeInlIdentity.gramEqDet Ω S analyticAtInProof) + natDegreeBound Ω S).support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, Finsupp.support_eq_empty]
    intro h
    have h1 := congrArg EqnLocallyOpensToBaseData.asIdealEqP h
    have h0 : EqnLocallyOpensToBaseData.asIdealEqP (0 : EqnLocallyOpensToBaseData Ω F) = 0 := by simp [EqnLocallyOpensToBaseData.asIdealEqP]
    rw [EqnLocallyOpensToBaseData.mLeAdd, hC.arithmeticCondition_2 Ω F _ hs0, h0] at h1
    omega
  have := hC.ratFunc_8 Ω F
  obtain ⟨colIdentityMemValuationSubring, hP1⟩ := Infinite.exists_notMem_finset (evalLePow Ω (placeInlIdentity.gramEqDet Ω S analyticAtInProof) + natDegreeBound Ω S).support
  have hAlgebraMapDistinct_30 : ∑ i, algebraMap L Ω (analyticAtInProof i) * placeInlIdentity.inlIdentity S colIdentityMemValuationSubring i ≠ 0 := by
    rw [← placeInlIdentity.aevalAevalEqAlgebraMap hC hmem analyticAtInProof colIdentityMemValuationSubring]
    exact fun h => hP1 ((hZ0 colIdentityMemValuationSubring).mpr h)
  obtain ⟨-, IsNoetherianRingIsAlgebraicCondition, hAevalNeZero_4, hQ1Impl⟩ := hA3 (placeInlIdentity.inlIdentity S colIdentityMemValuationSubring) analyticAtInProof hAlgebraMapDistinct_30
  have hz : ∀ P : PlaceImpl Ω F, ∃ z : S → L, z ≠ 0 ∧ ∀ l : S → L, l ⬝ᵥ z ≠ 0 →
      ∑ i, algebraMap L Ω (l i) • placeInlIdentity.inlIdentity S P i ≠ 0 := fun P => hA2 Ω (placeInlIdentity.inlIdentity S P) (periodPair P)
  choose valuationSubringValuation zpowNeZero hzf using hz
  obtain ⟨l1, hl1Impl⟩ := hA1 (IsNoetherianRingIsAlgebraicCondition ∪ (evalLePow Ω (placeInlIdentity.gramEqDet Ω S analyticAtInProof) + natDegreeBound Ω S).support.image valuationSubringValuation) (by
    rw [Finset.mem_union, not_or, Finset.mem_image]
    exact ⟨hAevalNeZero_4, fun ⟨P, _, h⟩ => zpowNeZero P h⟩)
  have hV1 : ∀ P ∈ (evalLePow Ω (placeInlIdentity.gramEqDet Ω S analyticAtInProof) + natDegreeBound Ω S).support,
      ∑ i, algebraMap L Ω (l1 i) * placeInlIdentity.inlIdentity S P i ≠ 0 := fun P hP => by
    have := hzf P l1 (hl1Impl _ (Finset.mem_union_right _ (Finset.mem_image_of_mem valuationSubringValuation hP)))
    simpa only [smul_eq_mul] using this
  have hBinaryPolynomialIdentity := hV1 BinaryPolynomialImpl hP2
  have hp2 := (hA3 (placeInlIdentity.inlIdentity S BinaryPolynomialImpl) l1 hBinaryPolynomialIdentity).1
  have hcomapImpl := hQ1Impl l1 (fun z hz => hl1Impl z (Finset.mem_union_left _ hz)) _ hp2
  have hZpowNeZero := placeInlIdentity.addMemIcc hmem l1
  have hs1 : placeInlIdentity.gramEqDet Ω S l1 ≠ 0 := fun h => hBinaryPolynomialIdentity (by
    rw [← placeInlIdentity.aevalAevalEqAlgebraMap hC hmem l1 BinaryPolynomialImpl, h, zero_mul, placeInlIdentity.valueEqZero_2 hC])
  have groupInProof_3 : AlgebraMapCondition_6 Ω [-placeInlIdentity.gramEqDet Ω S analyticAtInProof / placeInlIdentity.gramEqDet Ω S l1] := by
    intro v hvImpl e he
    rw [List.mem_singleton] at hvImpl
    subst hvImpl
    have h1 : placeInlIdentity.gramEqDet Ω S analyticAtInProof = algebraMap Ω F (-e) * placeInlIdentity.gramEqDet Ω S l1 := by
      rw [map_neg, ← he, neg_div, neg_neg, div_mul_cancel₀ _ hs1]
    have h2 := (hZ0 BinaryPolynomialImpl).mp hP2
    rw [h1, mul_assoc, BinaryPolynomialImpl.algebraMapInProof_2 hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2
      (BinaryPolynomialImpl.algebraMapInProof_4 hC.ratFunc _) (aevalIff_24 hC hZpowNeZero BinaryPolynomialImpl),
      BinaryPolynomialImpl.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2, placeInlIdentity.aevalAevalEqAlgebraMap hC hmem l1 BinaryPolynomialImpl] at h2
    rcases mul_eq_zero.mp h2 with h3 | h3
    · rw [neg_eq_zero.mp h3, map_zero, div_eq_zero_iff] at he
      rcases he with h4 | h4
      · exact hs0 (neg_eq_zero.mp h4)
      · exact hs1 h4
    · exact hBinaryPolynomialIdentity h3
  have hcrImpl := Set.Finite.preimage (f := algebraMap L Ω)
    (fun _ _ _ _ h => (algebraMap L Ω).injective h) (hValueNonneg_33 _ groupInProof_3).1
  have hfin := ((hcomapImpl.union hcrImpl).union
    (Q.image fun z => -(analyticAtInProof ⬝ᵥ z) / (l1 ⬝ᵥ z)).finite_toSet).union (Set.finite_singleton 0)
  obtain ⟨c, hc⟩ := hfin.exists_notMem
  simp only [Set.mem_union, not_or, Set.mem_singleton_iff] at hc
  obtain ⟨⟨⟨hZpowNeZero_3, hZpowNeZero_2⟩, hBoundedDegreeIdentity_3⟩, hc0⟩ := hc
  have hsplit : ∀ P : PlaceImpl Ω F,
      P.val (placeInlIdentity.gramEqDet Ω S (fun i => analyticAtInProof i + c * l1 i) * P.aevalIff_4 ^ natDegreeBound Ω S P) =
        P.val (placeInlIdentity.gramEqDet Ω S analyticAtInProof * P.aevalIff_4 ^ natDegreeBound Ω S P) +
          algebraMap L Ω c * P.val (placeInlIdentity.gramEqDet Ω S l1 * P.aevalIff_4 ^ natDegreeBound Ω S P) := by
    intro P
    simp only [placeInlIdentity.aevalAevalEqAlgebraMap hC hmem, map_add, map_mul, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum, mul_assoc]
  have hsum : placeInlIdentity.gramEqDet Ω S (fun i => analyticAtInProof i + c * l1 i) =
      placeInlIdentity.gramEqDet Ω S analyticAtInProof + algebraMap Ω F (algebraMap L Ω c) * placeInlIdentity.gramEqDet Ω S l1 := by
    simp only [placeInlIdentity.gramEqDet, coeffEqSupport, map_add, map_mul, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum, mul_assoc]
  have ha0 : placeInlIdentity.gramEqDet Ω S (fun i => analyticAtInProof i + c * l1 i) ≠ 0 := by
    intro h
    have h1 := hsplit BinaryPolynomialImpl
    rw [h, zero_mul, placeInlIdentity.valueEqZero_2 hC, (hZ0 BinaryPolynomialImpl).mp hP2, zero_add,
      placeInlIdentity.aevalAevalEqAlgebraMap hC hmem l1 BinaryPolynomialImpl] at h1
    exact mul_ne_zero ((map_ne_zero _).mpr hc0) hBinaryPolynomialIdentity h1.symm
  have ham := placeInlIdentity.addMemIcc hmem (fun i => analyticAtInProof i + c * l1 i)
  refine ⟨fun i => analyticAtInProof i + c * l1 i, placeInlIdentity.gramEqDet Ω S (fun i => analyticAtInProof i + c * l1 i),
    (evalLePow Ω (placeInlIdentity.gramEqDet Ω S (fun i => analyticAtInProof i + c * l1 i)) + natDegreeBound Ω S).support, ?_, rfl, ?_, ?_⟩
  ·
    intro z hz h
    have hElim : (fun i => analyticAtInProof i + c * l1 i) ⬝ᵥ z = analyticAtInProof ⬝ᵥ z + c * (l1 ⬝ᵥ z) := by
      simp only [dotProduct, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    rw [hElim] at h
    have h0 := hAlgebraMapNeZero z (Finset.mem_insert_of_mem hz)
    by_cases h1 : l1 ⬝ᵥ z = 0
    · rw [h1, mul_zero, add_zero] at h
      exact h0 h
    · apply hBoundedDegreeIdentity_3
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨z, hz, ?_⟩
      rw [div_eq_iff h1]
      linear_combination -h
  ·
    refine ⟨ha0, ⟨_, rfl⟩, ?_⟩
    ext P
    have hcoImpl : (evalLePow Ω (placeInlIdentity.gramEqDet Ω S (fun i => analyticAtInProof i + c * l1 i)) + natDegreeBound Ω S) P =
        P.valuationIdentity (placeInlIdentity.gramEqDet Ω S (fun i => analyticAtInProof i + c * l1 i)) + natDegreeBound Ω S P := by
      rw [Finsupp.add_apply, valuationIdentityIdentity_4 hC.ratFunc_4 ha0]
    have hn := placeInlIdentity.valueNonneg_3 hC ham ha0 P
    have hle : P.valuationIdentity (placeInlIdentity.gramEqDet Ω S (fun i => analyticAtInProof i + c * l1 i)) + natDegreeBound Ω S P ≤ 1 := by
      by_contra hgt
      by_cases h1 : P.val (placeInlIdentity.gramEqDet Ω S l1 * P.aevalIff_4 ^ natDegreeBound Ω S P) = 0
      · have hP : P ∉ (evalLePow Ω (placeInlIdentity.gramEqDet Ω S analyticAtInProof) + natDegreeBound Ω S).support := fun hP =>
          hV1 P hP (by rw [← placeInlIdentity.aevalAevalEqAlgebraMap hC hmem l1 P]; exact h1)
        have h0 : P.val (placeInlIdentity.gramEqDet Ω S analyticAtInProof * P.aevalIff_4 ^ natDegreeBound Ω S P) ≠ 0 := fun h =>
          hP ((hZ0 P).mpr h)
        have h2 := hsplit P
        rw [h1, mul_zero, add_zero] at h2
        have h3 := (placeInlIdentity.iffAlgebraMapUnfoldVAdd hC ham ha0 P).mpr (by omega)
        rw [h2] at h3
        exact h0 h3
      · have hValuationIdentityIdentity_54 : P.valuationIdentity (placeInlIdentity.gramEqDet Ω S l1) + natDegreeBound Ω S P = 0 := by
          by_contra h
          exact h1 ((placeInlIdentity.iffAlgebraMapUnfoldVAdd hC hZpowNeZero hs1 P).mpr h)
        have hdc : placeInlIdentity.gramEqDet Ω S l1 * (placeInlIdentity.gramEqDet Ω S analyticAtInProof / placeInlIdentity.gramEqDet Ω S l1) =
            placeInlIdentity.gramEqDet Ω S analyticAtInProof := mul_div_cancel₀ _ hs1
        have hu : placeInlIdentity.gramEqDet Ω S (fun i => analyticAtInProof i + c * l1 i) = -placeInlIdentity.gramEqDet Ω S l1 *
            (-placeInlIdentity.gramEqDet Ω S analyticAtInProof / placeInlIdentity.gramEqDet Ω S l1 - algebraMap Ω F (algebraMap L Ω c)) := by
          rw [hsum]
          linear_combination -hdc
        have hNeInProof : -placeInlIdentity.gramEqDet Ω S analyticAtInProof / placeInlIdentity.gramEqDet Ω S l1 -
            algebraMap Ω F (algebraMap L Ω c) ≠ 0 := by
          intro h
          rw [h, mul_zero] at hu
          exact ha0 hu
        have h4 := hC.unfoldVAdd Ω F P _ _ (neg_ne_zero.mpr hs1) hNeInProof
        rw [← hu, P.valuationIdentityIdentity_6 hC.unfoldVAdd] at h4
        apply hZpowNeZero_2
        show ∃ P : PlaceImpl Ω F, 2 ≤ P.valuationIdentity (-placeInlIdentity.gramEqDet Ω S analyticAtInProof / placeInlIdentity.gramEqDet Ω S l1 -
          algebraMap Ω F (algebraMap L Ω c))
        exact ⟨P, by omega⟩
    rw [Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply, Finset.sum_ite_eq', Finsupp.mem_support_iff]
    rw [hcoImpl]
    split_ifs <;> omega
  ·
    intro b
    by_cases hb : b.1 (∑ i, algebraMap L Ω (l1 i) * placeInlIdentity.inlIdentity S BinaryPolynomialImpl i) =
        Finset.univ.sup fun i => b.1 (placeInlIdentity.inlIdentity S BinaryPolynomialImpl i)
    · refine ⟨BinaryPolynomialImpl, ?_⟩
      rw [hsplit, (hZ0 BinaryPolynomialImpl).mp hP2, zero_add, placeInlIdentity.aevalAevalEqAlgebraMap hC hmem l1 BinaryPolynomialImpl, map_mul, b.2.1 c hc0,
        one_mul, hb, placeInlIdentity.detLogEqUniv BinaryPolynomialImpl (hRangeNotMem BinaryPolynomialImpl).1]
    · refine ⟨colIdentityMemValuationSubring, ?_⟩
      rw [placeInlIdentity.aevalAevalEqAlgebraMap hC hmem _ colIdentityMemValuationSubring, placeInlIdentity.detLogEqUniv colIdentityMemValuationSubring (hRangeNotMem colIdentityMemValuationSubring).1]
      by_contra h
      exact hZpowNeZero_3 ⟨b, hb, h⟩

end Arithmetic.Parshin.LatticeChernInequality
