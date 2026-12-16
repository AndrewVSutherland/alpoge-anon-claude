import P.CanonicalClassInequality.LatticeChernInequality.DisjointUnion
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

set_option linter.unusedSectionVars false

section Degree

variable {L Ω Y Y' : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup Y] [Module Ω Y] [AddCommGroup Y']
  [Module Ω Y'] (hA : NormValuationMeanVData) (ht : ElimInrCondition L t)

include hA ht

theorem valueEqZero_6 : eNNRealLeBall (fun _ : FieldPointAbsoluteValueStrictData L t => (0 : ℝ)) = 0 := (hA.mean L Ω t ht).vInProof.aevalIff

theorem submoduleEqZero_2 (ν : FieldPointAbsoluteValueStrictData L t → Y → ℝ≥0) : integralIdentity_2 ν (⊥ : Submodule Ω Y) = 0 := by
  have : IsEmpty (Fin (finrank Ω (⊥ : Submodule Ω Y))) := by rw [finrank_bot]; infer_instance
  simp [integralIdentity_2, integralIdentity, valueEqZero_15, valueEqZero_6 hA ht]

theorem degreeInProof {ν : FieldPointAbsoluteValueStrictData L t → Y → ℝ≥0} {U U' : Submodule Ω Y} (h : SubmoduleSpanCondition_2 ν U) (h' : U' ≤ U) : SubmoduleSpanCondition_2 ν U' :=
  (hA.degree L Ω t ht Y Y Y).sub ν U U' h h'

theorem linearMapBound {ν : FieldPointAbsoluteValueStrictData L t → Y → ℝ≥0} {ν' : FieldPointAbsoluteValueStrictData L t → Y' → ℝ≥0} (f : Y →ₗ[Ω] Y') {U : Submodule Ω Y}
    (h : SubmoduleSpanCondition_2 ν U) (h' : SubmoduleSpanCondition_2 ν' (U.map f)) (hf : ∀ b, ∀ v ∈ U, ν' b (f v) ≤ ν b v) :
    integralIdentity_2 ν U ≤ integralIdentity_2 ν (U ⊓ LinearMap.ker f) + integralIdentity_2 ν' (U.map f) := by
  have := (hA.degree L Ω t ht Y Y' Y).map_le ν ν' f U (fun _ => 1) h h' (fun _ => one_pos)
    (by simp only [valueEqZero_15]; exact oneNeZeroMap) (by simpa using hf)
  simp only [valueEqZero_15, valueEqZero_6 hA ht] at this
  linarith

theorem submoduleEqBotIffLe {ν : FieldPointAbsoluteValueStrictData L t → Y → ℝ≥0} {ν' : FieldPointAbsoluteValueStrictData L t → Y' → ℝ≥0} (f : Y →ₗ[Ω] Y') {U : Submodule Ω Y}
    (h : SubmoduleSpanCondition_2 ν U) (h' : SubmoduleSpanCondition_2 ν' (U.map f)) (hf : ∀ b, ∀ v ∈ U, ν' b (f v) ≤ ν b v)
    (hi : ∀ v ∈ U, f v = 0 → v = 0) : integralIdentity_2 ν U ≤ integralIdentity_2 ν' (U.map f) := by
  have := linearMapBound hA ht f h h' hf
  rwa [(Submodule.eq_bot_iff (U ⊓ LinearMap.ker f)).mpr fun v hvImpl => hi v hvImpl.1 hvImpl.2, submoduleEqZero_2 hA ht, zero_add] at this

omit hA ht in
theorem CardNatAbsCondition.aIdentity {l : FieldPointAbsoluteValueStrictData L t → ℝ≥0} (h : CardNatAbsCondition l) (b : FieldPointAbsoluteValueStrictData L t) : 0 < l b := by
  obtain ⟨c, h0, e⟩ := h.1 b
  rw [← e]
  exact zero_lt_iff.mpr (by simpa using h0)

omit hA ht in
theorem mulLeTrace {J : Type} [Fintype J] {l : J → FieldPointAbsoluteValueStrictData L t → ℝ≥0} (h : ∀ j, CardNatAbsCondition (l j)) {b : FieldPointAbsoluteValueStrictData L t} {z : J → Ω}
    {r : ℝ≥0} : wittVector_3 l b z ≤ r ↔ ∀ j, b.1 (z j) ≤ l j b * r := by
  simp only [wittVector_3, Finset.sup_le_iff, Finset.mem_univ, true_implies]
  exact forall_congr' fun j => by rw [div_le_iff₀ ((h j).aIdentity b), mul_comm]

end Degree

section MvPolynomialPolynomialConstBallData

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F] (hC : CardInjectiveSupportMonomialPrimes)

theorem finsuppEqMul (P : PlaceImpl Ω F) (n : ℤ) : EqnLocallyOpensToBaseData.asIdealEqP (Finsupp.single P n) = n := by simp [EqnLocallyOpensToBaseData.asIdealEqP]

theorem finsuppEqCard (Z : Finset (PlaceImpl Ω F)) : EqnLocallyOpensToBaseData.asIdealEqP (∑ P ∈ Z, Finsupp.single P 1 : EqnLocallyOpensToBaseData Ω F) = Z.card := by
  induction Z using Finset.induction_on with
  | empty => simp [EqnLocallyOpensToBaseData.asIdealEqP]
  | insert P Z h ih => rw [Finset.sum_insert h, EqnLocallyOpensToBaseData.mLeAdd, ih, finsuppEqMul, Finset.card_insert_of_notMem h]; omega

theorem mulIdentity_852 (n : ℕ) (D : EqnLocallyOpensToBaseData Ω F) : (n • D).asIdealEqP = n * D.asIdealEqP := by
  rw [← EqnLocallyOpensToBaseData.minpolyLeNatDegree, natCast_zsmul]

include hC

theorem mulEqAdd_70 {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : evalLePow Ω (a * b) = evalLePow Ω a + evalLePow Ω b := by
  ext P
  rw [Finsupp.add_apply, valuationIdentityIdentity_4 hC.ratFunc_4 (mul_ne_zero ha hb), valuationIdentityIdentity_4 hC.ratFunc_4 ha,
    valuationIdentityIdentity_4 hC.ratFunc_4 hb, hC.unfoldVAdd Ω F P a b ha hb]

theorem prodEqSum_14 {ι : Type} (s : Finset ι) {a : ι → F} (ha : ∀ i ∈ s, a i ≠ 0) :
    evalLePow Ω (∏ i ∈ s, a i) = ∑ i ∈ s, evalLePow Ω (a i) := by
  induction s using Finset.induction_on with
  | empty => ext P; simp [valuationIdentityIdentity_4 hC.ratFunc_4, P.valuationIdentityIffExp hC.unfoldVAdd]
  | insert i s hi ih =>
    have h' : ∀ j ∈ s, a j ≠ 0 := fun j hj => ha j (by simp [hj])
    rw [Finset.prod_insert hi, Finset.sum_insert hi, mulEqAdd_70 hC (ha i (by simp)) (Finset.prod_ne_zero_iff.mpr h'),
      ih h']

theorem aevalIff_24 {E : EqnLocallyOpensToBaseData Ω F} {a : F} (ha : a ∈ pImpl Ω E) (P : PlaceImpl Ω F) : P.oneLeFinrank 0 (a * P.aevalIff_4 ^ E P) := by
  have h := P.algebraMapInProof_3 hC.unfoldVAdd ((hC.placeCondition Ω F E a).mp ha P) (m := E P) (b := P.aevalIff_4 ^ E P) (Or.inr (by
    rw [P.valuationIdentityIdentity hC.unfoldVAdd (P.aevalIffNeZero hC.ratFunc_3), P.evalIdentity_6 hC.ratFunc_3, mul_one]))
  rwa [neg_add_cancel] at h

theorem aevalIffIdentity_11 {E E' : EqnLocallyOpensToBaseData Ω F} {a a' : F} (ha : a ∈ pImpl Ω E) (ha' : a' ∈ pImpl Ω E') (P : PlaceImpl Ω F) :
    P.val (a * a' * P.aevalIff_4 ^ (E + E') P) = P.val (a * P.aevalIff_4 ^ E P) * P.val (a' * P.aevalIff_4 ^ E' P) := by
  rw [← P.algebraMapInProof_2 hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (aevalIff_24 hC ha P) (aevalIff_24 hC ha' P), Finsupp.add_apply,
    zpow_add₀ (P.aevalIffNeZero hC.ratFunc_3), mul_mul_mul_comm]

theorem CutOutInWeightImpl.card {L : Type} [Field L] [Algebra L Ω] {S : Finset F} {a : F} {Z : Finset (PlaceImpl Ω F)} (h : CutOutInWeightImpl L S a Z) :
    (Z.card : ℤ) = (natDegreeBound Ω S).asIdealEqP := by
  rw [← finsuppEqCard, ← h.2.2, EqnLocallyOpensToBaseData.mLeAdd, hC.arithmeticCondition_2 Ω F a h.1, zero_add]

end MvPolynomialPolynomialConstBallData

variable {L Ω K F : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K] [Algebra Ω F]
  [Algebra F K] {t : Ω} {x : K} {y : F} {B : IsPrimeTrdegCondition K →ₗ[ℚ] IsPrimeTrdegCondition K →ₗ[ℚ] ℝ} [IsAlgClosed K]

theorem ProjectiveVarietiesCondition_3.inlIdentity_2 (hB : FinEffectiveFormFinsuppBundleData L t x B) {D D' E E' : IsPrimeTrdegCondition K} (h : ProjectiveVarietiesCondition_3 L Ω D D') (h' : ProjectiveVarietiesCondition_3 L Ω E E') :
    inlIdentity_2 Ω y B D E = inlIdentity_2 Ω y B D' E' := by rw [LatticeChernInequality.inlIdentity_2, LatticeChernInequality.inlIdentity_2, h.both hB h']

theorem ProjectiveVarietiesCondition_3.rangeInclusion (hB : FinEffectiveFormFinsuppBundleData L t x B) {D D' : IsPrimeTrdegCondition K} (h : ProjectiveVarietiesCondition_3 L Ω D D') : rangeInclusion t y B D = rangeInclusion t y B D' := by
  rw [LatticeChernInequality.rangeInclusion, LatticeChernInequality.rangeInclusion, ProjectiveVarietiesCondition_3.rfl.inlIdentity_2 hB h]

omit [IsAlgClosed K] in
theorem ValuationBoundUltrafilterCarrier.statement_eq_proof_type {N N' : IsPrimeTrdegCondition K} {ν : FieldPointAbsoluteValueStrictData L t → F → ℝ≥0} {U : Submodule Ω F} (h : ValuationBoundUltrafilterCarrier (aevalNeIdeal F N) ν U)
    (e : ReadCondition L Ω N N') : ValuationBoundUltrafilterCarrier (aevalNeIdeal F N') ν U :=
  ⟨h.1, fun b V hV φ hφ hn => by
    have := h.2 b V hV φ hφ hn
    simp only [aevalNeIdeal, Set.mem_setOf_eq] at this ⊢
    rwa [← e V hV.over]⟩

theorem ElimInrCondition_2.statement_eq_proof_type (hB : FinEffectiveFormFinsuppBundleData L t x B) {N N' : IsPrimeTrdegCondition K} (h : ElimInrCondition_2 L t y B N) (e : ReadCondition L Ω N' N) : ElimInrCondition_2 L t y B N' :=
  ⟨h.1.congr e, h.2.trans_eq (ProjectiveVarietiesCondition_3.rfl.inlIdentity_2 hB e.natDegreeNeEval).symm⟩

theorem Loc.valuationLeSize {E : IsPrimeTrdegCondition K → EqnLocallyOpensToBaseData Ω F} {l : IsPrimeTrdegCondition K → PlaceImpl Ω F → FieldPointAbsoluteValueStrictData L t → ℝ≥0} (h : Loc y B E l) {N A : IsPrimeTrdegCondition K}
    (hN : submoduleInProof_43 L Ω F N) (hA : submoduleInProof_43 L Ω F A) (j : ℕ) :
    E (N + (j : ℚ) • A) = E N + j • E A ∧ l (N + (j : ℚ) • A) = l N * l A ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨h1, h2⟩ := h.add _ _ (N + ((j + 1 : ℕ) : ℚ) • A) (hN.add (hA.valuationLeSize j)) hA fun V _ => by
      congr 1; push_cast; module
    rw [h1, h2, ih.1, ih.2, succ_nsmul, pow_succ, add_assoc, mul_assoc]
    exact ⟨rfl, rfl⟩

end Arithmetic.Parshin.LatticeChernInequality
