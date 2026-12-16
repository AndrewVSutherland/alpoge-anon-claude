import P.CurvesOverFunctionFields.SemistableReduction.Subring

namespace Arithmetic.FunctionFieldCurves.NodalReduction

open Module Polynomial IntermediateField
open scoped NNReal Classical

section Helpers

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F]

private theorem algebraMapInProof_112 (hC : CardInjectiveSupportMonomialPrimes) (y : PlaceImpl Ω F) {c q : Ω} (hc : c ≠ 0)
    {x : F} (h : ¬y.oneLeFinrank 0 (algebraMap Ω F c / (x - algebraMap Ω F q))) :
    y.oneLeFinrank 1 (x - algebraMap Ω F q) := by
  by_cases hd : x - algebraMap Ω F q = 0
  · exact Or.inl hd
  have hc' : algebraMap Ω F c ≠ 0 := (_root_.map_ne_zero _).mpr hc
  have hNeInProof : algebraMap Ω F c / (x - algebraMap Ω F q) ≠ 0 := div_ne_zero hc' hd
  rw [y.valuationIdentityIff hNeInProof, y.valuationIdentityIdentity_2 hC.unfoldVAdd hc' hd, hC.ratFunc Ω F y c hc] at h
  exact Or.inr (by omega)

private theorem algebraMapInProof_123 (hC : CardInjectiveSupportMonomialPrimes) (y : PlaceImpl Ω F) (c q : Ω) {x : F}
    (hx : ¬y.oneLeFinrank 0 x) : y.oneLeFinrank 1 (algebraMap Ω F c / (x - algebraMap Ω F q)) := by
  have hd : ¬y.oneLeFinrank 0 (x - algebraMap Ω F q) := fun h => hx (by
    have h2 := hC.addValuationWithTop Ω F y 0 _ _ h (y.algebraMapInProof_4 hC.ratFunc q)
    rwa [sub_add_cancel] at h2)
  have hd0Impl : x - algebraMap Ω F q ≠ 0 := fun h0 => hd (Or.inl h0)
  rw [y.valuationIdentityIff hd0Impl] at hd
  by_cases hc : c = 0
  · exact Or.inl (by simp [hc])
  have hc' : algebraMap Ω F c ≠ 0 := (_root_.map_ne_zero _).mpr hc
  refine Or.inr ?_
  rw [y.valuationIdentityIdentity_2 hC.unfoldVAdd hc' hd0Impl, hC.ratFunc Ω F y c hc]
  omega

private theorem algebraMapEqSub (hC : CardInjectiveSupportMonomialPrimes) (y : PlaceImpl Ω F) (c q : Ω) {x : F}
    (hx : y.oneLeFinrank 0 x) (hq : y.val x ≠ q) :
    y.oneLeFinrank 0 (algebraMap Ω F c / (x - algebraMap Ω F q)) ∧
      y.val (algebraMap Ω F c / (x - algebraMap Ω F q)) = c / (y.val x - q) := by
  have hAlgebraMapIdentity_130 : y.oneLeFinrank 0 (x - algebraMap Ω F q) :=
    y.subEqAddNeg hC.unfoldVAdd hC.addValuationWithTop hx (y.algebraMapInProof_4 hC.ratFunc q)
  have hGetDEqAeval : y.val (x - algebraMap Ω F q) = y.val x - q := by
    apply y.aevalEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2
    have h2 : x - algebraMap Ω F q - algebraMap Ω F (y.val x - q) = x - algebraMap Ω F (y.val x) := by
      rw [map_sub]; ring
    rw [h2]
    exact y.algebraMapInProof_8 hC.ratFunc_2 hx
  have hNeInProof : y.val x - q ≠ 0 := sub_ne_zero.mpr hq
  have hDetDistinct : ∀ d : F, y.oneLeFinrank 1 d → y.val d = 0 := fun d hd =>
    y.aevalEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (by rwa [map_zero, sub_zero])
  have hd0Impl : x - algebraMap Ω F q ≠ 0 := by
    intro h0
    apply hNeInProof
    rw [← hGetDEqAeval, h0]
    exact hDetDistinct 0 (Or.inl rfl)
  have hordImpl : y.valuationIdentity (x - algebraMap Ω F q) = 0 := by
    have h0 : 0 ≤ y.valuationIdentity (x - algebraMap Ω F q) := (y.valuationIdentityIff hd0Impl).mp hAlgebraMapIdentity_130
    by_contra hne'
    have h1 : y.oneLeFinrank 1 (x - algebraMap Ω F q) := Or.inr (by omega)
    exact hNeInProof (hGetDEqAeval ▸ hDetDistinct _ h1)
  have hgeImpl : y.oneLeFinrank 0 (algebraMap Ω F c / (x - algebraMap Ω F q)) := by
    by_cases hc : c = 0
    · exact Or.inl (by simp [hc])
    have hc' : algebraMap Ω F c ≠ 0 := (_root_.map_ne_zero _).mpr hc
    exact Or.inr (by rw [y.valuationIdentityIdentity_2 hC.unfoldVAdd hc' hd0Impl, hC.ratFunc Ω F y c hc, hordImpl]; norm_num)
  refine ⟨hgeImpl, ?_⟩
  have hmul : algebraMap Ω F c / (x - algebraMap Ω F q) * (x - algebraMap Ω F q) = algebraMap Ω F c :=
    div_mul_cancel₀ _ hd0Impl
  have h3 := y.algebraMapInProof_2 hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 hgeImpl hAlgebraMapIdentity_130
  rw [hmul, y.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2, hGetDEqAeval] at h3
  rw [eq_div_iff hNeInProof]
  exact h3.symm

private theorem sumIdentity_487 (hC : CardInjectiveSupportMonomialPrimes) (y : PlaceImpl Ω F) {ι : Type} (s : Finset ι)
    (f : ι → F) (h : ∀ i ∈ s, y.oneLeFinrank 0 (f i)) : y.val (∑ i ∈ s, f i) = ∑ i ∈ s, y.val (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using y.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 0
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      y.addNePadicValRat hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (h j (Finset.mem_insert_self j s))
        (y.sumMembership hC.addValuationWithTop s 0 f fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

end Helpers

private theorem signIdentitySubSelfNe {Ω : Type} [Field Ω] {b : Valuation Ω ℝ≥0} {B : Finset Ω}
    {p : Ω × Ω → Ω} (hp : ValuationOffDiagOffOffDiagData b B p) {π π' : Ω × Ω} (hπ : π ∈ B.offDiag)
    (hπ' : π' ∈ B.offDiag) (hNeInProof : π ≠ π') : p π ≠ p π' := by
  intro h
  have h1 := hp.signIdentity π hπ π' hπ' hNeInProof
  rw [h, sub_self, map_zero, nonpos_iff_eq_zero, Valuation.zero_iff, sub_eq_zero] at h1
  exact (Finset.mem_offDiag.mp hπ).2.2 h1.symm

theorem offDiagSubNeZero : ArithmeticCondition_222 := by
  intro hC L Ω F _ _ _ _ _ b hb _ x B p y hp hx
  have hc : ∀ π ∈ B.offDiag, π.2 - π.1 ≠ 0 := fun π hπ =>
    sub_ne_zero.mpr (Finset.mem_offDiag.mp hπ).2.2.symm
  have hvalImpl := fun {d : F} {c : Ω} (h : y.oneLeFinrank 1 (d - algebraMap Ω F c)) =>
    y.aevalEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 h
  refine ⟨fun hS π hπ => ?_, fun hB => ?_⟩
  · by_contra valuationWithZero_4
    have hAlgebraMapIdentity_100 : y.val x = p π := hvalImpl (algebraMapInProof_112 hC y (hc π hπ) valuationWithZero_4)
    have hrestImpl : ∀ π' ∈ B.offDiag.erase π, y.oneLeFinrank 0 (algebraMapInProof_19 x p π') := by
      intro π' hπ'
      obtain ⟨hNeInProof, hMemErase_2⟩ := Finset.mem_erase.mp hπ'
      by_contra h'
      have hAlgebraMapIdentity_268 : y.val x = p π' := hvalImpl (algebraMapInProof_112 hC y (hc π' hMemErase_2) h')
      exact signIdentitySubSelfNe hp hMemErase_2 hπ hNeInProof (hAlgebraMapIdentity_268.symm.trans hAlgebraMapIdentity_100)
    apply valuationWithZero_4
    have hsplit : algebraMapInProof_19 x p π = (∑ π ∈ B.offDiag, algebraMapInProof_19 x p π) - ∑ π' ∈ B.offDiag.erase π, algebraMapInProof_19 x p π' := by
      rw [← Finset.add_sum_erase B.offDiag (algebraMapInProof_19 x p) hπ]
      ring
    rw [hsplit]
    exact y.subEqAddNeg hC.unfoldVAdd hC.addValuationWithTop hS (y.sumMembership hC.addValuationWithTop _ 0 _ hrestImpl)
  · by_cases hx0 : y.oneLeFinrank 0 x
    · have ha := hB hx0
      have hreg : ∀ π ∈ B.offDiag, y.oneLeFinrank 0 (algebraMapInProof_19 x p π) ∧
          y.val (algebraMapInProof_19 x p π) = (π.2 - π.1) / (y.val x - p π) := by
        intro π hπ
        refine algebraMapEqSub hC y _ _ hx0 fun h => ?_
        have h1 := hp.off π hπ _ ha
        rw [← h, sub_self, map_zero, nonpos_iff_eq_zero, Valuation.zero_iff] at h1
        exact hc π hπ h1
      refine ⟨y.sumMembership hC.addValuationWithTop _ 0 _ fun π hπ => (hreg π hπ).1, ?_⟩
      rw [sumIdentity_487 hC y _ _ fun π hπ => (hreg π hπ).1]
      refine Valuation.map_sum_le b fun π hπ => ?_
      rw [(hreg π hπ).2, map_div₀]
      have h1 : b (π.2 - π.1) ≤ b (y.val x - p π) := by
        rw [Valuation.map_sub_swap b (y.val x)]
        exact hp.off π hπ _ ha
      exact div_le_one_of_le₀ h1 zero_le
    · have h1 : y.oneLeFinrank 1 (∑ π ∈ B.offDiag, algebraMapInProof_19 x p π) :=
        y.sumMembership hC.addValuationWithTop _ 1 _ fun π _ => algebraMapInProof_123 hC y _ _ hx0
      refine ⟨y.leTransInProof (by norm_num) h1, ?_⟩
      have h2 : y.val (∑ π ∈ B.offDiag, algebraMapInProof_19 x p π) = 0 := hvalImpl (by rwa [map_zero, sub_zero])
      rw [h2, map_zero]
      exact zero_le

end Arithmetic.FunctionFieldCurves.NodalReduction
