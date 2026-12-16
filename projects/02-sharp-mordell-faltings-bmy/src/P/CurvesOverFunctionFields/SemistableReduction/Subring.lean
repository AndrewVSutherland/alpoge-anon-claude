import P.CurvesOverFunctionFields.PlacesAndReductionData.HeightTransfer
import P.CurvesOverFunctionFields.AutomorphismAge.EtaleCoordinatesRing

namespace Arithmetic.FunctionFieldCurves.NodalReduction

open scoped NNReal Classical

theorem sumIdentity_37 {α : Type} (C : α → Prop) (φ : α → ℤ) (s : Finset α) (hs : ∀ x, C x → φ x ≠ 0 → x ∈ s) :
    ∑ᶠ (x) (_ : C x), φ x = ∑ x ∈ s with C x, φ x := by
  refine finsum_cond_eq_sum_of_cond_iff φ fun {x} hx => ?_
  simp only [Finset.mem_filter]
  exact ⟨fun h => ⟨hs x h hx, h⟩, fun h => h.2⟩

theorem sumIdentity_315 {α : Type} {C C' : α → Prop} {φ ψ : α → ℤ} (h : ∀ x, φ x ≠ 0 ∨ ψ x ≠ 0 → (C x ↔ C' x))
    (h' : ∀ x, C x → C' x → φ x = ψ x) : ∑ᶠ (x) (_ : C x), φ x = ∑ᶠ (x) (_ : C' x), ψ x := by
  refine finsum_congr fun x => ?_
  by_cases h1 : C x <;> by_cases h2 : C' x
  · simp [h1, h2, h' x h1 h2]
  · have : φ x = 0 := by by_contra h0; exact h2 ((h x (Or.inl h0)).1 h1)
    simp [h2, this]
  · have : ψ x = 0 := by by_contra h0; exact h1 ((h x (Or.inr h0)).2 h2)
    simp [h1, this]
  · simp [h1, h2]

theorem sumIdentity_115 {α : Type} (C : α → Prop) {φ ψ : α → ℤ} (h : {x | C x ∧ φ x ≠ 0}.Finite)
    (h' : {x | C x ∧ ψ x ≠ 0}.Finite) :
    ∑ᶠ (x) (_ : C x), (φ x + ψ x) = ∑ᶠ (x) (_ : C x), φ x + ∑ᶠ (x) (_ : C x), ψ x :=
  finsum_mem_add_distrib' (s := {x | C x}) h h'

section Count
variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] (hC : CardInjectiveSupportMonomialPrimes) (C : PlaceImpl k F → Prop)
include hC

theorem valuationIdentityDistinct_5 {a : F} (ha : a ≠ 0) : {x | C x ∧ x.valuationIdentity a ≠ 0}.Finite :=
  (hC.ratFunc_4 k F a ha).subset fun _ h => h.2

theorem fractionalIdealIdentity {a a' : F} (ha : a ≠ 0) (ha' : a' ≠ 0) :
    ∑ᶠ (x) (_ : C x), x.valuationIdentity (a * a') = ∑ᶠ (x) (_ : C x), x.valuationIdentity a + ∑ᶠ (x) (_ : C x), x.valuationIdentity a' := by
  rw [← sumIdentity_115 C (valuationIdentityDistinct_5 hC C ha) (valuationIdentityDistinct_5 hC C ha')]
  simp only [hC.unfoldVAdd k F _ a a' ha ha']

theorem algebraMapEqZero_10 {c : k} (hc : c ≠ 0) : ∑ᶠ (x) (_ : C x), x.valuationIdentity (algebraMap k F c) = 0 := by
  simp [hC.ratFunc k F _ c hc]

theorem valuationIdentityBound {a : F} (ha : a ≠ 0) (hp : ∀ x, C x → x.oneLeFinrank 0 a) {y : PlaceImpl k F} (hy : C y) :
    y.valuationIdentity a ≤ ∑ᶠ (x) (_ : C x), x.valuationIdentity a := by
  rw [sumIdentity_37 C _ (insert y (valuationIdentityDistinct_5 hC C ha).toFinset) fun x h1 h2 => by simp [h1, h2]]
  refine Finset.single_le_sum (f := fun x : PlaceImpl k F => x.valuationIdentity a) (fun x hx => ?_) (by simp [hy])
  exact (x.valuationIdentityIff ha).1 (hp x (Finset.mem_filter.1 hx).2)

theorem valueNonneg_89 {a : F} (ha : a ≠ 0) (hp : ∀ x, C x → x.oneLeFinrank 0 a) : 0 ≤ ∑ᶠ (x) (_ : C x), x.valuationIdentity a := by
  rw [sumIdentity_37 C _ (valuationIdentityDistinct_5 hC C ha).toFinset fun x h1 h2 => by simp [h1, h2]]
  exact Finset.sum_nonneg fun x hx => (x.valuationIdentityIff ha).1 (hp x (Finset.mem_filter.1 hx).2)

theorem existsFinsuppSingle {a : F} (ha : ∀ c : k, a ≠ algebraMap k F c) : ∃ x : PlaceImpl k F, ¬x.oneLeFinrank 0 a := by
  by_contra h
  push Not at h
  obtain ⟨c, hc⟩ := hC.ratFunc_15 k F a h
  exact ha c hc

omit hC in
theorem transcendentalInProof_4 {a : F} (ha : ∀ c : k, a ≠ algebraMap k F c) : Transcendental k a := by
  intro h
  have := IrreducibleSubmoduleCondition.isAlgClosedInProof (k := k) (F := F)
  have h1 := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h.isIntegral)
  obtain ⟨c, hc⟩ := minpoly.degree_eq_one_iff.1 h1
  exact ha c hc.symm

end Count

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {b : Valuation Ω ℝ≥0}

theorem _root_.Arithmetic.FunctionFieldCurves.ValuationCharCharZeroOffDiagData.logBound_5 (h : ValuationCharCharZeroOffDiagData L b) (l : L) : b (algebraMap L Ω l) ≤ 1 := by
  by_cases hl : l = 0
  · simp [hl]
  · exact (h.const l hl).le

theorem _root_.Arithmetic.FunctionFieldCurves.ValuationCharCharZeroOffDiagData.eRealLeDeg (h : ValuationCharCharZeroOffDiagData L b) {c : Ω} {l : L} (hc : b (c - algebraMap L Ω l) < 1) :
    b c ≤ 1 := by
  simpa using b.map_add_le hc.le (h.logBound_5 l)

theorem _root_.Arithmetic.FunctionFieldCurves.ValuationCharCharZeroOffDiagData.xEqY_2 (h : ValuationCharCharZeroOffDiagData L b) {c : Ω} {l l' : L}
    (hc : b (c - algebraMap L Ω l) < 1) (hc' : b (c - algebraMap L Ω l') < 1) : l = l' := by
  by_contra hNeInProof
  have := b.map_sub_lt hc' hc
  rw [sub_sub_sub_cancel_left, ← map_sub, h.const _ (sub_ne_zero.2 hNeInProof)] at this
  exact lt_irrefl _ this

theorem _root_.Arithmetic.FunctionFieldCurves.ValuationCharCharZeroOffDiagData.iffMapAddEqOfLtRightAlgebraMap (h : ValuationCharCharZeroOffDiagData L b) {c : Ω} {l : L}
    (hc : b (c - algebraMap L Ω l) < 1) : b c = 1 ↔ l ≠ 0 := by
  constructor
  · rintro h1 rfl
    simp [h1] at hc
  · intro hl
    have := b.map_add_eq_of_lt_right (x := c - algebraMap L Ω l) (y := algebraMap L Ω l) (by rwa [h.const l hl])
    simpa [h.const l hl] using this

theorem _root_.Arithmetic.FunctionFieldCurves.ValuationCharCharZeroOffDiagData.infiniteInProof (h : ValuationCharCharZeroOffDiagData L b) : Infinite L := by
  have := h.char
  infer_instance

theorem univSupIff {ι : Type} [Fintype ι] {v : ι → Valuation F ℝ≥0} {a : F} {s : ℝ≥0} :
    univSup_5 v a ≤ s ↔ ∀ i, v i a ≤ s := by simp [univSup_5]

theorem leRflLe_2 {ι : Type} [Fintype ι] (v : ι → Valuation F ℝ≥0) (a : F) (i : ι) : v i a ≤ univSup_5 v a :=
  univSupIff.1 le_rfl i

theorem iffSupLtIff {ι : Type} [Fintype ι] {v : ι → Valuation F ℝ≥0} {a : F} {s : ℝ≥0} (hs : 0 < s) :
    univSup_5 v a < s ↔ ∀ i, v i a < s := by simp [univSup_5, Finset.sup_lt_iff (show (⊥ : ℝ≥0) < s from hs)]

variable {S : FintFieldAlgRedData L} (V : ValuationRedRedData F S)

theorem locIdentity_21 (β : S.endInProof) (C : PlaceImpl Ω F → Prop) : V.Loc (S.topInProof β) C = V.Loc β C := by
  ext a
  simp only [ValuationRedRedData.Loc, Set.mem_setOf_eq, S.hTopIdentity β]
  tauto

theorem arithmeticInProof_75 {f : F} {β : S.endInProof} (h : V.CoeffEvalCondition f β) : V.ArithmeticOrderCarrier Ω f β β := ⟨h, h, fun _ _ => rfl⟩

variable {V} in
theorem arithmeticInProof_67 {f : F} {β β' : S.endInProof} (h : V.ArithmeticOrderCarrier Ω f β β') : V.ArithmeticOrderCarrier Ω f β' β :=
  ⟨h.2.1, h.1, fun a ha => (h.2.2 a ha).symm⟩

variable {V} in
theorem arithmeticInProof_117 {f : F} {β β' β'' : S.endInProof} (h : V.ArithmeticOrderCarrier Ω f β β') (h' : V.ArithmeticOrderCarrier Ω f β' β'') :
    V.ArithmeticOrderCarrier Ω f β β'' := ⟨h.1, h'.2.1, fun a ha => (h.2.2 a ha).trans (h'.2.2 a ha)⟩

def subringInProof_143 [IrreducibleSubmoduleCondition Ω F] (hC : CardInjectiveSupportMonomialPrimes) (β : S.endInProof) (C : PlaceImpl Ω F → Prop) : Subring F where
  carrier := V.Loc β C
  mul_mem' ha hb := ⟨fun x hx => by simpa using x.algebraMapInProof_3 hC.unfoldVAdd (ha.1 x hx) (hb.1 x hx),
    by rw [map_mul]; exact mul_le_one' ha.2.1 hb.2.1, by rw [map_mul]; exact mul_le_one' ha.2.2 hb.2.2⟩
  one_mem' := ⟨fun x _ => by simpa using x.algebraMapInProof_4 hC.ratFunc 1, by simp, by simp⟩
  add_mem' ha hb := ⟨fun x hx => hC.addValuationWithTop _ _ x 0 _ _ (ha.1 x hx) (hb.1 x hx),
    Valuation.map_add_le _ ha.2.1 hb.2.1, Valuation.map_add_le _ ha.2.2 hb.2.2⟩
  zero_mem' := ⟨fun _ _ => Or.inl rfl, by simp, by simp⟩
  neg_mem' ha := ⟨fun x hx => x.unfoldMapNeg hC.unfoldVAdd (ha.1 x hx), by simpa using ha.2.1, by simpa using ha.2.2⟩

theorem algebraMapMemLoc [IrreducibleSubmoduleCondition Ω F] (hC : CardInjectiveSupportMonomialPrimes) (hV : ValuationAlgebraMapInjRedData b V) (β : S.endInProof) (C : PlaceImpl Ω F → Prop) {c : Ω}
    (hc : b c ≤ 1) : algebraMap Ω F c ∈ V.Loc β C :=
  ⟨fun x _ => x.algebraMapInProof_4 hC.ratFunc c, by rwa [hV.ext], by rwa [hV.ext]⟩

variable {V} in
theorem topIdentity_37 (hb : ValuationCharCharZeroOffDiagData L b) {β : S.endInProof} {C : PlaceImpl Ω F → Prop} (h : V.Germ b β C)
    (h' : V.Germ b (S.topInProof β) C) {a : F} (ha : a ∈ V.Loc β C) : V.ev β a = V.ev (S.topInProof β) a := by
  obtain ⟨x, hx⟩ := h.hitImpl
  exact hb.xEqY_2 ((h.value a ha).2 x hx) ((h'.value a (by rwa [locIdentity_21])).2 x hx)

end Arithmetic.FunctionFieldCurves.NodalReduction
