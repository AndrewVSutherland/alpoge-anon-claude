import P.CurvesOverFunctionFields.CurveUltraproducts.Frames
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

namespace Arithmetic.Parshin.UnivFilterCondition.LimitMemOrInvMemTheory

open FunctionFieldCurves Filter

section Limit

variable {I : Type} (U : Ultrafilter I) {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀]
  [Algebra k₀ F₀] [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] {φ : I → k₀ → k}
  {Φ : ∀ i, F₀ → F i}

def valuationSubringInProof_115 (hΦ : FilterNatCastData (U : Filter I) Φ) (Q : ∀ i, PlaceImpl k (F i)) : ValuationSubring F₀ where
  carrier := {f | ∀ᶠ i in U, Φ i f ∈ (Q i).R}
  mul_mem' {a b} ha hb := by
    filter_upwards [ha, hb, hΦ.mul a b] with i h1 h2 h3
    rw [h3]
    exact mul_mem h1 h2
  one_mem' := by
    filter_upwards [hΦ.one] with i h1
    rw [h1]
    exact one_mem _
  add_mem' {a b} ha hb := by
    filter_upwards [ha, hb, hΦ.add a b] with i h1 h2 h3
    rw [h3]
    exact add_mem h1 h2
  zero_mem' := by
    filter_upwards [hΦ.aevalIff] with i h1
    rw [h1]
    exact zero_mem _
  neg_mem' {a} ha := by
    filter_upwards [ha, hΦ.existsCharZeroIsAlgClosed a] with i h1 h2
    rw [h2]
    exact neg_mem h1
  mem_or_inv_mem' a := by
    by_contra h
    rw [not_or] at h
    have h1 : ∀ᶠ i in U, Φ i a ∉ (Q i).R := Ultrafilter.eventually_not.mpr h.1
    have h2 : ∀ᶠ i in U, Φ i a⁻¹ ∉ (Q i).R := Ultrafilter.eventually_not.mpr h.2
    have h3 : ∀ᶠ i in (U : Filter I), False := by
      filter_upwards [h1, h2, hΦ.fderivIdentity a] with i g1 g2 continuousLinearMapInProof
      rw [continuousLinearMapInProof] at g2
      exact ((Q i).R.mem_or_inv_mem (Φ i a)).elim g1 g2
    exact h3.exists.elim fun _ h => h

theorem placeInProof_25 (hL : subfieldInProof_3 U φ Φ) (Q : ∀ i, PlaceImpl k (F i)) :
    LeadInlCarrier U Φ Q ∨ ∃ P : PlaceImpl k₀ F₀, IsHomogeneousTendstoCondition U Φ Q P := by
  by_cases h : valuationSubringInProof_115 U hL.hom Q = ⊤
  · left
    intro f
    have hf : f ∈ valuationSubringInProof_115 U hL.hom Q := h ▸ ValuationSubring.mem_top f
    exact hf
  · right
    refine ⟨⟨valuationSubringInProof_115 U hL.hom Q, fun c => ?_, h⟩, fun f => Iff.rfl⟩
    show ∀ᶠ i in (U : Filter I), _
    filter_upwards [hL.comm c] with i hi
    rw [hi]
    exact (Q i).hAlgebraMapMemR _

end Limit

theorem valueEqZero_1228 (L : CardInjectiveSupportMonomialPrimes) {k K : Type} [Field k] [Field K] [Algebra k K] [IrreducibleSubmoduleCondition k K]
    (P : PlaceImpl k K) {a : K} (ha : ¬P.oneLeFinrank 0 a) : P.val a = 0 := by
  unfold PlaceImpl.val
  split_ifs with hc0
  · obtain ⟨c, hc⟩ := hc0
    exfalso
    apply ha
    have h : a = (a - algebraMap k K c) + algebraMap k K c := by ring
    rw [h]
    exact L.addValuationWithTop k K P 0 _ _ (P.leTransInProof (by norm_num) hc) (P.algebraMapInProof_4 L.ratFunc c)
  · rfl

section IsHomogeneousTendstoCondition

variable {I : Type} (U : Ultrafilter I) {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀]
  [Algebra k₀ F₀] [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] [IrreducibleSubmoduleCondition k₀ F₀]
  [∀ i, IrreducibleSubmoduleCondition k (F i)] {φ : I → k₀ → k} {Φ : ∀ i, F₀ → F i} (L : CardInjectiveSupportMonomialPrimes) (hL : subfieldInProof_3 U φ Φ)
  {Q : ∀ i, PlaceImpl k (F i)} {P : PlaceImpl k₀ F₀} (hT : IsHomogeneousTendstoCondition U Φ Q P)
include L hL hT

theorem valuationIdentityEqZero_8 {u : F₀} (hu : P.valuationIdentity u = 0) (hu0 : u ≠ 0) : ∀ᶠ i in U, (Q i).valuationIdentity (Φ i u) = 0 := by
  have h1 : u ∈ P.R := (L.placeCondition_2 k₀ F₀ P u).mpr (Or.inr hu.ge)
  have h2 : u⁻¹ ∈ P.R := (L.placeCondition_2 k₀ F₀ P u⁻¹).mpr (Or.inr (by rw [P.orderIdentity L.unfoldVAdd hu0, hu]; rfl))
  filter_upwards [(hT u).mp h1, (hT u⁻¹).mp h2, hL.hom.fderivIdentity u, hL.hom.lamNeZero hu0] with i g1 g2 continuousLinearMapInProof subgroupInProof_2
  rw [continuousLinearMapInProof] at g2
  have e1 := ((Q i).valuationIdentityIff subgroupInProof_2).mp ((L.placeCondition_2 k (F i) (Q i) _).mp g1)
  have e2 := ((Q i).valuationIdentityIff (inv_ne_zero subgroupInProof_2)).mp ((L.placeCondition_2 k (F i) (Q i) _).mp g2)
  rw [(Q i).orderIdentity L.unfoldVAdd subgroupInProof_2] at e2
  omega

theorem valuationIdentityPos_7 : ∀ᶠ i in U, 0 < (Q i).valuationIdentity (Φ i P.aevalIff_4) := by
  have hz := P.evalIdentity_6 L.ratFunc_3
  have hz0Impl := P.aevalIffNeZero L.ratFunc_3
  have h1 : P.aevalIff_4 ∈ P.R := (L.placeCondition_2 k₀ F₀ P _).mpr (Or.inr (by rw [hz]; norm_num))
  have h2 : P.aevalIff_4⁻¹ ∉ P.R := by
    rw [L.placeCondition_2 k₀ F₀ P, P.valuationIdentityIff (inv_ne_zero hz0Impl), P.orderIdentity L.unfoldVAdd hz0Impl, hz]
    norm_num
  have h3 : ∀ᶠ i in U, Φ i P.aevalIff_4⁻¹ ∉ (Q i).R := Ultrafilter.eventually_not.mpr fun h => h2 ((hT _).mpr h)
  filter_upwards [h3, hL.hom.fderivIdentity P.aevalIff_4, hL.hom.lamNeZero hz0Impl] with i g1 g2 continuousLinearMapInProof
  rw [g2, L.placeCondition_2 k (F i) (Q i), (Q i).valuationIdentityIff (inv_ne_zero continuousLinearMapInProof), (Q i).orderIdentity L.unfoldVAdd continuousLinearMapInProof] at g1
  omega

theorem valuationIdentityEqToFinset (f : F₀) : ∀ᶠ i in U, (Q i).valuationIdentity (Φ i f) = P.valuationIdentity f * (Q i).valuationIdentity (Φ i P.aevalIff_4) := by
  by_cases hf : f = 0
  · filter_upwards [hL.hom.aevalIff] with i hi
    rw [hf, hi, (Q i).valuationEqWithZero, P.valuationEqWithZero, zero_mul]
  set z := P.aevalIff_4
  have hz := P.evalIdentity_6 L.ratFunc_3
  have hz0Impl : z ≠ 0 := P.aevalIffNeZero L.ratFunc_3
  set n := P.valuationIdentity f
  have hznImpl : z ^ (-n) ≠ 0 := zpow_ne_zero _ hz0Impl
  have hu0 : f * z ^ (-n) ≠ 0 := mul_ne_zero hf hznImpl
  have hu : P.valuationIdentity (f * z ^ (-n)) = 0 := by
    rw [L.unfoldVAdd k₀ F₀ P _ _ hf hznImpl, P.valuationIdentityIdentity L.unfoldVAdd hz0Impl, hz]
    ring
  have hfu : f = f * z ^ (-n) * z ^ n := by
    rw [mul_assoc, ← zpow_add₀ hz0Impl, neg_add_cancel, zpow_zero, mul_one]
  filter_upwards [valuationIdentityEqZero_8 U L hL hT hu hu0, hL.hom.mul (f * z ^ (-n)) (z ^ n), hL.hom.adjoinEqPow_2 z n,
    hL.hom.lamNeZero hu0, hL.hom.lamNeZero hz0Impl] with i g1 g2 continuousLinearMapInProof subgroupInProof_2 decayLog
  rw [hfu, g2, continuousLinearMapInProof, L.unfoldVAdd k (F i) (Q i) _ _ subgroupInProof_2 (zpow_ne_zero _ decayLog), g1,
    (Q i).valuationIdentityIdentity L.unfoldVAdd decayLog, zero_add]

theorem aevalEqC (f : F₀) : ∀ᶠ i in U, (Q i).val (Φ i f) = φ i (P.val f) := by
  by_cases hf : P.oneLeFinrank 0 f
  · set c := P.val f
    set g := f - algebraMap k₀ F₀ c
    have hg : P.oneLeFinrank 1 g := P.algebraMapInProof_8 L.ratFunc_2 hf
    filter_upwards [valuationIdentityEqToFinset U L hL hT g, valuationIdentityPos_7 U L hL hT, hL.hom.intermediateFieldGt f (algebraMap k₀ F₀ c),
      hL.comm c, hL.hom.iffGIdentity g] with i g1 g2 continuousLinearMapInProof subgroupInProof_2 decayLog
    apply (Q i).aevalEqC L.unfoldVAdd L.addValuationWithTop L.ratFunc L.ratFunc_2
    rw [← subgroupInProof_2, ← continuousLinearMapInProof]
    rcases hg with hg | hg
    · exact Or.inl (decayLog.mpr hg)
    · right
      rw [g1]
      nlinarith
  · have h1 : f ∉ P.R := fun h => hf ((L.placeCondition_2 k₀ F₀ P f).mp h)
    have h2 : ∀ᶠ i in U, Φ i f ∉ (Q i).R := Ultrafilter.eventually_not.mpr fun h => h1 ((hT f).mpr h)
    filter_upwards [h2, hL.const.aevalIff] with i g1 g2
    rw [valueEqZero_1228 L P hf, g2]
    exact valueEqZero_1228 L (Q i) fun h => g1 ((L.placeCondition_2 k (F i) (Q i) _).mpr h)

end IsHomogeneousTendstoCondition

end LimitMemOrInvMemTheory

open LimitMemOrInvMemTheory in
theorem placeFilterUpwards : MatrixConditionFramesCondition_2 := by
  intro L I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hL Q
  refine ⟨placeInProof_25 U hL Q, fun P hT f => ?_⟩
  filter_upwards [valuationIdentityPos_7 U L hL hT, valuationIdentityEqToFinset U L hL hT f, aevalEqC U L hL hT f] with i h1 h2 h3
  exact ⟨h1, h2, h3⟩

end Arithmetic.Parshin.UnivFilterCondition
