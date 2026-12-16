module
public import P.EffectiveFaltingsCosets.FiniteRankCosets.MvPolynomialHomogeneousCondition

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial

namespace ValuationSubringAddSubgroupCondition

theorem valuationLtOne_109 {E k σ : Type} [Field E] [CommRing k] [Algebra k E] (O : ValuationSubring E)
    (q : MvPolynomial σ k) (hq : ∀ α, algebraMap k E (q.coeff α) ∈ O) {x y : σ → E} (hx : ∀ i, x i ∈ O)
    (hy : ∀ i, y i ∈ O) (hxy : ∀ i, O.valuation (x i - y i) < 1) :
    O.valuation (aeval x q - aeval y q) < 1 := by
  classical
  have key : ∀ (z : σ → E) (hz : ∀ i, z i ∈ O), aeval z q = O.subtype
      (∑ m ∈ q.support, (⟨algebraMap k E (q.coeff m), hq m⟩ : O) * ∏ i ∈ m.support, (⟨z i, hz i⟩ : O) ^ m i) := by
    intro z hz
    simp only [map_sum, map_mul, map_prod, map_pow, ValuationSubring.coe_subtype]
    rw [aeval_def, eval₂_eq]
  have hres : ∀ i, IsLocalRing.residue O ⟨x i, hx i⟩ = IsLocalRing.residue O ⟨y i, hy i⟩ := fun i => by
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, O.valuation_lt_one_iff]
    exact hxy i
  rw [key x hx, key y hy, ← map_sub, ValuationSubring.coe_subtype]
  refine (O.valuation_lt_one_iff _).1 ?_
  rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
  simp only [map_sum, map_mul, map_prod, map_pow, hres]

variable {S : UltrafilterTendstoTendstoCharZero} {O : ValuationSubring S.E}

theorem valuationLeOneIffValuation {x y : Fin (S.r + 1) → S.E} (hx : S.FamIsAlgebraicCondition O x)
    (hxy : ∀ l, O.valuation (x l - y l) < 1) : S.FamIsAlgebraicCondition O y := by
  obtain ⟨hxO, o, ho, hxo⟩ := hx
  have hy : ∀ l, y l = x l - (x l - y l) := fun l => by ring
  refine ⟨fun l => ?_, o, ho, ?_⟩
  · rw [hy l, ← O.valuation_le_one_iff]
    exact Valuation.map_sub_le _ ((O.valuation_le_one_iff _).2 (hxO l)) (hxy l).le
  · rw [hy o, Valuation.map_sub_eq_of_lt_left _ (by rw [hxo]; exact hxy o), hxo]

theorem valueNeZero_646 {x : Fin (S.r + 1) → S.E} (hx : S.FamIsAlgebraicCondition O x) : ∃ l, x l ≠ 0 := by
  obtain ⟨-, o, -, hxo⟩ := hx
  exact ⟨o, fun h => by simp [h] at hxo⟩

theorem subGtAeval {p q : S.G.Point S.E} {x y} (hp : p.SrcCompatAevalIffTgtData x) (hq : q.SrcCompatAevalIffTgtData y) {j : Fin S.G.n}
    (h : S.FamIsAlgebraicCondition O fun l => aeval (Sum.elim x y) (S.G.law j l)) :
    (p - q).SrcCompatAevalIffTgtData fun l => aeval (Sum.elim x y) (S.G.law j l) := by
  obtain ⟨l, hl⟩ := valueNeZero_646 h
  exact S.G.sound _ p q x y hp hq j l hl

theorem integralInProof_33 {p : S.G.Point S.E} (hp : S.Integral O p) : S.ArithmeticActionToGrpCondition O p p := by
  obtain ⟨x, hx, hxp⟩ := hp
  exact ⟨x, x, hx, hx, hxp, fun l => by simp⟩

theorem valuationMapSubSwap_2 {p q : S.G.Point S.E} (h : S.ArithmeticActionToGrpCondition O p q) : S.ArithmeticActionToGrpCondition O q p := by
  obtain ⟨x, y, hx, hy, hxp, hxy⟩ := h
  exact ⟨y, x, hy, hx, valuationLeOneIffValuation hxp hxy, fun l => by rw [Valuation.map_sub_swap]; exact hxy l⟩

theorem integralInProof_35 {p q : S.G.Point S.E} (h : S.ArithmeticActionToGrpCondition O p q) : S.Integral O p := by
  obtain ⟨x, -, hx, -, hxp, -⟩ := h
  exact ⟨x, hx, hxp⟩

theorem hxHy (hO : S.MvPolynomialSubtypeCondition O) {p p' q q' : S.G.Point S.E} (hp : S.ArithmeticActionToGrpCondition O p p')
    (hq : S.ArithmeticActionToGrpCondition O q q') : S.ArithmeticActionToGrpCondition O (p - q) (p' - q') := by
  obtain ⟨x, x', hx, hx', hxp, hxx⟩ := hp
  obtain ⟨y, y', hy, hy', hyp, hyyImpl⟩ := hq
  obtain ⟨j, hj⟩ := hO.2.2 p q x y hx hy hxp hyp
  have hIntegral_3 := valuationLeOneIffValuation hxp hxx
  have hIntegral_2 := valuationLeOneIffValuation hyp hyyImpl
  have aevalInProof_80 : ∀ l, O.valuation (aeval (Sum.elim x y) (S.G.law j l) - aeval (Sum.elim x' y') (S.G.law j l)) < 1 :=
    fun l => valuationLtOne_109 O _ (fun α => hO.1 j l α) (fun s => by cases s <;> simp [hxp.1, hyp.1])
      (fun s => by cases s <;> simp [hIntegral_3.1, hIntegral_2.1]) (fun s => by cases s <;> simp [hxx, hyyImpl])
  exact ⟨_, _, subGtAeval hx hy hj, subGtAeval hx' hy' (valuationLeOneIffValuation hj aevalInProof_80), hj, aevalInProof_80⟩

theorem integralInProof_32 (hO : S.MvPolynomialSubtypeCondition O) {p q : S.G.Point S.E} (hp : S.Integral O p) (hq : S.Integral O q) :
    S.Integral O (p - q) :=
  integralInProof_35 (hxHy hO (integralInProof_33 hp) (integralInProof_33 hq))

end ValuationSubringAddSubgroupCondition

open ValuationSubringAddSubgroupCondition in
theorem addSubgroupOfSub : ValuationSubringAddSubgroupCondition := by
  intro S O hO
  have h0 : S.ArithmeticActionToGrpCondition O 0 0 := integralInProof_33 hO.2.1
  refine ⟨AddSubgroup.ofSub {p | S.Integral O p} ⟨0, hO.2.1⟩ fun p hp q hq => ?_,
    AddSubgroup.ofSub {p | S.ArithmeticActionToGrpCondition O p 0} ⟨0, h0⟩ fun p hp q hq => ?_,
    fun p => Iff.rfl, fun p => Iff.rfl, fun p hp q hq => ⟨fun h => ?_, fun h => ?_⟩⟩
  · simpa [sub_eq_add_neg] using integralInProof_32 hO hp hq
  · simpa [sub_eq_add_neg] using hxHy hO hp hq
  · have h' := hxHy hO (integralInProof_33 (S := S) hp) h
    simp only [sub_sub_cancel, sub_zero] at h'
    exact valuationMapSubSwap_2 h'
  · have h' := hxHy hO h (integralInProof_33 (S := S) hq)
    rw [sub_self] at h'
    exact h'

end Corollaries.LogCotangent
