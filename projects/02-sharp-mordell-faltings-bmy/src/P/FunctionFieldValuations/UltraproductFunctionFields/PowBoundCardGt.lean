import P.FunctionFieldValuations.UltraproductFunctionFields.BoundedDegree

noncomputable section
namespace Arithmetic.FunctionFieldValuations.SubringMapsCondition
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential IsLocalRing
open SmoothCurve SmoothCurve.NodalFamilyLemmas SmoothCurve.FamilyHeightBounds

theorem powBoundCardGt (h : ValuationSubringData) : ContainsSpecialLinearNumberField := by
  intro K L _ _ _ _ _ _ Φ Φ' d S S' hO U hU
  let W : ValuationSubring K := U.comap (algebraMap K L)
  have differentiableOnIdentity : HermiteCondition W U := fun _ => Iff.rfl
  have rat : ∀ V : ValuationSubring L, (∀ a ∈ W, algebraMap K L a ∈ V) → RationalPointInProof V := fun V hV q => by
    rw [← map_ratCast (algebraMap K L)]
    exact hV _ ((differentiableOnIdentity _).1 (by rw [map_ratCast]; exact hU q))
  have hW : RationalPointInProof W := fun q => (differentiableOnIdentity _).1 (by rw [map_ratCast]; exact hU q)
  obtain ⟨j, hj, η, γ, subringInProof_509, eη, up⟩ := h.valuationInProof_35 K L Φ d S W U hW differentiableOnIdentity
  obtain ⟨s, γ', sU, ⟨x₀, m₀, d₀⟩, low⟩ := h.valuationInProof_19 K L Φ' d S' U hU
  have le : ∀ V a a', S.CardNatAbsCondition V a → S'.CardNatAbsCondition V a' → (S.Le S' V ↔ V.valuation a ≤ V.valuation a') :=
    fun V a a' p p' => (h.valuationInProof_24 L V _ _ _ _ _ a Φ.pos S.hMap_39 p).2 _ _ _ _ _ a' Φ'.pos S'.hMap_39 p'
  have n' : γ' ≠ 0 := (low U hU sU).1.1
  have mem : ∀ V : ValuationSubring L, η / γ' ^ j ∈ V ↔ V.valuation η ≤ V.valuation γ' ^ j := fun V => by
    rw [← V.valuation_le_one_iff, map_div₀, map_pow, div_le_one₀ (pow_pos (zero_lt_iff.2 (by simpa using n')) _)]
  rw [le U γ γ' subringInProof_509 (low U hU sU).1, ← pow_le_pow_iff_left₀ zero_le zero_le hj.ne', ← eη, ← mem]
  refine h.valuationInProof_25 K L W hW U s _ differentiableOnIdentity sU ⟨x₀, m₀, fun a => d₀ ?_⟩ (fun O o overSpec_2 => ?_) fun V sV x m mv => ?_
  · obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one K x₀
      (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible a.isIntegral))
    exact d.map_algebraMap c
  · obtain ⟨a, mulBoundInProof, la⟩ := up O fun a _ => o a
    exact (mem O).2 (la.trans (pow_le_pow_left₀ zero_le
      ((le O a γ' mulBoundInProof (low O (rat O fun a _ => o a) overSpec_2).1).1 (hO O o)) j))
  · have c : ∀ a ∈ W, algebraMap K L a ∈ V.V := fun a => (V.above a).2
    obtain ⟨a, mulBoundInProof, la⟩ := up V.V c
    obtain ⟨b, v, constantCoeffEqAdd, lb⟩ := h.algebraMapAlgebraicNumbers_4 K L Φ d S V.V (rat _ c)
    obtain ⟨derivationRatFunc_2, natDegreeBound, -⟩ := h.derive K L W hW d (fun e => d₀ (by simp [e])) V x mv
    have := (V.V.valuation_le_one_iff _).2 (natDegreeBound v)
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa using derivationRatFunc_2))] at this
    refine (mem _).2 (la.trans (pow_le_pow_left₀ zero_le ?_ j))
    exact ((h.valuationInProof_24 L _ _ _ _ _ _ a Φ.pos S.hMap_39 mulBoundInProof).1 b constantCoeffEqAdd).trans_le
      (lb.trans (this.trans ((low _ (rat _ c) sV).2 x m)))

end Arithmetic.FunctionFieldValuations.SubringMapsCondition
