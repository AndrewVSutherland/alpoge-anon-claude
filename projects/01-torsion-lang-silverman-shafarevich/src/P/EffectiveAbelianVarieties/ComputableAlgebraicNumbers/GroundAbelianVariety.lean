import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.IsAdmissible
import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.ExistsPrimcodableAlgebraicNumbers

namespace ExplicitAbelianVarieties

open GaloisIsCommMonObjOfIsProperOfTheory

theorem existsPrimcodableAlgebraicNumbers : ∃ _ : Primcodable AlgebraicNumbers, ComputableAlgebraicNumbersCondition :=
  have ⟨i, h, _⟩ := ComputableAlgebraicNumbers.existsPrimcodableAlgebraicNumbers_3
  ⟨i, h.add, h.mul⟩

theorem groundAbelianVariety [Primcodable AlgebraicNumbers] (field : ComputableAlgebraicNumbersCondition) {β : ℕ → ℕ} (hβ : Computable β)
    (sound : NumberFieldIsAdmissibleCondition_2) (complete : ComputableNumberFieldCondition_7 β) (search : PrimcodableAlgebraicNumbersCondition_2) : AlgebraicNumbersComputableCondition β := by
  obtain ⟨H, hH, complete⟩ := complete
  obtain ⟨R, hR, search⟩ := search field
  refine ⟨fun x => (List.range (β x.2 + 1)).flatMap fun g => R (x, g, H x.2), ComputableAlgebraicNumbers.affineHeightIdeal.computableGtFlatMap
    (ComputableAlgebraicNumbers.affineHeightIdeal.computableGtRange (ComputableAlgebraicNumbers.affineHeightIdeal.add (hβ.comp .snd) (.const 1))) (h := fun (x : AlgebraicNumbers × ℕ) g => R (x, g, H x.2))
    (hR.comp (Computable.fst.pair (Computable.snd.pair (hH.comp (Computable.snd.comp .fst))))),
    fun α n _ h₂ deg metricStrictBound => ⟨fun x hx => ?_, fun A good => ?_⟩⟩
  · obtain ⟨g, hg, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨k, m, c, valid, coneInProof_13⟩ := (search α n g (H n)).1 x hx
    obtain ⟨A, good, hValidSmall⟩ := sound g k m c _ n h₂ valid
    exact ⟨A, ⟨good.1.trans (Nat.lt_succ_iff.1 (List.mem_range.1 hg)), good.2⟩, coneInProof_13 A hValidSmall⟩
  · obtain ⟨k, m, c, valid, small, hValidSmall⟩ := complete _ n A h₂ deg metricStrictBound good
    obtain ⟨x, hx, coneInProof_13⟩ := (search α n _ (H n)).2 k m c valid small
    exact ⟨x, List.mem_flatMap.2 ⟨_, List.mem_range.2 (Nat.lt_succ_iff.2 good.1), hx⟩, coneInProof_13 A hValidSmall⟩

end ExplicitAbelianVarieties
