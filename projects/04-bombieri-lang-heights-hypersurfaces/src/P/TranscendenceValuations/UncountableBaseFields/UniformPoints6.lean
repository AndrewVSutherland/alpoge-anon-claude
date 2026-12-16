import P.TranscendenceValuations.UncountableBaseFields.UncountableOver
import P.TranscendenceValuations.UncountableBaseFields.Prods

set_option autoImplicit false
namespace UniformPoints.MtCardLtOfInjectiveOfNotMemTheory.W
open Set
open UniformPoints.W (Bd E TrdegOverCondition RelativeInequalityAtElimCondition)
theorem boundedDegree_75 (s : ℕ) : 2 ^ (s + s * (s * ((s ^ 4 + 1) * (s ^ 4 + 1)))) + (s + s * (s * ((s ^ 4 + 1) * (s ^ 4 + 1)))) * (s ^ 4 + 1 + (s ^ 4 + 1)) ≤ E (100 ^ 1) s := by
  have t : Bd 7 3 s (s ^ 4 + 1) := .succImpl (.pow .subInProof_2 .ackBound)
  have n : Bd 7 7 s (s + s * (s * ((s ^ 4 + 1) * (s ^ 4 + 1)))) := .add (.subInProof_2 le_rfl) (.mul (.subInProof_2 le_rfl) (.mul (.subInProof_2 le_rfl) (.mul t t)))
  exact Bd.mono (j := 9) (.add (.pow .ackBound n) (.mul n (Bd.add t t).mono))
theorem uniformPoints_70 (natDegreeBound : UniformBounds.UpdateSubringCondition) (uniformPoints_23 : UniformPoints.W.RangeInsertCondition) (uniformPoints_63 : UniformPoints.W.RangeSubmonoidEndCondition) : UniformPoints.W.SubmoduleCardCondition_11 := by
  refine ⟨_, boundedDegree_75, fun s => ?_⟩
  intro k K _ _ _ _ fg σ _ _ z D isHomogeneousIdentity ι _ ξ top cs x1 rel comapIffValuation
  obtain ⟨μ, _, w, twoInProof, r1, r2, addBound⟩ := cardIdentity (n := s ^ 4) ξ
  replace twoInProof := twoInProof.trans_le (Nat.add_le_add cs (Nat.mul_le_mul cs (Nat.mul_le_mul_right _ cs)))
  obtain ⟨x, e, zMod_4, ch⟩ := prodsImpl w
  have d := uniformPoints_23 k K
  have d1 : ∀ a, TrdegOverCondition k ξ 1 ![ξ a] := ((d ι ι ξ ξ 1 1).2.1 ((d ι ι ξ ξ 1 1).1 (subset_insert _ _))).2.1
  have d2 : ∀ a p, TrdegOverCondition k ξ (p * 1) ![ξ a ^ p] := fun a => ((d ι ι ξ ξ 1 1).2.2.2 _ _ (d1 a) (d1 a)).2.2.2
  have d3 : ∀ i, TrdegOverCondition k ξ (s ^ 4 + 1 + (s ^ 4 + 1)) ![w i] := fun i => by
    rcases addBound i with ⟨a, h⟩ | ⟨a, b, p, l, q, l', h⟩ <;> rw [h]
    · exact ((d ι (Fin 1) ξ _ 1 _).2.1 (d1 a)).1 (by omega)
    · exact ((d ι (Fin 1) ξ _ _ _).2.1 ((d ι ι ξ ξ _ _).2.2.2 _ _ (d2 a p) (d2 b q)).2.1).1 (by omega)
  have mulLePow := ((d ι (Finset μ) ξ _ _ 1).2.1 ((d ι μ ξ w _ 0).2.2.1 d3).2).2.2 _ x ((d (Finset μ) _ _ x 0 0).1 (e.le.trans (subset_insert _ _)))
  refine ⟨_, le_add_right (Nat.pow_le_pow_right two_pos twoInProof), x, r1.trans zMod_4, ((d ι _ ξ x _ _).2.1 mulLePow).1 ((mul_one _).trans_le (le_add_left (Nat.mul_le_mul_right _ twoInProof))),
    fun m g h => uniformPoints_63 k K fg σ z D isHomogeneousIdentity ι ξ top s m g x1 rel comapIffValuation fun O u y i valuationEqOne_13 c => ?_⟩
  obtain ⟨b, b0Impl, subInProof_39, hb⟩ := ch O
  have valuationSubringInProof_7 := (natDegreeBound k K fg σ O u i valuationEqOne_13).2.1
  rcases c with ⟨c1, c2, c3Impl⟩ | c
  · choose J hJImpl using fun a => hb (y a) (r1 (c2 (mem_range_self a))) (c3Impl.1 a)
    obtain rfl : (fun a => x (J a) / x b) = y := funext hJImpl
    exact h O b J ⟨⟨b0Impl, subInProof_39, u, i, valuationEqOne_13, fun j n => hb _ (r1 (c1 j n)) (valuationSubringInProof_7 j)⟩, .inl c3Impl⟩
  · have torZMod : ∀ j, u j ∈ range w := fun j => by
      obtain ⟨a, a', p, l, q, l', h⟩ := c j
      exact h ▸ r2 a a' p l q l'
    choose J hJImpl using fun a => hb (u a) (torZMod a) (valuationSubringInProof_7 a)
    obtain rfl : (fun a => x (J a) / x b) = u := funext hJImpl
    exact h O b J ⟨⟨b0Impl, subInProof_39, _, i, valuationEqOne_13, fun j _ => ⟨J j, rfl⟩⟩, .inr ⟨range_subset_iff.2 fun j => zMod_4 (torZMod j), i, valuationEqOne_13⟩⟩
end UniformPoints.MtCardLtOfInjectiveOfNotMemTheory.W
