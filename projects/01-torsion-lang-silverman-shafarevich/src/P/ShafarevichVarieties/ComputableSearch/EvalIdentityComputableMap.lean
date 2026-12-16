import P.ShafarevichVarieties.ComputableSearch.ConductorLevelGenConditionSearchData
import P.ShafarevichVarieties.ComputableSearch.IsNonarchimedeanLeMulInvIff
set_option autoImplicit false

namespace ProjectiveVarieties.E
open subgroupInProof_7

theorem evalIdentityComputableMap_2 : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → CharZeroAbsoluteValueCondition_11 := fun _ e => by
  have ad := fun {f g} a b => ((e.searchInProof f g).2 a b).1
  have mu := fun {f g} a b => ((e.searchInProof f g).2 a b).2.1
  have evalIdentity_4 := fun {f g} a b => ((e.searchInProof f g).2 a b).2.2.1
  have i : Computable fun σ : ℕ => σ := Computable.id
  refine ⟨fun σ => σ.factorial * ((σ + 1) ^ σ * (σ * σ * (σ + σ + 2) ^ σ + 1)), mu ((e.searchInProof _ _).2 i i).2.2.2
    (mu (evalIdentity_4 (ad i (.const 1)) i) (ad (mu (mu i i) (evalIdentity_4 (ad (ad i i) (.const 2)) i)) (.const 1))), fun σ => ⟨?_, ?_⟩⟩
  · have := σ.factorial_pos
    positivity
  intro k T p q h m K _ _ y τ z t π w v logLeNatAbs o s _ hvImpl
  have d : k.factorial ∣ σ.factorial * ((σ + 1) ^ σ * (σ * σ * (σ + σ + 2) ^ σ + 1)) :=
    (Nat.factorial_dvd_factorial (by omega)).mul_right _
  have nm := ackBound s
  beta_reduce
  generalize σ.factorial * ((σ + 1) ^ σ * (σ * σ * (σ + σ + 2) ^ σ + 1)) = c at d nm ⊢
  have finsuppStrictBound : w 0 ≤ 1 := by simp
  refine ⟨fun comapIffValuation Λ hOneBoundIdentity hl => ⟨fun hw => ?_, fun hw => ?_⟩, fun comapIffValuation hw c1 hy hl => ?_⟩
  · obtain ⟨j, hj⟩ := (e.searchInProof_5 _ _ K k h _ _ _ w comapIffValuation fun _ => finsuppStrictBound).2 hw
    refine (valuationBound_14 (hvImpl j) (fun L => (one_mul _).symm.trans_le (fderivIdentity (Nat.cast_nonneg _) (hj (o, L) finsuppStrictBound))) hl).trans
      (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (zero_le_one.trans hOneBoundIdentity) m))
    rw [Fintype.card_unique]
    exact_mod_cast nm
  · obtain ⟨j, hj⟩ := (e.searchInProof_5 _ _ K k h _ _ _ w comapIffValuation fun _ => finsuppStrictBound).1 hw
    rw [← mul_assoc]
    refine evalEqZero_27 hw (hvImpl j) (zero_le_one.trans hOneBoundIdentity) (fun L => ?_) fun i l => .inr (hl i l)
    rw [mul_assoc, map_mul]
    exact fderivIdentity zero_le_one (((natDegreeBound hw d).trans (hj (o, L) finsuppStrictBound)).trans_eq (one_mul _).symm)
  · obtain ⟨j, hj⟩ := (e.searchInProof_5 _ _ K k h _ _ _ w comapIffValuation hy).1 hw
    have one := fun u => (c1.ge.trans (natDegreeBound hw d)).trans (hj u finsuppStrictBound)
    refine (evalEqZero_27 hw (hvImpl j) zero_le_one (fun L => (one_mul _).symm.trans_le
      (fderivIdentity zero_le_one ((one (.inl (o, L))).trans_eq (one_mul _).symm))) fun i l => ?_).trans_eq (one_pow m)
    refine or_iff_not_imp_left.2 fun n => hl i l ?_
    have a : 1 ≤ w (projectiveVarieties_3 (t j l) (z l)) := one (.inr (.inl l))
    have b : 1 ≤ w (projectiveVarieties_3 (t j l) (z l)⁻¹) := one (.inr (.inr l))
    simp only [projectiveVarieties_3, n, if_false, map_inv₀] at a b
    exact le_antisymm ((one_le_inv₀ (one_pos.trans_le a)).1 b) a

end ProjectiveVarieties.E
