import P.CanonicalClassInequality.IntersectionPairing.InterBoth

noncomputable section

namespace Arithmetic.Parshin.Inter

open Module FunctionFieldCurves IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

theorem meanInProof_2 : FamIndepCondition_3 := by
  intro k hF hA hN hG hR hI hV L Ω F _ _ _ _ _ _ t ht ι _ s hs0 Φ σ₀ hs hValuationGt hd
  have hC := k.aevalEqAlgebraMap
  have h := k.meanInProof ht
  obtain ⟨Z, z1Impl, z2Impl⟩ := hG L Ω F t ht ι s hs0 Φ ∅ hs
  obtain ⟨l, l1, -, l2Impl⟩ := hR L Ω F t ht ι s hs0 Z z1Impl
  have hσ := (z2Impl l l1).1
  have h1 := fun b => (hA L Ω F t ht ι s hs0 b).1 l
  generalize powMemSpan Ω s l = σ at hσ l2Impl h1
  rw [(hI L Ω F t ht ι s hs0 ι s Φ Φ σ₀ σ hs hs hs hs hValuationGt).2 hσ]
  have p := (((hF L Ω F t ht ι s hs0).2.2.2.1 σ hσ.1).2).1 hσ.2.1
  have hz : ∀ y ∈ (evalGt Ω s σ).support, evalGt Ω s σ y = 1 := fun y hy => by
    have h2 := Finsupp.mem_support_iff.1 hy
    have h3 := l2Impl y
    have h4 : (0 : ℤ) ≤ _ := p y
    omega
  have e1 : ∑ y ∈ (evalGt Ω s σ).support, Finsupp.single y 1 = evalGt Ω s σ :=
    (Finset.sum_congr rfl fun y hy => by rw [hz y hy]).trans (Finsupp.sum_single _)
  have h0 : ∀ b : FieldPointAbsoluteValueStrictData L t, sInfValuationSubring s 1 b.1 σ ≠ 0 := fun b => by
    obtain ⟨c, c1, c2, -⟩ := (((hA L Ω F t ht ι s hs0 b).2 1).2 σ (by simpa using hσ.2.1)).1 hσ.1
    exact c2 ▸ (map_ne_zero _).2 c1
  have hm := spanRangeDegreeGt k hN ht hs0 hσ.1 hσ.2.1
  have hvImpl := (InterCondition_2.aevalIff h).le h hm fun b => valueEqZero_15 ▸ negLeNegIffLogLeLogLe (pos_iff_ne_zero.2 (h0 b)) (h1 b)
  have step : ∀ n : ℕ, integralIdentity_2 (fun b : FieldPointAbsoluteValueStrictData L t => sInfValuationSubring s (n + 1) b.1) (pImpl Ω ((n + 1) • aMemB Ω s)) ≤
      integralIdentity_2 (fun b : FieldPointAbsoluteValueStrictData L t => sInfValuationSubring s n b.1) (pImpl Ω (n • aMemB Ω s)) + (n + 1) * ackBound L t s s σ := fun n => by
    have a1 := hV L Ω F t ht ι s hs0 (n + 1) (evalGt Ω s σ).support
    rw [e1] at a1
    have hi : ∀ φ, σ * φ ∈ pImpl Ω ((n + 1) • aMemB Ω s - evalGt Ω s σ) ↔ φ ∈ pImpl Ω (n • aMemB Ω s) := fun φ => by
      rcases eq_or_ne φ 0 with rfl | hφ
      · simp
      rw [hC.placeCondition, hC.placeCondition]
      refine forall_congr' fun x => ?_
      rw [x.valuationIdentityIff hφ, x.valuationIdentityIff (mul_ne_zero hσ.1 hφ), hC.unfoldVAdd Ω F x _ _ hσ.1 hφ, succ_nsmul, evalGt,
        Finsupp.sub_apply, Finsupp.add_apply, Finsupp.add_apply, valuationIdentityIdentity_4 hC.ratFunc_4 hσ.1]
      omega
    have hW : (pImpl Ω ((n + 1) • aMemB Ω s - evalGt Ω s σ)).map (LinearMap.mulLeft Ω σ⁻¹) = pImpl Ω (n • aMemB Ω s) := by
      ext φ
      refine ⟨?_, fun hφ => ⟨_, (hi φ).2 hφ, by simp [hσ.1]⟩⟩
      rintro ⟨v, hvImpl, rfl⟩
      exact (hi _).1 (by simpa [hσ.1] using hvImpl)
    have hD := k.spanRange_3.degree L Ω t ht F F F
    have gam_3 := hD.sub _ _ _ (hN L Ω F t ht ι s hs0 (n + 1)) (withZeroExpLeExpLe hC.placeCondition (sub_le_self _ p))
    have a2 := hD.map_le _ (fun b : FieldPointAbsoluteValueStrictData L t => sInfValuationSubring s n b.1) (LinearMap.mulLeft Ω σ⁻¹) _
      (fun b => (sInfValuationSubring s 1 b.1 σ)⁻¹) gam_3 (hW ▸ hN L Ω F t ht ι s hs0 n)
      (fun b => pos_iff_ne_zero.2 (inv_ne_zero (h0 b))) (by simpa only [logInvEq] using (hm.existsCharZeroIsAlgClosed h).1) fun b v hvImpl => by
        have := (((hA L Ω F t ht ι s hs0 b).2 n).2 _ (hW ▸ Submodule.mem_map_of_mem hvImpl)).2.2 Φ σ hs hσ
        rw [LinearMap.mulLeft_apply, mul_inv_cancel_left₀ hσ.1] at this
        rw [this, inv_mul_cancel_left₀ (h0 b), LinearMap.mulLeft_apply]
    rw [hW, LinearMap.ker_eq_bot.2 (mul_right_injective₀ (inv_ne_zero hσ.1)), inf_bot_eq,
      (k.heightInProof_10 L Ω t ht F _ _ 0 gam_3).1] at a2
    simp only [logInvEq, (hm.existsCharZeroIsAlgClosed h).2] at a2
    have a3 := hC.finrankCondition Ω F (n • aMemB Ω s) (by rw [← natCast_zsmul, EqnLocallyOpensToBaseData.minpolyLeNatDegree]; positivity)
    rw [← natCast_zsmul (aMemB Ω s) n, EqnLocallyOpensToBaseData.minpolyLeNatDegree, natCast_zsmul] at a3
    have a4Impl : (finrank Ω (pImpl Ω (n • aMemB Ω s)) : ℝ) ≤ (n + 1) * (aMemB Ω s).asIdealEqP := by
      have : (finrank Ω (pImpl Ω (n • aMemB Ω s)) : ℤ) ≤ (n + 1) * (aMemB Ω s).asIdealEqP := by linarith
      exact_mod_cast this
    have ackBound_2 := mul_le_mul_of_nonneg_right a4Impl hvImpl
    rw [ackBound, Finsupp.sum, Finset.sum_congr rfl (g := fun y => affineHeightImpl L s t y) fun y hy => by simp [hz y hy]]
    push_cast at a1
    linarith
  generalize ackBound L t s s σ = r at step
  have key : ∀ n : ℕ, integralIdentity_2 (fun b : FieldPointAbsoluteValueStrictData L t => sInfValuationSubring s n b.1) (pImpl Ω (n • aMemB Ω s)) ≤
      integralIdentity_2 (fun b : FieldPointAbsoluteValueStrictData L t => sInfValuationSubring s 0 b.1) (pImpl Ω ((0 : ℕ) • aMemB Ω s)) + n * (n + 1) / 2 * r := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have := step n
      push_cast
      linarith
  generalize integralIdentity_2 (fun b : FieldPointAbsoluteValueStrictData L t => sInfValuationSubring s 0 b.1) (pImpl Ω ((0 : ℕ) • aMemB Ω s)) = a at key
  refine ⟨|a| + |r|, fun n => (key n).trans ?_⟩
  have := Nat.cast_nonneg (α := ℝ) n
  nlinarith [le_abs_self a, le_abs_self r, abs_nonneg a, abs_nonneg r]

end Arithmetic.Parshin.Inter
