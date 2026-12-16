import P.BombieriLangHeights.DivisorialModels.AbcStatementPair

namespace Arithmetic.MilnorWood.Cone
open AbcStatement NumberField Arithmetic.V Arithmetic.V.EffectiveForm TupleHeightInequality Arithmetic.ExplicitHeights.LiftLangCondition

theorem liftCondition_120 : LiftCondition_209 := by
  intro present maximalIdealEqLog G G' hL bGt values pair regular s n m X b E _ _ z w hs hm hz
  have hG := hL.1
  obtain ⟨r, x, T, h₀, hx, top, hT, hfam⟩ := present.existsIsIntegralFunctionField X hs
  have h₁ : s ≤ G^[2] s := hG.bLePow 2 s
  have h₂ : 2 * s + 2 ≤ G^[2] s := addBound_129 hG s
  have h₃ : G (G^[2] s) ≤ G' s := hL.le (hG.powBoundInProof_4 le_rfl) (by norm_num)
  obtain ⟨hP, hD⟩ := submoduleInProof_4.topInProof_27 h₀ hx top hT (s := G^[2] s) ⟨hfam.1.trans h₂, fun b => algOfSize h₂ (hfam.2 b)⟩
  have gen : EffectiveLogDerivatives.AlgOfSizeCondition (G (G^[2] s)) (x ∘ T) (⟨z.A, z.φ⟩ : PointImpl X.K E) := fun f hf =>
    hz f (algOfSize h₃ (hT ▸ hf))
  have val := (values (G^[2] s) n X E z (hs.2.1.trans h₁) fun f hf => hz f (algOfSize h₃ hf)).2.1 b
  have inv : AlgOfSize s X.τ b → AlgOfSize (G^[2] s) (x ∘ T) b⁻¹ := fun hb => hT ▸ algOfSize
    (hG.up (i := 1) le_rfl (by norm_num)) (bGt.1 ⟨X.K, Fin n, X.τ, X.basis.1⟩ s b b hb hb).2.2.2.1
  have le : ∀ (O : ValuationSubring X.K) u, b ≠ 0 → X.Le O m b u → 1 ≤ O.valuation (b⁻¹ * eNNReal_2 X.D u ^ m) :=
    fun O u hb h => by
      rwa [← div_eq_inv_mul, map_div₀, map_pow, one_le_div₀ (zero_lt_iff.2 ((map_ne_zero _).2 hb))]
  obtain ⟨norm, bound, -⟩ := maximalIdealEqLog E
  have mono : Real.log (w.bound (factorial (G (G^[2] s)))) ≤ Real.log (w.bound (factorial (G' s))) := by
    obtain ⟨c, hc⟩ : factorial (G (G^[2] s)) ∣ factorial (G' s) := PNat.dvd_iff.2 (Nat.factorial_dvd_factorial h₃)
    have a := (bound w (factorial (G (G^[2] s))) c).1
    rw [hc, (bound w _ c).2.1]
    exact Real.log_le_log (zero_lt_one.trans_le a) (le_mul_of_one_le_right (zero_le_one.trans a) (bound w c c).1)
  refine ⟨fun ⟨hb, hsize, k, t, ht, hw, differentiableOnEqExp⟩ => ?_, fun ⟨hb, hsize, k, t, ht, hw, hreg⟩ => ?_⟩ <;>
    obtain ⟨hvImpl, hinv⟩ := val hb (algOfSize h₁ hsize)
  · obtain ⟨u, i, hu, hJImpl, h⟩ := pair _ (X.abcStatementPair x h₀ hx top) T k 1 m t (fun _ => b⁻¹) hP hD (ht.1.trans h₁) (by omega)
      (hm.trans h₁) (fun j => hT ▸ algOfSize h₁ (ht.2 j)) (fun _ => inv hsize) ⟨0, inv_ne_zero hb⟩
      (fun O hO hHt'sIdentity => (differentiableOnEqExp O hO hHt'sIdentity).imp fun u hu => ⟨0, by rw [submoduleInProof_4.topEqENNReal]; exact le O u hb hu⟩)
      E ⟨z.A, z.φ⟩ w gen fun j => by simpa only [lamIdentity_9, distIdentity_53, aevalEqC] using (hw j).trans (bound w _ 1).1
    simp only [submoduleInProof_4.topEqENNReal, lamIdentity_9, distIdentity_53, aevalEqC, arithmeticConeEq] at hJImpl h
    refine ⟨u, ⟨fun l => algOfSize h₃ (hT ▸ hu l), hJImpl⟩, ?_⟩
    have hpos : 0 < w.norm (z.val b) := (norm w _ 0).2.2.1.lt_of_ne' (mt (norm w _ 0).2.2.2.1.1 hvImpl)
    rw [hinv, (norm w _ 0).2.1, mul_left_comm, ← div_eq_inv_mul, one_le_div hpos] at h
    have hNeInProof := (hpos.trans_le h).ne'
    have hl := Real.log_le_log hpos h
    rw [Real.log_mul (left_ne_zero_of_mul hNeInProof) (right_ne_zero_of_mul hNeInProof), Real.log_pow] at hl
    have hc : w.normNormFinrank (z.val ∘ u) ≤ w.normFinrank := by
      unfold Place.normNormFinrank
      split_ifs
      exacts [le_rfl, (bound w 1 1).2.2.1]
    have := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    unfold submoduleInProof_4.logNormInProof
    linarith
  · obtain ⟨u, hu, h⟩ := regular _ (X.abcStatementPair x h₀ hx top) T m k t b⁻¹ ⟨hP, hD, ht.1.trans h₁, hm.trans h₁,
      fun j => hT ▸ algOfSize h₁ (ht.2 j), inv hsize, inv_ne_zero hb, fun O hO hHt'sIdentity => (hreg O hO hHt'sIdentity).imp
        fun u hu => ⟨hu.1, by rw [submoduleInProof_4.topEqENNReal]; exact le O u hb hu.2⟩⟩ E ⟨z.A, z.φ⟩ w gen
      fun j => by simpa only [lamIdentity_9, aevalEqC] using hw j
    refine ⟨u, ⟨fun l => algOfSize h₃ (hT ▸ hu.1 l), submoduleInProof_4.topEqENNReal h₀ hx top u ▸ hu.2⟩, ?_⟩
    have hτ : ∀ l, x (T l) = X.τ l := congrFun hT
    simp only [submoduleInProof_4.topEqENNReal, lamIdentity_9, distIdentity_53, placeLamIdentityEq, aevalEqC, arithmeticConeEq, hτ] at h
    rw [hinv, (norm w _ 0).2.1, Real.log_inv, neg_neg, inv_inv] at h
    have hp : 0 ≤ X.rangeMemNonunits z w m b := add_nonneg Real.posLog_nonneg
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Real.posLog_nonneg))
    exact h.trans (add_le_add (add_le_add le_rfl mono)
      (div_le_div_of_nonneg_left hp (by positivity) (by exact_mod_cast Nat.succ_le_succ h₁)))

end Arithmetic.MilnorWood.Cone
