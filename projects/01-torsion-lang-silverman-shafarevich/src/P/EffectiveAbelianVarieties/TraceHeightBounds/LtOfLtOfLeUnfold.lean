import P.EffectiveAbelianVarieties.TraceHeightBounds.FinrankLeLog2
import P.EffectiveAbelianVarieties.TraceHeightBounds.ComputableGt
import P.EffectiveAbelianVarieties.TraceHeightBounds.FactorialCondition2
import P.EffectiveAbelianVarieties.RationalPeriodLattices.LtOfLtOfLeUnfold

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K IsLeftHeightTheory IsWeightedHomogeneousLogHeightTheory MvPolynomial NumberField Height Module

variable {g N d c : ℕ}

theorem MatrixValuationIdentityDenseLogData.hLtLogHeight {L : Type} [Field L] [NumberField L] (o : MatrixValuationIdentityDenseLogData g N L) (g₀ : g ≠ 0)
    (N₀ : N ≠ 0) (hN : Even N) (hd : finrank ℚ L ≤ d) (H : ℕ) :
    ∃ j < negOneSmul g N (1 + sumInProof_2 (3 ^ (H + d))), H < logHeight (o.y j) := by
  obtain ⟨B, hB⟩ : ∃ B, B = 3 ^ (H + d) := ⟨_, rfl⟩
  obtain ⟨Z, card, mem⟩ := xMemZ (flatMapComputableGt ((B * B) ^ B * 2 ^ B * B ^ B) (B + 1))
  rw [← hB]
  by_contra! low
  obtain ⟨f, free⟩ := existsValuationIdentityFieldIdentity o.pNeEval N₀ hN
  let u : Option (Fin g) := some ⟨0, g₀.bot_lt⟩
  have hom := (isHomogeneous_X ℂ none).mul (IsHomogeneous.prod Z _ _ fun t _ =>
    (isHomogeneous_X ℂ u).sub ((isHomogeneous_X ℂ none).C_mul t))
  refine mul_ne_zero (X_ne_zero _) (Finset.prod_ne_zero_iff.2 fun t _ e => ?_) (free _ _ hom fun a => ?_)
  · simpa [u] using congrArg (eval (Pi.single u 1)) e
  rw [← eval_rename]
  refine o.evalEqZero_9 hN N₀ hom.rename_isHomogeneous (k := 1 + sumInProof_2 B)
    (add_le_add_right ((Finset.card_eq_sum_ones Z).ge.trans card) 1) (fun j hj => ?_) a
  obtain ⟨κ, -, e⟩ := o.addSubgroupInProof_4 j
  obtain ⟨l, hl, l₀, root⟩ := foldrEqZero (H := B) o.i
    (hB ▸ (le_add_left hd).trans (Nat.lt_pow_self (by decide)).le) ((mulHeightBoundInProof (o.y j) (f u) (f none)).trans
      (hB ▸ mulHeightLePow ((low j hj).trans (Nat.cast_le.2 le_self_add))))
  rw [eval_rename, map_mul, map_prod, mul_eq_zero, or_iff_not_imp_left]
  refine fun ne => Finset.prod_eq_zero (mem _ l hl l₀ root) ?_
  simp only [e, map_sub, map_mul, eval_X, eval_C, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_div₀] at ne ⊢
  rw [mul_left_comm, div_mul_cancel₀ _ (right_ne_zero_of_mul ne), sub_self]

theorem NumberFieldFinrankCondition_179.logHeightLeMul_2 (h : NumberFieldFinrankCondition_179 g N d c 0) (g₀ : g ≠ 0) (N₀ : N ≠ 0) (hN : Even N) :
    SpaceAnalyticOnNhdCondition g N d (sumInProof_10 g N d c) fun _ => True := fun L _ _ o η hd _ k => by
  obtain ⟨j, hj, high⟩ := o.hLtLogHeight g₀ N₀ hN hd (1 + c * 2 + 4 ^ g * d)
  have low := k.logHeightBound_22 N₀ hN hd ⟨j, hj⟩
  have zero : logHeight (o.y 0) ≤ c * (η + 1) := by simpa using h L o η hd k
  have specCommRingCat_9 := k.valueNonneg_3
  unfold sumInProof_10
  generalize negOneSmul g N _ = m at hj low ⊢
  have one : 1 ≤ η * m ^ 2 := not_lt.1 fun lt => by
    have m₁ : (1 : ℝ) ≤ m ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 (by omega))
    have η₁ : (c : ℝ) * η ≤ c * 1 := by gcongr; nlinarith
    push_cast at high
    linarith
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left one (show (0 : ℝ) ≤ 1 + c by positivity)]

theorem boundRangeBound_3 {e C : ℕ → ℕ → ℕ} (h : ∀ k ≤ d, MvPolynomialCardCondition_16 k (e k) (C k))
    (mvPolynomialInProof_4 : NumberFieldMatrixCondition_5 g N (systemInProof_4 g N)) (N₀ : N ≠ 0) (hN : Even N) : NumberFieldFinrankCondition_179 g N d (rangeBound_4 e C g N d) 0 := by
  intro L _ _ o η hd k
  have hS {k n} (hk : k ≤ d) (hn : n < bound (e k) (denseInProof_8 g N (denseComputable g N d))) := (rangeBound_3 (C k) hn.le).trans
    (rangeBound_3 (fun k => ((List.range (bound (e k) (denseInProof_8 g N (denseComputable g N d)) + 1)).map (C k)).sum) hk)
  have hW {k} (hk : k ≤ d) := rangeBound_3 (fun k => boundInProof_2 (e k) g N (denseComputable g N d)) hk
  have hr : denseComputable g N d = d * (denseInProof_10 g N + computableInProof_4 d) + 1 := rfl
  unfold rangeBound_4
  generalize (List.map (fun k => boundInProof_2 (e k) g N _) _).sum = W at hW ⊢
  generalize (List.map (fun k => (List.map (C k) _).sum) _).sum = S at hS ⊢
  generalize denseComputable g N d = r at hS hW hr ⊢
  generalize systemInProof_4 g N = c at mvPolynomialInProof_4 ⊢
  have specCommRingCat_9 := k.valueNonneg_3
  have H₀ := logHeight_nonneg (o.y 0)
  have low := k.logHeightBound_22 N₀ hN hd (m := negOneSmul g N W)
  obtain ⟨F, _, _, f, x, hF, metricStrictBound, hx⟩ := finrankLeLog_5 hd (by positivity) low
  generalize computableInProof_4 d = A at metricStrictBound hr
  have rep (j) : IdealSpanCondition (o.i.comp f) (x j) (valuationIdentity_4 N o.Ω (j.1 • o.a)) := by
    obtain ⟨κ, infinitePlaceInProof, q⟩ := o.addSubgroupInProof_4 j
    obtain ⟨u, u₀, q'⟩ := (hx j).1
    exact ⟨_, mul_ne_zero infinitePlaceInProof ((map_ne_zero o.i).2 u₀), q.trans (by ext; simp [q', mul_assoc])⟩
  have := (o.eqOrNeEvalGt hN N₀ (hW hF)).logHeightBound_16
    (fun n σ ν B _ _ _ _ _ _ β ρ a b => h _ hF n σ ν B β ρ a b F rfl)
    (fun n hn => add_le_add metricStrictBound (Nat.cast_le.2 (hS hF hn))) mvPolynomialInProof_4 o.pNeEval N₀ hN rep (by positivity)
    (fun j => (hx j).2.1.trans (low j)) (o.matrixIdentityEqOne_2 ▸ rep ⟨0, Nat.succ_pos _⟩)
  have up := mul_le_mul_of_nonneg_left (hx ⟨0, Nat.succ_pos _⟩).2.2 (Nat.cast_nonneg (α := ℝ) r)
  have d₁ : (finrank ℚ F : ℝ) ≤ d := Nat.cast_le.2 hF
  replace this := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) d)
  generalize logHeight (x _) = H at this up
  generalize (negOneSmul g N W) = m at this ⊢
  generalize denseInProof_10 g N = K at this hr
  subst hr
  push_cast at this up ⊢
  nlinarith [mul_le_mul_of_nonneg_left d₁ (show (0 : ℝ) ≤ d * ((d * (K + A) + 1) * c + K) by positivity),
    show (0 : ℝ) ≤ (d * (K + A) + 1) * (m ^ 2 + ((d * c + 4 ^ g + 1) * d + 1) * η) + d * S * η + m ^ 2 * η +
      (4 ^ g + 1) * d + d * A * d + d * K + 1 by positivity]

theorem ltOfLtOfLeUnfold_5 : FactorialComputableCondition := fun e C => by
  refine ⟨fun g N d g₀ hN => ?_, fun he hC => ?_⟩
  · have N₀ : N ≠ 0 := (lt_of_lt_of_le (by unfold factorialInProof; positivity) hN).ne'
    have main (d) (four : 4 ∣ N) (h : ∀ k ≤ d, MvPolynomialCardCondition_16 k (e k) (C k)) :=
      have even : Even N := even_iff_two_dvd.2 (.trans (by decide) four)
      (boundRangeBound_3 h (ltOfLtOfLeUnfold_2 hN four) N₀ even).logHeightLeMul_2 g₀ N₀ even
    exact ⟨main d, fun h8Impl h => (main _ (.trans (by decide) h8Impl) h).dimKer N₀ h8Impl rfl⟩
  · have hN : Computable fun x : ℕ × ℕ × ℕ => x.2.1 := Computable.fst.comp .snd
    have hd : Computable fun x : ℕ × ℕ × ℕ => x.2.2 := Computable.snd.comp .snd
    exact ⟨computableGt_26 .fst hN he hC hd, computableGt_93 .fst hN he hC hd⟩

end ExplicitAbelianVarieties
