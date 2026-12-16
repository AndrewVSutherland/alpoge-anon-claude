import P.EffectiveAbelianVarieties.ThetaValueHeights.HomComp
import P.EffectiveAbelianVarieties.ThetaValueHeights.ExplicitInequalities
import P.EffectiveAbelianVarieties.TraceHeightBounds.LtOfLtOfLeUnfold

namespace ExplicitAbelianVarieties.ThetaHeights

open ThetaCharacteristics.K IsLeftHeightTheory IsWeightedHomogeneousLogHeightTheory MvPolynomial NumberField Height Module

namespace MatrixNumberFieldCondition_3

structure ClosedDimCondition (g N D : ℕ) (L : Type) [Field L] where
  Ω : Matrix (Fin g) (Fin g) ℂ
  a : V (Fin g)
  i : L →+* ℂ
  y : ℕ → toLexInProof (Fin g) N → L
  pNeEval : subringMvPolynomial Ω
  addSubgroupInProof_4 : ∀ j, IdealSpanCondition i (y j) (valuationIdentity_4 N Ω (j • a))
  eqOrNeEvalGt : AddLeAddLeftCondition N D Ω fun j : ℕ => j • a

variable {g N D d : ℕ} {L : Type} [Field L]

theorem ClosedDimCondition.evalEqZero_9 (o : ClosedDimCondition g N D L) (hN : Even N) (N₀ : N ≠ 0) {Q : MvPolynomial (toLexInProof (Fin g) N) ℂ}
    {n m : ℕ} (hQ : Q.IsHomogeneous n) (hn : n ≤ m) (hm : m ≤ D)
    (z : ∀ j < negOneSmul g N m, eval (valuationIdentity_4 N o.Ω (j • o.a)) Q = 0) (x) : eval (valuationIdentity_4 N o.Ω x) Q = 0 := by
  rcases eq_or_ne n 0 with rfl | n₀
  · have := z 0 (Nat.succ_pos _)
    rw [totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hQ.totalDegree_le), eval_C] at this ⊢
    exact this
  · exact o.eqOrNeEvalGt Q n (hn.trans hm) hQ ((formInProof_4 o.pNeEval hN id hQ).valueEqZero_212 o.pNeEval hN N₀ n₀
      fun j hj => z j (hj.trans_le (le_add_right (by gcongr)))) x

theorem ClosedDimCondition.matrixIdentityEqOne_2 (o : ClosedDimCondition g N D L) : valuationIdentity_4 N o.Ω ((0 : ℕ) • o.a) = intermediateFieldInProof_3 N o.Ω :=
  _root_.funext fun b => by simp [valuationIdentityEqIntermediate o.pNeEval, algebraicIndependentEqZero, symEqZero, SpanBoundArithmeticActionCondition.oneIdentity, intermediateFieldInProof_3]

theorem ClosedDimCondition.evenGt (o : ClosedDimCondition g N D L) (hN : Even N) (N₀ : N ≠ 0) {m m' : ℕ} (hm : m ≤ m') (hD : m' ≤ D) :
    AddLeAddLeftCondition N m o.Ω fun j : Fin (negOneSmul g N m') => j.1 • o.a :=
  fun _ _ hn hQ z => o.evalEqZero_9 hN N₀ hQ (hn.trans hm) hD fun j hj => z ⟨j, hj⟩

theorem valueNonneg_304 [NumberField L] {y : ℕ → toLexInProof (Fin g) N → L} {η : ℝ} (h : FilterAtTopCondition_3 y η) :
    0 ≤ η := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨j, k, j₀⟩ := ((h ε hε).and (Filter.eventually_gt_atTop 0)).exists
  exact nonneg_of_mul_nonneg_left ((logHeight_nonneg _).trans k) (by positivity)

theorem ClosedDimCondition.heightLeFinrank_3 [NumberField L] (o : ClosedDimCondition g N D L) {η : ℝ} (h : FilterAtTopCondition_3 o.y η) (N₀ : N ≠ 0)
    (hN : Even N) (j : ℕ) : logHeight (o.y j) ≤ η * j ^ 2 + logHeight (o.y 0) + 4 ^ g * finrank ℚ L := by
  have c₀ : (0 : ℝ) ≤ 4 ^ g * finrank ℚ L := by positivity
  rcases j.eq_zero_or_pos with rfl | j₀
  · simp
  have step (n : ℕ) := logHeightBound_40 o.pNeEval N₀ hN (o.addSubgroupInProof_4 n) (mul_smul 2 n o.a ▸ o.addSubgroupInProof_4 (2 * n))
    (zero_smul ℕ o.a ▸ o.addSubgroupInProof_4 0)
  generalize (4 : ℝ) ^ g * finrank ℚ L = c at *
  have iterate (i : ℕ) : 4 ^ i * (logHeight (o.y j) - logHeight (o.y 0) - c) ≤
      logHeight (o.y (2 ^ i * j)) - logHeight (o.y 0) - c := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc]
      linarith [step (2 ^ i * j)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have j₁ : (0 : ℝ) < j ^ 2 := by positivity
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 (h (ε / j ^ 2) (by positivity))
  have k := hn (2 ^ n * j) (n.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ j₀))
  rw [Nat.cast_mul, mul_pow, Nat.cast_pow, ← pow_mul, mul_comm n 2, pow_mul, mul_left_comm, add_mul,
    div_mul_cancel₀ _ j₁.ne', show ((2 : ℕ) : ℝ) ^ 2 = 4 by norm_num] at k
  have := le_of_mul_le_mul_left ((iterate n).trans (by linarith [logHeight_nonneg (o.y 0)] : _ ≤ 4 ^ n * (η * j ^ 2 + ε)))
    (by positivity)
  linarith

theorem ClosedDimCondition.logHeightBound_22 [NumberField L] (o : ClosedDimCondition g N D L) {η : ℝ} (h : FilterAtTopCondition_3 o.y η) (N₀ : N ≠ 0)
    (hN : Even N) (hd : finrank ℚ L ≤ d) {m : ℕ} (j : Fin m) :
    logHeight (o.y j) ≤ η * m ^ 2 + logHeight (o.y 0) + 4 ^ g * d := by
  have := valueNonneg_304 h
  refine (o.heightLeFinrank_3 h N₀ hN j).trans ?_
  gcongr
  exact j.2.le

theorem ClosedDimCondition.hLtLogHeight [NumberField L] (o : ClosedDimCondition g N D L) (g₀ : g ≠ 0) (N₀ : N ≠ 0) (hN : Even N)
    (hd : finrank ℚ L ≤ d) (H : ℕ) (hD : 1 + sumInProof_2 (3 ^ (H + d)) ≤ D) :
    ∃ j < negOneSmul g N (1 + sumInProof_2 (3 ^ (H + d))), H < logHeight (o.y j) := by
  obtain ⟨B, hB⟩ : ∃ B, B = 3 ^ (H + d) := ⟨_, rfl⟩
  obtain ⟨Z, card, mem⟩ := xMemZ (flatMapComputableGt ((B * B) ^ B * 2 ^ B * B ^ B) (B + 1))
  rw [← hB] at hD ⊢
  by_contra! low
  obtain ⟨f, free⟩ := existsValuationIdentityFieldIdentity o.pNeEval N₀ hN
  let u : Option (Fin g) := some ⟨0, g₀.bot_lt⟩
  have hom := (isHomogeneous_X ℂ none).mul (IsHomogeneous.prod Z _ _ fun t _ =>
    (isHomogeneous_X ℂ u).sub ((isHomogeneous_X ℂ none).C_mul t))
  refine mul_ne_zero (X_ne_zero _) (Finset.prod_ne_zero_iff.2 fun t _ e => ?_) (free _ _ hom fun a => ?_)
  · simpa [u] using congrArg (eval (Pi.single u 1)) e
  rw [← eval_rename]
  refine o.evalEqZero_9 hN N₀ hom.rename_isHomogeneous (m := 1 + sumInProof_2 B)
    (add_le_add_right ((Finset.card_eq_sum_ones Z).ge.trans card) 1) hD (fun j hj => ?_) a
  obtain ⟨κ, -, e⟩ := o.addSubgroupInProof_4 j
  obtain ⟨l, hl, l₀, root⟩ := foldrEqZero (H := B) o.i
    (hB ▸ (le_add_left hd).trans (Nat.lt_pow_self (by decide)).le) ((mulHeightBoundInProof (o.y j) (f u) (f none)).trans
      (hB ▸ mulHeightLePow ((low j hj).trans (Nat.cast_le.2 le_self_add))))
  rw [eval_rename, map_mul, map_prod, mul_eq_zero, or_iff_not_imp_left]
  refine fun ne => Finset.prod_eq_zero (mem _ l hl l₀ root) ?_
  simp only [e, map_sub, map_mul, eval_X, eval_C, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_div₀] at ne ⊢
  rw [mul_left_comm, div_mul_cancel₀ _ (right_ne_zero_of_mul ne), sub_self]

theorem ClosedDimCondition.logHeightLeMul_2 [NumberField L] {c : ℕ} (o : ClosedDimCondition g N D L) (g₀ : g ≠ 0) (N₀ : N ≠ 0) (hN : Even N)
    {η : ℝ} (hD : 1 + sumInProof_2 (3 ^ (1 + c * 2 + 4 ^ g * d + d)) ≤ D) (hd : finrank ℚ L ≤ d)
    (k : FilterAtTopCondition_3 o.y η) (zero : logHeight (o.y 0) ≤ c * (η + 1)) :
    1 + logHeight (o.y 0) ≤ sumInProof_10 g N d c * η := by
  obtain ⟨j, hj, high⟩ := o.hLtLogHeight g₀ N₀ hN hd (1 + c * 2 + 4 ^ g * d) hD
  have low := o.logHeightBound_22 k N₀ hN hd ⟨j, hj⟩
  have specCommRingCat_9 := valueNonneg_304 k
  unfold sumInProof_10
  generalize negOneSmul g N _ = m at hj low ⊢
  have one : 1 ≤ η * m ^ 2 := not_lt.1 fun lt => by
    have m₁ : (1 : ℝ) ≤ m ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 (by omega))
    have η₁ : (c : ℝ) * η ≤ c * 1 := by gcongr; nlinarith
    push_cast at high
    linarith
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left one (show (0 : ℝ) ≤ 1 + c by positivity)]

theorem ClosedDimCondition.logHeightLeAdd_4 [NumberField L] {e C : ℕ → ℕ → ℕ} (h : ∀ k ≤ d, MvPolynomialCardCondition_16 k (e k) (C k))
    (mvPolynomialInProof_4 : NumberFieldMatrixCondition_5 g N (systemInProof_4 g N)) (N₀ : N ≠ 0) (hN : Even N) (o : ClosedDimCondition g N D L) {η : ℝ}
    (hD : ((List.range (d + 1)).map fun k => boundInProof_2 (e k) g N (denseComputable g N d)).sum ≤ D)
    (hd : finrank ℚ L ≤ d) (k : FilterAtTopCondition_3 o.y η) : logHeight (o.y 0) ≤ rangeBound_4 e C g N d * (η + 1) := by
  have hS {k n} (hk : k ≤ d) (hn : n < bound (e k) (denseInProof_8 g N (denseComputable g N d))) := (rangeBound_3 (C k) hn.le).trans
    (rangeBound_3 (fun k => ((List.range (bound (e k) (denseInProof_8 g N (denseComputable g N d)) + 1)).map (C k)).sum) hk)
  have hW {k} (hk : k ≤ d) := rangeBound_3 (fun k => boundInProof_2 (e k) g N (denseComputable g N d)) hk
  have hr : denseComputable g N d = d * (denseInProof_10 g N + computableInProof_4 d) + 1 := rfl
  unfold rangeBound_4
  generalize (List.map (fun k => boundInProof_2 (e k) g N _) _).sum = W at hW hD ⊢
  generalize (List.map (fun k => (List.map (C k) _).sum) _).sum = S at hS ⊢
  generalize denseComputable g N d = r at hS hW hr ⊢
  generalize systemInProof_4 g N = c at mvPolynomialInProof_4 ⊢
  have specCommRingCat_9 := valueNonneg_304 k
  have H₀ := logHeight_nonneg (o.y 0)
  have low := o.logHeightBound_22 k N₀ hN hd (m := negOneSmul g N W)
  obtain ⟨F, _, _, f, x, hF, metricStrictBound, hx⟩ := finrankLeLog_5 hd (by positivity) low
  generalize computableInProof_4 d = A at metricStrictBound hr
  have rep (j) : IdealSpanCondition (o.i.comp f) (x j) (valuationIdentity_4 N o.Ω (j.1 • o.a)) := by
    obtain ⟨κ, infinitePlaceInProof, q⟩ := o.addSubgroupInProof_4 j
    obtain ⟨u, u₀, q'⟩ := (hx j).1
    exact ⟨_, mul_ne_zero infinitePlaceInProof ((map_ne_zero o.i).2 u₀), q.trans (by ext; simp [q', mul_assoc])⟩
  have := (o.evenGt hN N₀ (hW hF) hD).logHeightBound_16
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

end MatrixNumberFieldCondition_3

theorem fourLtOfLtOfLe : MatrixNumberFieldCondition_3 := by
  intro e C g N d Ω a L _ _ i y η h g₀ hN four mvPowerSeriesPderiv hd hy k T
  have N₀ : N ≠ 0 := (lt_of_lt_of_le (by unfold factorialInProof; positivity) hN).ne'
  have even : Even N := even_iff_two_dvd.2 (.trans (by decide) four)
  let o : MatrixNumberFieldCondition_3.ClosedDimCondition g N (rangeBound_7 e C g N d) L := ⟨Ω, a, i, y, mvPowerSeriesPderiv, hy, T⟩
  have zero := o.logHeightLeAdd_4 (fun t _ => h t) (ltOfLtOfLeUnfold_2 hN four) N₀ even
    (by unfold rangeBound_7; exact Nat.le_add_right _ _) hd k
  refine ⟨o.logHeightLeMul_2 g₀ N₀ even (by unfold rangeBound_7; exact Nat.le_add_left _ _) hd k zero, fun j => ?_⟩
  refine (o.heightLeFinrank_3 k N₀ even j).trans ?_
  gcongr

end ExplicitAbelianVarieties.ThetaHeights
