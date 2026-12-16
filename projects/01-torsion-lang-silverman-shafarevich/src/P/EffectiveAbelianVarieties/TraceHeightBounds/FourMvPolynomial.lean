import P.EffectiveAbelianVarieties.TraceHeightBounds.NegOneSmul
import P.EffectiveAbelianVarieties.ComputableUniformBounds.Dense2
import P.EffectiveAbelianVarieties.TraceHeightBounds.HeightLeFinrank
import P.EffectiveAbelianVarieties.TraceHeightBounds.FinrankLeLog
import P.EffectiveAbelianVarieties.RationalPeriodLattices.MvPolynomial2
import P.EffectiveAbelianVarieties.RiemannForms.ComputableSum

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K IsLeftHeightTheory IsWeightedHomogeneousLogHeightTheory MvPolynomial NumberField Height Module

variable {g N d c : ℕ}

theorem hLtLogHeight_3 (g₀ : g ≠ 0) (N₀ : N ≠ 0) (hN : Even N) (d H : ℕ) : ∃ m : ℕ, ∀ (L : Type) [Field L]
    [NumberField L] (o : MatrixValuationIdentityDenseLogData g N L), finrank ℚ L ≤ d → ∃ j < m, H < logHeight (o.y j) := by
  obtain ⟨B, hB⟩ : ∃ B, B = 3 ^ (H + d) := ⟨_, rfl⟩
  obtain ⟨Z, -, mem⟩ := xMemZ (flatMapComputableGt ((B * B) ^ B * 2 ^ B * B ^ B) (B + 1))
  refine ⟨negOneSmul g N (1 + ∑ _t ∈ Z, 1), fun L _ _ o hd => by_contra fun low => ?_⟩
  push Not at low
  obtain ⟨f, free⟩ := existsValuationIdentityFieldIdentity o.pNeEval N₀ hN
  let u : Option (Fin g) := some ⟨0, g₀.bot_lt⟩
  have hom := (isHomogeneous_X ℂ none).mul (IsHomogeneous.prod Z _ _ fun t _ =>
    (isHomogeneous_X ℂ u).sub ((isHomogeneous_X ℂ none).C_mul t))
  refine mul_ne_zero (X_ne_zero _) (Finset.prod_ne_zero_iff.2 fun t _ e => ?_) (free _ _ hom fun a => ?_)
  · simpa [u] using congrArg (eval (Pi.single u 1)) e
  rw [← eval_rename]
  refine o.evalEqZero_9 hN N₀ hom.rename_isHomogeneous le_rfl (fun j hj => ?_) a
  obtain ⟨κ, -, e⟩ := o.addSubgroupInProof_4 j
  obtain ⟨l, hl, l₀, root⟩ := foldrEqZero (H := B) o.i
    (hB ▸ (le_add_left hd).trans (Nat.lt_pow_self (by decide)).le) ((mulHeightBoundInProof (o.y j) (f u) (f none)).trans
      (hB ▸ mulHeightLePow ((low j hj).trans (Nat.cast_le.2 le_self_add))))
  rw [eval_rename, map_mul, map_prod, mul_eq_zero, or_iff_not_imp_left]
  refine fun ne => Finset.prod_eq_zero (mem _ l hl l₀ root) ?_
  simp only [e, map_sub, map_mul, eval_X, eval_C, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_div₀] at ne ⊢
  rw [mul_left_comm, div_mul_cancel₀ _ (right_ne_zero_of_mul ne), sub_self]

theorem existsLogHeightGcongr (g₀ : g ≠ 0) (N₀ : N ≠ 0) (hN : Even N) {s D : ℕ} (h : NumberFieldFinrankCondition_179 g N d c s) {P : ℤ → Prop}
    (hP : ∀ z, P z → s * Real.log |(z : ℝ)| ≤ D) : ∃ c, SpaceAnalyticOnNhdCondition g N d c P := by
  obtain ⟨m, hm⟩ := hLtLogHeight_3 g₀ N₀ hN d (1 + c * (2 + D) + 4 ^ g * d)
  refine ⟨c + (1 + c * (1 + D)) * m ^ 2, fun L _ _ o η hd p k => ?_⟩
  have zero : logHeight (o.y 0) ≤ c * (η + 1 + D) := (h L o η hd k).trans (by gcongr; exact hP _ p)
  have specCommRingCat_9 := k.valueNonneg_3
  have one : 1 ≤ η * m ^ 2 := not_lt.1 fun lt => by
    obtain ⟨j, hj, high⟩ := hm L o hd
    have m₁ : (1 : ℝ) ≤ m ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 (by omega))
    have η₁ : (c : ℝ) * η ≤ c * 1 := by gcongr; nlinarith
    have : η * j ^ 2 ≤ η * m ^ 2 := by gcongr
    have : (4 : ℝ) ^ g * finrank ℚ L ≤ 4 ^ g * d := by gcongr
    push_cast at high
    linarith [k.heightLeFinrank_3 N₀ hN j]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left one (show (0 : ℝ) ≤ 1 + c * (1 + D) by positivity)]

section
variable {L : Type} [Field L] (o : MatrixValuationIdentityDenseLogData g N L)

theorem MatrixValuationIdentityDenseLogData.matrixIdentityEqOne_2 : valuationIdentity_4 N o.Ω ((0 : ℕ) • o.a) = intermediateFieldInProof_3 N o.Ω := _root_.funext fun b => by
  simp [valuationIdentityEqIntermediate o.pNeEval, algebraicIndependentEqZero, symEqZero, SpanBoundArithmeticActionCondition.oneIdentity, intermediateFieldInProof_3]

theorem MatrixValuationIdentityDenseLogData.eqOrNeEvalGt (hN : Even N) (N₀ : N ≠ 0) {k k' : ℕ} (hk : k ≤ k') :
    AddLeAddLeftCondition N k o.Ω fun j : Fin (negOneSmul g N k') => j.1 • o.a :=
  fun _ _ hn hQ z => o.evalEqZero_9 hN N₀ hQ (hn.trans hk) fun j hj => z ⟨j, hj⟩

variable {o} in
theorem MatrixValuationIdentityDenseLogData.FilterAtTopCondition.logHeightBound_22 [NumberField L] {η : ℝ} (h : o.FilterAtTopCondition η) (N₀ : N ≠ 0)
    (hN : Even N) (hd : finrank ℚ L ≤ d) {m : ℕ} (j : Fin m) :
    logHeight (o.y j) ≤ η * m ^ 2 + logHeight (o.y 0) + 4 ^ g * d := by
  have := h.valueNonneg_3
  refine (h.heightLeFinrank_3 N₀ hN j).trans ?_
  gcongr
  exact j.2.le

end

theorem existsRangeBoundRange (d : ℕ) (T : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : ∃ S, ∀ k ≤ d, ∀ n < T k, C k n ≤ S :=
  ⟨_, fun k hk _ hn => (rangeBound_3 (C k) hn.le).trans
    (rangeBound_3 (fun k => ((List.range (T k + 1)).map (C k)).sum) hk)⟩

theorem existsBound_2 (h : valuationInProof) (mvPolynomialInProof_4 : NumberFieldMatrixCondition_5 g N c) (N₀ : N ≠ 0) (hN : Even N) (d : ℕ) :
    ∃ c, NumberFieldFinrankCondition_179 g N d c 1 := by
  obtain ⟨e, C, h⟩ := h
  obtain ⟨S, hS⟩ := existsRangeBoundRange d (fun _ => bound e (denseInProof_8 g N (denseInProof_10 g N + 1))) fun k n => C n k
  obtain ⟨m, hm⟩ : ∃ m, negOneSmul g N (boundInProof_2 e g N (denseInProof_10 g N + 1)) = m := ⟨_, rfl⟩
  refine ⟨denseInProof_10 g N * m ^ 2 + (denseInProof_10 g N + 1) * (c + 4 ^ g + 1) * d + S, fun L _ _ o η hd k => ?_⟩
  have D₀ : 0 ≤ Real.log |(discr L : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  have specCommRingCat_9 := k.valueNonneg_3
  have H₀ := logHeight_nonneg (o.y 0)
  have := (o.eqOrNeEvalGt hN N₀ le_rfl).logHeightBound_16 (τ := S * (1 + Real.log |(discr L : ℝ)|))
    (fun n σ ν B _ _ _ _ _ _ β ρ a b => h n σ ν B β ρ a b L) (fun n hn => by gcongr; exact hS _ hd n hn) mvPolynomialInProof_4 o.pNeEval
    N₀ hN (fun j => o.addSubgroupInProof_4 j) (by positivity) (k.logHeightBound_22 N₀ hN hd) (o.matrixIdentityEqOne_2 ▸ o.addSubgroupInProof_4 0)
  have d₁ : (finrank ℚ L : ℝ) ≤ d := Nat.cast_le.2 hd
  rw [hm] at this
  generalize denseInProof_10 g N = K at this ⊢
  generalize Real.log |(discr L : ℝ)| = D at this D₀ ⊢
  push_cast at this ⊢
  nlinarith [mul_le_mul_of_nonneg_left d₁ (show (0 : ℝ) ≤ (K + 1) * c + K by positivity),
    show (0 : ℝ) ≤ K * m ^ 2 * (1 + D) + (K + 1) * (c + 4 ^ g + 1) * d * (η + D) + S * η + (4 ^ g + 1) * d by
      positivity]

theorem existsBound (h : PderivCondition) (mvPolynomialInProof_4 : NumberFieldMatrixCondition_5 g N c) (N₀ : N ≠ 0) (hN : Even N) (d : ℕ) :
    ∃ c, NumberFieldFinrankCondition_179 g N d c 0 := by
  choose e C h using h
  obtain ⟨A, hA⟩ := finrankLeLog_7 d
  obtain ⟨r, hr⟩ : ∃ r, r = d * (denseInProof_10 g N + A) + 1 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ := existsRangeBoundRange d (fun k => bound (e k) (denseInProof_8 g N r)) C
  obtain ⟨W, hW⟩ := existsRangeBoundRange d (fun _ => 1) fun k _ => boundInProof_2 (e k) g N r
  refine ⟨r * (negOneSmul g N W ^ 2 + (d * c + 4 ^ g + 1) * d + 1) + d * S, fun L _ _ o η hd k => ?_⟩
  have specCommRingCat_9 := k.valueNonneg_3
  have H₀ := logHeight_nonneg (o.y 0)
  have low := k.logHeightBound_22 N₀ hN hd (m := negOneSmul g N W)
  obtain ⟨F, _, _, f, x, hF, metricStrictBound, hx⟩ := hA L _ _ _ _ hd (by positivity) low
  have rep (j) : IdealSpanCondition (o.i.comp f) (x j) (valuationIdentity_4 N o.Ω (j.1 • o.a)) := by
    obtain ⟨κ, infinitePlaceInProof, q⟩ := o.addSubgroupInProof_4 j
    obtain ⟨u, u₀, q'⟩ := (hx j).1
    exact ⟨_, mul_ne_zero infinitePlaceInProof ((map_ne_zero o.i).2 u₀), q.trans (by ext; simp [q', mul_assoc])⟩
  have := (o.eqOrNeEvalGt hN N₀ (hW _ hF 0 one_pos)).logHeightBound_16
    (fun n σ ν B _ _ _ _ _ _ β ρ a b => h _ n σ ν B β ρ a b F rfl)
    (fun n hn => add_le_add metricStrictBound (Nat.cast_le.2 (hS _ hF n hn))) mvPolynomialInProof_4 o.pNeEval N₀ hN rep (by positivity)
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

theorem fourMvPolynomial : FactorialValuationCondition := by
  intro g N d g₀ hN four
  obtain ⟨c, -, hc⟩ := mvPolynomialInProof_4
  have N₀ : N ≠ 0 := (lt_of_lt_of_le (by unfold factorialInProof; positivity) hN).ne'
  have even : Even N := even_iff_two_dvd.2 (.trans (by decide) four)
  refine ⟨fun h => (existsBound h (hc g N hN four) N₀ even d).elim fun _ k =>
    existsLogHeightGcongr g₀ N₀ even k (D := 0) (by simp), fun h => ?_⟩
  obtain ⟨c', k⟩ := existsBound_2 h (hc g N hN four) N₀ even d
  refine ⟨⟨c', k⟩, fun D => existsLogHeightGcongr g₀ N₀ even k (D := D) fun z hz => ?_⟩
  rw [Nat.cast_one, one_mul, ← Int.cast_abs, ← Nat.cast_natAbs]
  exact (Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2 hz)

end ExplicitAbelianVarieties
