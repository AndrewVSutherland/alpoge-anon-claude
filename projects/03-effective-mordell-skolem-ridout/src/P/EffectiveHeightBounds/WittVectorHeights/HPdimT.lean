module
public import P.EffectiveHeightBounds.WittVectorHeights.ComputableCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial NumberField Height Module depthInProof PadicValNatData

private def maxInProof_99 (F : ℕ → ℕ) (M : ℕ) : ℕ := max M (F M)

private lemma mLeMax (F : ℕ → ℕ) (M : ℕ) : M ≤ maxInProof_99 F M := le_max_left _ _

private lemma maxBound_105 (F : ℕ → ℕ) (M : ℕ) : F M ≤ maxInProof_99 F M := le_max_right _ _

private def maxInProof_94 (naturalInProof_55 F₁ F₂ F₃ c₀ F₄ naturalInProof_61 naturalInProof_64 : ℕ → ℕ) (naturalInProof_67 naturalInProof_77 : ℕ → ℕ → ℕ)
    (N a a' : ℕ) : ℕ :=
  let M₁ := maxInProof_99 F₁ (maxInProof_99 naturalInProof_55 N)
  let M₃ := maxInProof_99 F₃ (maxInProof_99 F₂ M₁)
  let M₄ := maxInProof_99 F₄ M₃
  let M₅ := max M₄ (naturalInProof_67 M₄ (c₀ M₃))
  2 * F₂ M₁ + naturalInProof_67 M₄ (c₀ M₃) + naturalInProof_61 M₅ + (2 * naturalInProof_64 M₅ * (a + a' + 1) + 1) +
    naturalInProof_77 M₅ (c₀ M₃) * (a + a' + 1)

private lemma computableGtMax_6 {naturalInProof_55 F₁ F₂ F₃ c₀ F₄ naturalInProof_61 naturalInProof_64 : ℕ → ℕ}
    {naturalInProof_67 naturalInProof_77 : ℕ → ℕ → ℕ} (computableInProof_162 : Computable naturalInProof_55) (computableInProof_161 : Computable F₁) (computableInProof_169 : Computable F₂)
    (computableInProof_166 : Computable F₃) (computableInProof_147 : Computable c₀) (computableInProof_160 : Computable F₄) (computableInProof_165 : Computable naturalInProof_61)
    (computableInProof_171 : Computable naturalInProof_64) (computableInProof_159 : Computable₂ naturalInProof_67) (computableInProof_164 : Computable₂ naturalInProof_77) :
    Computable (fun x : ℕ × ℕ × ℕ × ℕ =>
      maxInProof_94 naturalInProof_55 F₁ F₂ F₃ c₀ F₄ naturalInProof_61 naturalInProof_64 naturalInProof_67 naturalInProof_77 x.1 x.2.2.1 x.2.2.2) := by
  have coeffIdentity : ∀ {f h : ℕ × ℕ × ℕ × ℕ → ℕ}, Computable f → Computable h →
      Computable fun x => f x + h x := fun hf hh => Primrec.nat_add.to_comp.comp hf hh
  have coeffMemW : ∀ {f h : ℕ × ℕ × ℕ × ℕ → ℕ}, Computable f → Computable h →
      Computable fun x => f x * h x := fun hf hh => Primrec.nat_mul.to_comp.comp hf hh
  have hComputable_12 : ∀ {f h : ℕ × ℕ × ℕ × ℕ → ℕ}, Computable f → Computable h →
      Computable fun x => max (f x) (h x) := fun hf hh => Primrec.nat_max.to_comp.comp hf hh
  have cS : ∀ {F : ℕ → ℕ} {f : ℕ × ℕ × ℕ × ℕ → ℕ}, Computable F → Computable f →
      Computable fun x => maxInProof_99 F (f x) := fun hF hf => hComputable_12 hf (hF.comp hf)
  have computableGtC : ∀ k : ℕ, Computable fun _ : ℕ × ℕ × ℕ × ℕ => k := fun k => Computable.const k
  have hN : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.1 := Computable.fst
  have hA : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.1 + x.2.2.2 + 1 :=
    coeffIdentity (coeffIdentity (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd))) (computableGtC 1)
  have hM₁ := cS computableInProof_161 (cS computableInProof_162 hN)
  have hComputable := cS computableInProof_166 (cS computableInProof_169 hM₁)
  have hc := computableInProof_147.comp hComputable
  have hComputable_2 := cS computableInProof_160 hComputable
  have h₅ := computableInProof_159.comp hComputable_2 hc
  have hComputable_11 := hComputable_12 hComputable_2 h₅
  exact coeffIdentity (coeffIdentity (coeffIdentity (coeffIdentity (coeffMemW (computableGtC 2) (computableInProof_169.comp hM₁)) h₅) (computableInProof_165.comp hComputable_11))
    (coeffIdentity (coeffMemW (coeffMemW (computableGtC 2) (computableInProof_171.comp hComputable_11)) hA) (computableGtC 1))) (coeffMemW (computableInProof_164.comp hComputable_11 hc) hA)

private lemma hstInProof {𝒞 : Cone} {N M : ℕ} (h : 𝒞.CardEqnCondition N) (hNM : N ≤ M) :
    𝒞.CardEqnCondition M := by
  obtain ⟨rangeEqTop, q, hspanImpl, hcard, hG, hq, hθ, hη, hΦ, hA, hwt, hk, hW, hΔ, heq⟩ := h
  have hZImpl : (N : ℤ) ≤ M := by exact_mod_cast hNM
  refine ⟨rangeEqTop, q, hspanImpl, hcard.trans hNM,
    fun G hG' => ⟨(hG G hG').1.trans hNM, fun a => ((hG G hG').2 a).trans hZImpl⟩,
    fun y => ⟨(hq y).1, (hq y).2.1, (hq y).2.2.1.trans hNM,
      fun k => ⟨((hq y).2.2.2 k).1.trans hNM, fun a => (((hq y).2.2.2 k).2 a).trans hZImpl⟩⟩,
    hθ.trans hNM, hη.trans hNM, hΦ.trans hNM, hA.trans hNM, fun y => (hwt y).trans hNM,
    hk.trans hNM, fun f => ⟨(hW f).1.trans hNM, fun a => ((hW f).2 a).trans hZImpl⟩,
    fun α => ⟨(hΔ α).1.trans hNM, fun a => ((hΔ α).2 a).trans hZImpl⟩,
    fun α i => ⟨(heq α i).1.trans hNM, fun a => ((heq α i).2 a).trans hZImpl⟩⟩

private lemma nBound_20 {𝒞 : Cone} {N : ℕ} (h : 𝒞.CardEqnCondition N) : 𝒞.k₁ ≤ N := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hk, -⟩ := h
  exact hk

private lemma expExpLeExp {𝒞 : Cone} {L L' : Type} [Field L] [Field L']
    [Algebra L L'] {D : PadicValNatData 𝒞 L L'} {C C' : ℝ}
    {t : 𝒞.θ → L} {y : 𝒞.η → L'} (hC : C ≤ C') (hD : D.ExpValuationIdentityCondition C t y) :
    D.ExpValuationIdentityCondition C' t y := by
  have h₁ : Real.exp C ≤ Real.exp C' := Real.exp_le_exp.mpr hC
  have h₂ : Real.exp (-C') ≤ Real.exp (-C) := Real.exp_le_exp.mpr (neg_le_neg hC)
  obtain ⟨b₁, b₂, b₃, b₄, hLe_60, b₆, hPowEqPowLeOne⟩ := hD
  refine ⟨fun φ => (b₁ φ).trans h₁, fun φ ψ h => h₂.trans (b₂ φ ψ h), fun φ => (b₃ φ).trans h₁,
    fun φ ψ h => h₂.trans (b₄ φ ψ h), fun φ => ?_, fun φ => ?_, fun φ f => (hPowEqPowLeOne φ f).trans h₁⟩
  · obtain ⟨⟨i, hi⟩, hallImpl⟩ := hLe_60 φ
    exact ⟨⟨i, h₂.trans hi⟩, fun v => (hallImpl v).trans h₁⟩
  · obtain ⟨⟨i, hi⟩, hallImpl⟩ := b₆ φ
    exact ⟨⟨i, h₂.trans hi⟩, fun f => (hallImpl f).trans h₁⟩

private lemma xLeMul_5 {x j : ℝ} {c c' : ℕ} (hj : 0 ≤ j) (hc : c ≤ c') (h : x ≤ c * j) :
    x ≤ c' * j :=
  h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hj)

private lemma arithmeticEqLog_3 {n : ℤ} (hn : 0 < n) : Arithmetic.intLogHeight n = Real.log n := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold Arithmetic.intLogHeight
  rw [abs_of_pos (by linarith), max_eq_right hn₁]

private lemma arithmeticLeLog_5 {x n : ℤ} {c : ℝ} (hn : 0 < n) (hc : 0 ≤ c)
    (hx : |(x : ℝ)| ≤ n * Real.exp c) : Arithmetic.intLogHeight x ≤ Real.log n + c := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have he₁ : 1 ≤ Real.exp c := Real.one_le_exp hc
  unfold Arithmetic.intLogHeight
  rw [← Real.log_exp c, ← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (lt_max_of_lt_left one_pos)
  apply max_le
  · nlinarith
  · exact hx

private lemma valuePos_65 {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (A : ℤ) :
    0 < padicValIntInProof S A :=
  Finset.prod_pos fun q hq => pow_pos (hS q hq).pos _

private lemma numIdentity {𝒞 : Cone} {d₀ d' : ℕ} {X : ℚ} {S : Finset ℕ}
    {ζ : depthInProof 𝒞 d₀ d' → ℤ} (h : IsCoprimeCondition d₀ d' X S ζ) : ζ (surjectiveIffValuation 0) = X.num := by
  obtain ⟨h₁, hc, hX, -⟩ := h
  rw [← hX]
  exact (Rat.num_div_eq_of_coprime h₁ (Int.isCoprime_iff_gcd_eq_one.mp hc)).symm

private def inlInr_64 {𝒞 : Cone} {d₀ d' : ℕ} (ofApply_8 hXInProof_4 inlInrCone : depthInProof 𝒞 d₀ d' → ℤ)
    (finiteIndexInProof_22 : Fin 6 → ℤ) : depthInProof 𝒞 d₀ d' → ℤ
  | Sum.inl (true, l) => ofApply_8 (Sum.inl (true, l))
  | Sum.inl (false, l) => hXInProof_4 (Sum.inl (false, l))
  | Sum.inr (Sum.inl l) => inlInrCone (Sum.inr (Sum.inl l))
  | Sum.inr (Sum.inr i) => finiteIndexInProof_22 i

theorem hPdimT_3 : ComputableConditionCondition_18 := by
  rintro ⟨naturalInProof_55, computableInProof_162, scaleInProof_5⟩ ⟨F₁, computableInProof_161, computableInProof_175⟩ ⟨F₂, computableInProof_169, hMulNonneg_2⟩ ⟨F₃, computableInProof_166, errInProof_14⟩ ⟨computableInProof_176, F₄, computableInProof_147, computableInProof_160, computableInProof_174⟩
    ⟨naturalInProof_67, computableInProof_159, hPdimT⟩ ⟨naturalInProof_61, computableInProof_165, evalEvalInProof_14⟩ hCardIdentity_45 ⟨naturalInProof_64, computableInProof_171, hPdimTConj_2⟩ ⟨naturalInProof_77, computableInProof_164, conjInProof⟩ hPdimTConj
  refine ⟨fun n => 2 * (n + 1), fun N _ a a' => maxInProof_94 naturalInProof_55 F₁ F₂ F₃ computableInProof_176 F₄ naturalInProof_61 naturalInProof_64 naturalInProof_67 naturalInProof_77
    N a a', (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ)).to_comp,
    computableGtMax_6 computableInProof_162 computableInProof_161 computableInProof_169 computableInProof_166 computableInProof_147 computableInProof_160 computableInProof_165 computableInProof_171 computableInProof_159 computableInProof_164, ?_⟩
  intro 𝒞 N g e d n h𝒞 hg hCoeffLeN heN hDLeN a ha d₀ d' a' a₀ α L L' _ _ _ _ _ hL hL' hd t y hadj hrel
    hΔ ht hContradiction
  subst hL hL'
  obtain ⟨M₀, hOneBound_23⟩ : ∃ M, M = maxInProof_99 naturalInProof_55 N := ⟨_, rfl⟩
  obtain ⟨M₁, hM₁⟩ : ∃ M, M = maxInProof_99 F₁ M₀ := ⟨_, rfl⟩
  obtain ⟨M₂, hM₂⟩ : ∃ M, M = maxInProof_99 F₂ M₁ := ⟨_, rfl⟩
  obtain ⟨M₃, hComputable⟩ : ∃ M, M = maxInProof_99 F₃ M₂ := ⟨_, rfl⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c, c = computableInProof_176 M₃ := ⟨_, rfl⟩
  obtain ⟨M₄, hComputable_2⟩ : ∃ M, M = maxInProof_99 F₄ M₃ := ⟨_, rfl⟩
  obtain ⟨M₅, hComputable_11⟩ : ∃ M, M = max M₄ (naturalInProof_67 M₄ c₀) := ⟨_, rfl⟩
  have hCdef : maxInProof_94 naturalInProof_55 F₁ F₂ F₃ computableInProof_176 F₄ naturalInProof_61 naturalInProof_64 naturalInProof_67 naturalInProof_77 N a a' =
      2 * F₂ M₁ + naturalInProof_67 M₄ c₀ + naturalInProof_61 M₅ + (2 * naturalInProof_64 M₅ * (a + a' + 1) + 1) +
        naturalInProof_77 M₅ c₀ * (a + a' + 1) := by
    subst hOneBound_23 hM₁ hM₂ hComputable hc₀ hComputable_2 hComputable_11; rfl
  obtain ⟨C₁, hC₁⟩ : ∃ C, C = F₁ M₀ := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C, C = F₂ M₁ := ⟨_, rfl⟩
  obtain ⟨C₃, hValuePos_31⟩ : ∃ C, C = F₃ M₂ := ⟨_, rfl⟩
  obtain ⟨C₄, hValueNonneg_45⟩ : ∃ C, C = F₄ M₃ := ⟨_, rfl⟩
  obtain ⟨C₅, hOneBound_52⟩ : ∃ C, C = naturalInProof_67 M₄ c₀ := ⟨_, rfl⟩
  obtain ⟨C₆, hValueNonneg_59⟩ : ∃ C, C = naturalInProof_61 M₅ := ⟨_, rfl⟩
  obtain ⟨C₇, hOneBound_60⟩ : ∃ C, C = naturalInProof_64 M₅ := ⟨_, rfl⟩
  obtain ⟨C₈, arithmeticCondition_171⟩ : ∃ C, C = naturalInProof_77 M₅ c₀ := ⟨_, rfl⟩
  have n₀ : N ≤ M₀ := hOneBound_23 ▸ mLeMax _ _
  have h₀ : naturalInProof_55 N ≤ M₀ := hOneBound_23 ▸ maxBound_105 _ _
  have n₁ : M₀ ≤ M₁ := hM₁ ▸ mLeMax _ _
  have k₁ : C₁ ≤ M₁ := hC₁ ▸ hM₁ ▸ maxBound_105 _ _
  have n₂ : M₁ ≤ M₂ := hM₂ ▸ mLeMax _ _
  have k₂ : C₂ ≤ M₂ := hC₂ ▸ hM₂ ▸ maxBound_105 _ _
  have n₃ : M₂ ≤ M₃ := hComputable ▸ mLeMax _ _
  have k₃ : C₃ ≤ M₃ := hValuePos_31 ▸ hComputable ▸ maxBound_105 _ _
  have n₄ : M₃ ≤ M₄ := hComputable_2 ▸ mLeMax _ _
  have k₄ : C₄ ≤ M₄ := hValueNonneg_45 ▸ hComputable_2 ▸ maxBound_105 _ _
  have hSummableIdentity : M₄ ≤ M₅ := hComputable_11 ▸ le_max_left _ _
  have hCBound_3 : C₅ ≤ M₅ := hOneBound_52 ▸ hComputable_11 ▸ le_max_right _ _
  set K : ℕ := max 𝒞.k₁ (naturalInProof_55 N) with hK
  have hMaxLeIdentity_4 : K ≤ M₀ := max_le ((nBound_20 h𝒞).trans n₀) h₀
  have hN : logHeightFinrank t = logHeight t / (finrank ℚ L : ℝ) := rfl
  rw [← hN] at hContradiction
  set ε : ℝ := 1 / ((n : ℝ) + 1) with univErase_21
  have hε : 0 < ε := by positivity
  have hJImpl : 0 ≤ logHeightFinrank t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have hJ₁ : 0 ≤ logHeightFinrank t + 1 := by linarith
  have hg₀ : (0 : ℝ) < g := by exact_mod_cast hg
  have hδ : 0 ≤ Real.log |(discr L : ℝ)| / finrank ℚ L := by
    refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
    have h₁ : (1 : ℤ) ≤ |discr L| := Int.one_le_abs (discr_ne_zero L)
    have h₂ : ((|discr L| : ℤ) : ℝ) = |(discr L : ℝ)| := Int.cast_abs
    rw [← h₂]
    exact_mod_cast h₁
  have hC₀ : (0 : ℝ) ≤ (maxInProof_94 naturalInProof_55 F₁ F₂ F₃ computableInProof_176 F₄ naturalInProof_61 naturalInProof_64 naturalInProof_67 naturalInProof_77 N a a' : ℕ) :=
    Nat.cast_nonneg _
  have hELeJ : 0 ≤ ((e : ℝ) + ε) * logHeightFinrank t := mul_nonneg (by positivity) hJImpl
  have hOneBound_51 : 0 ≤ (g : ℝ) * (Real.log |(discr L : ℝ)| / finrank ℚ L) := mul_nonneg hg₀.le hδ
  have hW : ∃ f, aeval (𝒞.elimAlgebraMap t y) (𝒞.W f) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h₀ : (fun f => aeval (𝒞.elimAlgebraMap t y) (𝒞.W f)) = 0 := funext hcon
    rw [h₀, logHeight_zero, zero_div, mul_zero] at hContradiction
    linarith
  have hTrdegEqBy : Real.log |(discr L : ℝ)| / finrank ℚ L ≤ (K : ℝ) * (logHeightFinrank t + 1) := by
    have hsizeInProof_2 := scaleInProof_5 𝒞 N h𝒞 L L' t y hrel
    rw [mul_div_assoc, ← hN] at hsizeInProof_2
    have h₁ := mul_le_mul_of_nonneg_left hsizeInProof_2 hg₀.le
    have h₂ : (g : ℝ) * (Real.log |(discr L : ℝ)| / finrank ℚ L) <
        g * (𝒞.k₁ * logHeightFinrank t + naturalInProof_55 N) := by linarith
    have h₃ := lt_of_mul_lt_mul_left h₂ hg₀.le
    have hk : (𝒞.k₁ : ℝ) ≤ K := by exact_mod_cast le_max_left _ _
    have hch : (naturalInProof_55 N : ℝ) ≤ K := by exact_mod_cast le_max_right _ _
    nlinarith [mul_le_mul_of_nonneg_right hk hJImpl]
  have hgood : 𝒞.FinrankIntermediateFieldCondition d (K : ℝ) a₀ α t y := ⟨hd, hadj, hrel, hΔ, ht, hW, hTrdegEqBy⟩
  have s₀ := hstInProof h𝒞 n₀
  have s₁ := hstInProof h𝒞 (n₀.trans n₁)
  have s₂ := hstInProof h𝒞 (n₀.trans (n₁.trans n₂))
  have s₃ := hstInProof h𝒞 (n₀.trans (n₁.trans (n₂.trans n₃)))
  have s₄ := hstInProof h𝒞 (n₀.trans (n₁.trans (n₂.trans (n₃.trans n₄))))
  have s₅ := hstInProof h𝒞 (n₀.trans (n₁.trans (n₂.trans (n₃.trans (n₄.trans hSummableIdentity)))))
  obtain ⟨D, hDv, hDb, hPowBound_73, hPowBound_75, hValueNonnegIdentity, hComputable_16, hComputable_18⟩ :=
    computableInProof_175 𝒞 M₀ g d K a₀ α s₀ (by omega) (by omega) hMaxLeIdentity_4 L L' t y hgood
  rw [← hC₁] at hDb hPowBound_73 hPowBound_75 hValueNonnegIdentity hComputable_16 hComputable_18
  obtain ⟨ofApply_8, hQQ, hComputable_21, hComputable_17⟩ := hMulNonneg_2 𝒞 M₁ g d K C₁ a₀ α s₁ (by omega) (by omega) (by omega) k₁
    L L' t y D hgood hDv hDb hPowBound_73 hPowBound_75 hValueNonnegIdentity hComputable_16 hComputable_18
  rw [← hC₂] at hComputable_21 hComputable_17
  have hn : 0 < ofApply_8 (den true) := hQQ.1
  have b₁₂ : (C₁ : ℝ) ≤ M₂ := by exact_mod_cast k₁.trans n₂
  obtain ⟨S, hSp, hAddIdentity_10, hSMembership_2⟩ := errInProof_14 𝒞 M₂ g d K M₂ a₀ α s₂ (by omega) (by omega) (by omega) le_rfl
    L L' t y D (ofApply_8 (den true)) hgood hDv (expExpLeExp b₁₂ hDb)
    (xLeMul_5 hJ₁ (k₁.trans n₂) hPowBound_73) (xLeMul_5 hJ₁ (k₁.trans n₂) hPowBound_75)
    (fun v => xLeMul_5 hJ₁ (k₁.trans n₂) (hValueNonnegIdentity v)) (xLeMul_5 hJ₁ (k₁.trans n₂) hComputable_16)
    hn (xLeMul_5 hJ₁ k₂ hComputable_21)
  rw [← hValuePos_31] at hSMembership_2
  have b₁₃ : (C₁ : ℝ) ≤ M₃ := by exact_mod_cast k₁.trans (n₂.trans n₃)
  obtain ⟨-, hLeRfl_9⟩ := computableInProof_174 𝒞 M₃ g d K M₃ a₀ α s₃ (by omega) (by omega) (by omega) le_rfl
  obtain ⟨subringMvPowerSeries, hCNeAdd, hDen_4, hS₁, hS₂, hMvPolynomialIdentity_13, hIccStrictBound, hDen_5, hDen_6⟩ := hLeRfl_9 L L' t y D (ofApply_8 (den true)) S
    hgood hDv (expExpLeExp b₁₃ hDb)
    (fun v => xLeMul_5 hJ₁ (k₁.trans (n₂.trans n₃)) (hValueNonnegIdentity v)) hSp hAddIdentity_10
    (xLeMul_5 hJ₁ k₃ hSMembership_2)
  rw [← hc₀] at hDen_4
  rw [← hValueNonneg_45] at hS₁ hS₂ hMvPolynomialIdentity_13 hIccStrictBound hDen_5 hDen_6
  obtain ⟨hXInProof_4, hSumPiEquivProdPi, hHPdimT, hHPdimT_3, hHPdimT_2⟩ := hPdimT 𝒞 M₄ g d K M₄ c₀ a₀ α s₄ (by omega) (by omega)
    (by omega) le_rfl L L' t y subringMvPowerSeries S hSp hgood hCNeAdd hDen_4 (xLeMul_5 hJ₁ k₄ hS₁)
    (xLeMul_5 hJ₁ k₄ hS₂) (fun v => xLeMul_5 hJ₁ k₄ (hIccStrictBound v))
    (xLeMul_5 hJ₁ k₄ hDen_5) (fun f => xLeMul_5 hJ₁ k₄ (hDen_6 f))
  rw [← hOneBound_52] at hHPdimT_3 hHPdimT_2
  have hnS : 0 < hXInProof_4 (den false) := hSumPiEquivProdPi.1
  have hComputable_9 : C₁ ≤ M₅ := by omega
  have hComputable_8 : C₂ ≤ M₅ := by omega
  have hComputable_10 : C₄ ≤ M₅ := by omega
  obtain ⟨inlInrCone, pointSubmodule_4, hLeRfl⟩ := evalEvalInProof_14 𝒞 M₅ g d K M₅ a₀ α s₅ (by omega) (by omega) (by omega) le_rfl
    L L' t y D subringMvPowerSeries hgood hDv hCNeAdd (xLeMul_5 hJ₁ hComputable_9 hPowBound_73) (xLeMul_5 hJ₁ hComputable_10 hS₁)
    (xLeMul_5 hJ₁ hComputable_9 hPowBound_75) (xLeMul_5 hJ₁ hComputable_10 hMvPolynomialIdentity_13)
  rw [← hValueNonneg_59] at hLeRfl
  obtain ⟨hValuationIdentity_3, hMvPolynomialIdentity_7⟩ := hPdimTConj_2 𝒞 M₅ g e d K M₅ a₀ α s₅ (by omega) (by omega) (by omega) (by omega)
    le_rfl a a' L L' t y D subringMvPowerSeries (ofApply_8 (den true)) (hXInProof_4 (den false)) hgood hDv hCNeAdd
    (xLeMul_5 hJ₁ hComputable_9 hPowBound_75) (xLeMul_5 hJ₁ hComputable_10 hS₂)
    (xLeMul_5 hJ₁ hComputable_9 hComputable_16) (xLeMul_5 hJ₁ hComputable_10 hDen_5)
    (xLeMul_5 hJ₁ hComputable_10 hMvPolynomialIdentity_13) hn hnS (xLeMul_5 hJ₁ hComputable_8 hComputable_21)
    (xLeMul_5 hJ₁ hCBound_3 hHPdimT_3)
  rw [← hOneBound_60] at hMvPolynomialIdentity_7
  obtain ⟨finiteIndexInProof_22, rpowLeRpowOfExponentLe⟩ := hCardIdentity_45 𝒞 (finrank ℚ L) (finrank ℚ L')
    (normAlgebraMap D subringMvPowerSeries (ofApply_8 (den true)) (hXInProof_4 (den false)) g e a a') S hValuationIdentity_3 hSp
  let ζ : depthInProof 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ := inlInr_64 ofApply_8 hXInProof_4 inlInrCone finiteIndexInProof_22
  obtain ⟨hdInProof, hComputable_23⟩ := rpowLeRpowOfExponentLe ζ fun _ => rfl
  have hPolynomialNeFindSpec : D.DenMinpolyCondition _ _ true t y ζ := hQQ
  have hComputable_6 : subringMvPowerSeries.DenMinpolyCondition _ _ false t y ζ := hSumPiEquivProdPi
  have hComputable_4 : InrInlCondition_5 _ _ D subringMvPowerSeries ζ := pointSubmodule_4
  have hDenIdentity_8 : IsCoprimeCondition _ _ (normAlgebraMap D subringMvPowerSeries (ζ (den true)) (ζ (den false)) g e a a') S ζ :=
    hdInProof
  obtain ⟨hAevalIdentity_6, hunit⟩ := hPdimTConj 𝒞 g e d a a' K a₀ α L L' t y D subringMvPowerSeries S ζ hgood hDv hCNeAdd hPolynomialNeFindSpec hComputable_6 hComputable_4
    hDenIdentity_8
  have hu : ζ (surjectiveIffValuation 2) = (padicValIntInProof S (normAlgebraMap D subringMvPowerSeries (ofApply_8 (den true)) (hXInProof_4 (den false))
      g e a a').num : ℤ) := by
    rw [hdInProof.2.2.2.1, numIdentity hdInProof]
  have ha₁ : 2 ≤ (a : ℝ) * ε := by
    have ha' : 2 * (n + 1) ≤ a := ha
    have h₂ : ((2 * (n + 1) : ℕ) : ℝ) ≤ a := by exact_mod_cast ha'
    push_cast at h₂
    rw [univErase_21, mul_one_div, le_div_iff₀ (by positivity)]
    linarith
  have ha₀ : 0 < a := by
    have ha' : 2 * (n + 1) ≤ a := ha
    omega
  have hSphereMembership := conjInProof 𝒞 M₅ g e d K M₅ c₀ a₀ α s₅ (by omega) (by omega) (by omega) (by omega) le_rfl
    a a' ha₀ L L' t y D subringMvPowerSeries (ofApply_8 (den true)) (hXInProof_4 (den false)) S hgood hDv
    (expExpLeExp (by exact_mod_cast hComputable_9) hDb) hSp hAddIdentity_10 hn hCNeAdd hDen_4 hnS hHPdimT
  rw [← arithmeticCondition_171] at hSphereMembership
  have hArithmeticEqLog : Arithmetic.intLogHeight (ofApply_8 (den true)) = Real.log (ofApply_8 (den true)) := arithmeticEqLog_3 hn
  have hd₁ : (1 : ℝ) ≤ finrank ℚ L' := by exact_mod_cast Module.finrank_pos
  have ha₂ : (1 : ℝ) ≤ a := by exact_mod_cast ha₀
  have hsum : (0 : ℝ) ≤ a + a' + 1 := by positivity
  have hcoverAdm : ((maxInProof_94 naturalInProof_55 F₁ F₂ F₃ computableInProof_176 F₄ naturalInProof_61 naturalInProof_64 naturalInProof_67 naturalInProof_77 N a a' : ℕ) : ℝ) =
      2 * (C₂ : ℝ) + C₅ + C₆ + (2 * C₇ * ((a : ℝ) + a' + 1) + 1) + C₈ * ((a : ℝ) + a' + 1) := by
    rw [hCdef, ← hC₂, ← hOneBound_52, ← hValueNonneg_59, ← hOneBound_60, ← arithmeticCondition_171]
    push_cast
    ring
  have c₂ : (0 : ℝ) ≤ C₂ := Nat.cast_nonneg _
  have diagonalInProof_6 : (0 : ℝ) ≤ C₅ := Nat.cast_nonneg _
  have c₆ : (0 : ℝ) ≤ C₆ := Nat.cast_nonneg _
  have hComputableGt_3 : (0 : ℝ) ≤ C₇ := Nat.cast_nonneg _
  have hMapOfNatIdentity : (0 : ℝ) ≤ C₈ := Nat.cast_nonneg _
  have hAddEqMulNonneg_9 : (0 : ℝ) ≤ C₇ * ((a : ℝ) + a' + 1) := mul_nonneg hComputableGt_3 hsum
  have hAddEqMulNonneg_8 : (0 : ℝ) ≤ C₈ * ((a : ℝ) + a' + 1) := mul_nonneg hMapOfNatIdentity hsum
  refine ⟨ζ, hAevalIdentity_6, hunit, ?_, ?_, ?_, ?_⟩
  · rw [hu]
    exact_mod_cast valuePos_65 hSp _
  · intro l
    change Arithmetic.intLogHeight (ζ l) ≤ ((maxInProof_94 naturalInProof_55 F₁ F₂ F₃ computableInProof_176 F₄ naturalInProof_61 naturalInProof_64 naturalInProof_67 naturalInProof_77 N a a' : ℕ) : ℝ) *
      (logHeightFinrank t + 1)
    rw [hcoverAdm]
    set s : ℝ := (a : ℝ) + a' + 1 with hs
    set T : ℝ := 2 * (C₂ : ℝ) + C₅ + C₆ + (2 * C₇ * s + 1) + C₈ * s with hT
    rcases l with ⟨c, l⟩ | l | i
    · cases c
      · have h₁ : Arithmetic.intLogHeight (hXInProof_4 (Sum.inl (false, l))) ≤ C₅ * (logHeightFinrank t + 1) :=
          hHPdimT_2 (Sum.inl (false, l)) rfl
        change Arithmetic.intLogHeight (hXInProof_4 _) ≤ _
        exact h₁.trans (mul_le_mul_of_nonneg_right (by linarith) hJ₁)
      · have h₁ := arithmeticLeLog_5 hn (Nat.cast_nonneg _) (hComputable_17 (Sum.inl (true, l)) rfl)
        have h₂ : (C₂ : ℝ) ≤ C₂ * (logHeightFinrank t + 1) :=
          le_mul_of_one_le_right c₂ (by linarith)
        have h₃ : Arithmetic.intLogHeight (ofApply_8 (Sum.inl (true, l))) ≤ (2 * C₂) * (logHeightFinrank t + 1) := by
          linarith
        change Arithmetic.intLogHeight (ofApply_8 _) ≤ _
        exact h₃.trans (mul_le_mul_of_nonneg_right (by linarith) hJ₁)
    · have h₁ := hLeRfl l
      change Arithmetic.intLogHeight (inlInrCone _) ≤ _
      exact h₁.trans (mul_le_mul_of_nonneg_right (by linarith) hJ₁)
    · have h₁ := hComputable_23 i
      have h₂ : Arithmetic.intLogHeight (finiteIndexInProof_22 i) ≤ (2 * C₇ * s + 1) * (logHeightFinrank t + 1) := by
        calc Arithmetic.intLogHeight (finiteIndexInProof_22 i) ≤ 2 * (C₇ * s * (logHeightFinrank t + 1)) + 1 * (logHeightFinrank t + 1) := by
              linarith
          _ = (2 * C₇ * s + 1) * (logHeightFinrank t + 1) := by ring
      change Arithmetic.intLogHeight (finiteIndexInProof_22 i) ≤ _
      exact h₂.trans (mul_le_mul_of_nonneg_right (by linarith) hJ₁)
  · intro l hl
    change Arithmetic.intLogHeight (ζ l) ≤ Arithmetic.intLogHeight (ζ (den true)) +
      ((maxInProof_94 naturalInProof_55 F₁ F₂ F₃ computableInProof_176 F₄ naturalInProof_61 naturalInProof_64 naturalInProof_67 naturalInProof_77 N a a' : ℕ) : ℝ)
    rw [hcoverAdm]
    rcases l with ⟨c, l⟩ | l
    · cases c
      · exact absurd hl (by simp [inlInProof_9])
      · have h₁ := arithmeticLeLog_5 hn (Nat.cast_nonneg _) (hComputable_17 (Sum.inl (true, l)) rfl)
        change Arithmetic.intLogHeight (ofApply_8 _) ≤ Arithmetic.intLogHeight (ofApply_8 (den true)) + _
        rw [hArithmeticEqLog]
        linarith
    · exact absurd hl (by simp [inlInProof_9])
  · change (a' : ℝ) * Arithmetic.intLogHeight (ofApply_8 (den true)) +
        a * (logHeight t / finrank ℚ L) / (2 * ((n : ℝ) + 1)) ≤
      Real.log ((ζ (surjectiveIffValuation 2) : ℤ) : ℝ)
    rw [hu, hArithmeticEqLog, ← hN, Int.cast_natCast]
    have hABound_6 : (a : ℝ) * logHeightFinrank t / (2 * ((n : ℝ) + 1)) = ε * a * logHeightFinrank t / 2 := by
      rw [univErase_21]
      field_simp
    rw [hABound_6]
    set Q := (g : ℝ) * (logHeight (fun f => aeval (𝒞.elimAlgebraMap t y) (𝒞.W f)) / finrank ℚ L') -
      e * logHeightFinrank t - g * (Real.log |(discr L : ℝ)| / finrank ℚ L) with hQ
    have hQ₁ : ε * logHeightFinrank t + ((maxInProof_94 naturalInProof_55 F₁ F₂ F₃ computableInProof_176 F₄ naturalInProof_61 naturalInProof_64 naturalInProof_67 naturalInProof_77 N a a' : ℕ) :
        ℝ) < Q := by rw [hQ]; linarith
    rw [hcoverAdm] at hQ₁
    have sumBound : (1 : ℝ) ≤ a * finrank ℚ L' := one_le_mul_of_one_le_of_one_le ha₂ hd₁
    have h₁ := mul_le_mul_of_nonneg_left hQ₁.le (by positivity : (0 : ℝ) ≤ a * finrank ℚ L')
    have h₂ : (a : ℝ) * ε / 2 ≤ finrank ℚ L' * ((a : ℝ) * ε - 1) := by
      have h := mul_le_mul_of_nonneg_right hd₁ (by linarith : (0 : ℝ) ≤ a * ε - 1)
      linarith
    have h₃ := mul_le_mul_of_nonneg_right h₂ hJImpl
    have shortInProof_3 : (0 : ℝ) ≤ 2 * (C₂ : ℝ) + C₅ + C₆ + (2 * C₇ * ((a : ℝ) + a' + 1) + 1) +
        C₈ * ((a : ℝ) + a' + 1) := by linarith only [c₂, diagonalInProof_6, c₆, hAddEqMulNonneg_9, hAddEqMulNonneg_8]
    have h₄ := mul_le_mul_of_nonneg_right sumBound shortInProof_3
    linarith only [hSphereMembership, h₁, h₃, h₄, c₂, diagonalInProof_6, c₆, hAddEqMulNonneg_9, hAddEqMulNonneg_8]

end Arithmetic.AbelianHeights
