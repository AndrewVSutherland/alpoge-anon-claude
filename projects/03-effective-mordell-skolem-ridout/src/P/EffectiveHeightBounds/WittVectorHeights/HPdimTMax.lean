module
public import P.EffectiveHeightBounds.WittVectorHeights.Omega

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial NumberField Height Module depthInProof PadicValNatData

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

private lemma xLeMul_10 {x c c' j : ℝ} (hj : 0 ≤ j) (hc : c ≤ c') (h : x ≤ c * j) :
    x ≤ c' * j :=
  h.trans (mul_le_mul_of_nonneg_right hc hj)

private lemma arithmeticEqLog_3 {n : ℤ} (hn : 0 < n) : Arithmetic.intLogHeight n = Real.log n := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold Arithmetic.intLogHeight
  rw [abs_of_pos (by linarith), max_eq_right hn₁]

private lemma arithmeticLeLog_5 {x n : ℤ} {c : ℝ} (hn : 0 < n) (hx : |(x : ℝ)| ≤ n * Real.exp c) :
    Arithmetic.intLogHeight x ≤ Real.log n + max c 0 := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have he : Real.exp c ≤ Real.exp (max c 0) := Real.exp_le_exp.mpr (le_max_left _ _)
  have he₁ : 1 ≤ Real.exp (max c 0) := Real.one_le_exp (le_max_right _ _)
  unfold Arithmetic.intLogHeight
  rw [← Real.log_exp (max c 0), ← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (lt_max_of_lt_left one_pos)
  apply max_le
  · nlinarith
  · exact hx.trans (mul_le_mul_of_nonneg_left he (by linarith))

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

theorem hPdimTMax : PadicValNatCondition_5 := by
  intro scaleInProof_5 computableInProof_175 hMulNonneg_2 errInProof_14 computableInProof_174 hPdimT evalEvalInProof_14 hCardIdentity_45 hPdimTConj_2 conjInProof hPdimTConj 𝒞 g e d ε hg hε
  refine ⟨⌈2 / ε⌉₊ + 1, fun a ha d₀ d' a' a₀ α => ?_⟩
  obtain ⟨HasDerivAtCondition, pderivInProof_11⟩ := scaleInProof_5 𝒞
  obtain ⟨C₁, hC₁⟩ := computableInProof_175 𝒞 g d (max (max (𝒞.k₁ : ℝ) HasDerivAtCondition) 0) a₀ α
  obtain ⟨C₂, hC₂⟩ := hMulNonneg_2 𝒞 g d (max (max (𝒞.k₁ : ℝ) HasDerivAtCondition) 0) C₁ a₀ α
  obtain ⟨C₃, hValuePos_31⟩ := errInProof_14 𝒞 g d (max (max (𝒞.k₁ : ℝ) HasDerivAtCondition) 0) (max C₁ C₂) a₀ α
  obtain ⟨c₀, C₄, -, hValueNonneg_45⟩ := computableInProof_174 𝒞 g d (max (max (𝒞.k₁ : ℝ) HasDerivAtCondition) 0) (max (max C₁ C₂) C₃) a₀ α
  obtain ⟨C₅, hOneBound_52⟩ := hPdimT 𝒞 g d (max (max (𝒞.k₁ : ℝ) HasDerivAtCondition) 0) C₄ c₀ a₀ α
  obtain ⟨C₆, hValueNonneg_59⟩ := evalEvalInProof_14 𝒞 g d (max (max (𝒞.k₁ : ℝ) HasDerivAtCondition) 0) (max C₁ C₄) a₀ α
  obtain ⟨C₇, hOneBound_60⟩ :=
    hPdimTConj_2 𝒞 g e d (max (max (𝒞.k₁ : ℝ) HasDerivAtCondition) 0) (max (max C₁ C₄) (max C₂ C₅)) a₀ α
  obtain ⟨C₈, arithmeticCondition_171⟩ := conjInProof 𝒞 g e d (max (max (𝒞.k₁ : ℝ) HasDerivAtCondition) 0) C₁ c₀ a₀ α
  have hsum : (0 : ℝ) ≤ a + a' + 1 := by positivity
  obtain ⟨C, hC₀, hDen_7, hDen_17, hDen_9, hDen_10, hDen_13⟩ : ∃ C : ℝ, 0 ≤ C ∧ 2 * |C₂| ≤ C ∧ C₅ ≤ C ∧
      C₆ ≤ C ∧ 2 * |C₇| * (a + a' + 1) + 1 ≤ C ∧ |C₈| * (a + a' + 1) ≤ C := by
    have h₇ : 0 ≤ 2 * |C₇| * (a + a' + 1) + 1 := by positivity
    have h₈ : 0 ≤ |C₈| * (a + a' + 1) := by positivity
    refine ⟨2 * |C₂| + |C₅| + |C₆| + (2 * |C₇| * (a + a' + 1) + 1) + |C₈| * (a + a' + 1),
      ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith [abs_nonneg C₂, abs_nonneg C₅, abs_nonneg C₆, le_abs_self C₅, le_abs_self C₆]
  refine ⟨C, ?_⟩
  intro L L' _ _ _ _ _ hL hL' hd t y hadj hrel hΔ ht hContradiction
  subst hL hL'
  set K : ℝ := max (max (𝒞.k₁ : ℝ) HasDerivAtCondition) 0 with hK
  have hN : logHeightFinrank t = logHeight t / (finrank ℚ L : ℝ) := rfl
  rw [← hN] at hContradiction
  have hJImpl : 0 ≤ logHeightFinrank t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have hJ₁ : 0 ≤ logHeightFinrank t + 1 := by linarith
  have hg₀ : (0 : ℝ) < g := by exact_mod_cast hg
  have hδ : 0 ≤ Real.log |(discr L : ℝ)| / finrank ℚ L := by
    refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
    have h₁ : (1 : ℤ) ≤ |discr L| := Int.one_le_abs (discr_ne_zero L)
    have h₂ : ((|discr L| : ℤ) : ℝ) = |(discr L : ℝ)| := Int.cast_abs
    rw [← h₂]
    exact_mod_cast h₁
  have hELeJ : 0 ≤ ((e : ℝ) + ε) * logHeightFinrank t := mul_nonneg (by positivity) hJImpl
  have hOneBound_51 : 0 ≤ (g : ℝ) * (Real.log |(discr L : ℝ)| / finrank ℚ L) := mul_nonneg hg₀.le hδ
  have hW : ∃ f, aeval (𝒞.elimAlgebraMap t y) (𝒞.W f) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h₀ : (fun f => aeval (𝒞.elimAlgebraMap t y) (𝒞.W f)) = 0 := funext hcon
    rw [h₀, logHeight_zero, zero_div, mul_zero] at hContradiction
    linarith
  have hTrdegEqBy : Real.log |(discr L : ℝ)| / finrank ℚ L ≤ K * (logHeightFinrank t + 1) := by
    have hsizeInProof_2 := pderivInProof_11 L L' t y hrel
    rw [mul_div_assoc, ← hN] at hsizeInProof_2
    have h₁ := mul_le_mul_of_nonneg_left hsizeInProof_2 hg₀.le
    have h₂ : (g : ℝ) * (Real.log |(discr L : ℝ)| / finrank ℚ L) <
        g * (𝒞.k₁ * logHeightFinrank t + HasDerivAtCondition) := by linarith
    have h₃ := lt_of_mul_lt_mul_left h₂ hg₀.le
    have hk : (𝒞.k₁ : ℝ) ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
    have hch : HasDerivAtCondition ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
    linarith [mul_le_mul_of_nonneg_right hk hJImpl]
  have hgood : 𝒞.FinrankIntermediateFieldCondition d K a₀ α t y := ⟨hd, hadj, hrel, hΔ, ht, hW, hTrdegEqBy⟩
  obtain ⟨D, hDv, hDb, hPowBound_73, hPowBound_75, hValueNonnegIdentity, hComputable_16, hComputable_18⟩ := hC₁ L L' t y hgood
  obtain ⟨ofApply_8, hQQ, hComputable_21, hComputable_17⟩ := hC₂ L L' t y D hgood hDv hDb hPowBound_73 hPowBound_75 hValueNonnegIdentity hComputable_16 hComputable_18
  have hn : 0 < ofApply_8 (den true) := hQQ.1
  have m₁₂ : C₁ ≤ max C₁ C₂ := le_max_left _ _
  obtain ⟨S, hSp, hAddIdentity_10, hSMembership_2⟩ := hValuePos_31 L L' t y D (ofApply_8 (den true)) hgood hDv
    (expExpLeExp m₁₂ hDb) (xLeMul_10 hJ₁ m₁₂ hPowBound_73)
    (xLeMul_10 hJ₁ m₁₂ hPowBound_75) (fun v => xLeMul_10 hJ₁ m₁₂ (hValueNonnegIdentity v))
    (xLeMul_10 hJ₁ m₁₂ hComputable_16) hn (xLeMul_10 hJ₁ (le_max_right _ _) hComputable_21)
  have hMaxEqLeTrans_7 : C₁ ≤ max (max C₁ C₂) C₃ := le_trans m₁₂ (le_max_left _ _)
  obtain ⟨subringMvPowerSeries, hCNeAdd, hDen_4, hS₁, hS₂, hMvPolynomialIdentity_13, hIccStrictBound, hDen_5, hDen_6⟩ := hValueNonneg_45 L L' t y D (ofApply_8 (den true)) S hgood
    hDv (expExpLeExp hMaxEqLeTrans_7 hDb) (fun v => xLeMul_10 hJ₁ hMaxEqLeTrans_7 (hValueNonnegIdentity v)) hSp hAddIdentity_10
    (xLeMul_10 hJ₁ (le_max_right _ _) hSMembership_2)
  obtain ⟨hXInProof_4, hSumPiEquivProdPi, hHPdimT, hHPdimT_3, hHPdimT_2⟩ := hOneBound_52 L L' t y subringMvPowerSeries S hSp hgood hCNeAdd hDen_4 hS₁ hS₂ hIccStrictBound hDen_5 hDen_6
  have hnS : 0 < hXInProof_4 (den false) := hSumPiEquivProdPi.1
  obtain ⟨inlInrCone, pointSubmodule_4, hLeRfl⟩ := hValueNonneg_59 L L' t y D subringMvPowerSeries hgood hDv hCNeAdd
    (xLeMul_10 hJ₁ (le_max_left _ _) hPowBound_73) (xLeMul_10 hJ₁ (le_max_right _ _) hS₁)
    (xLeMul_10 hJ₁ (le_max_left _ _) hPowBound_75) (xLeMul_10 hJ₁ (le_max_right _ _) hMvPolynomialIdentity_13)
  have m₁ : C₁ ≤ max (max C₁ C₄) (max C₂ C₅) := le_trans (le_max_left _ _) (le_max_left _ _)
  have m₄ : C₄ ≤ max (max C₁ C₄) (max C₂ C₅) := le_trans (le_max_right _ _) (le_max_left _ _)
  have m₂ : C₂ ≤ max (max C₁ C₄) (max C₂ C₅) := le_trans (le_max_left _ _) (le_max_right _ _)
  have hMaxEqLeTrans : C₅ ≤ max (max C₁ C₄) (max C₂ C₅) := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨hValuationIdentity_3, hMvPolynomialIdentity_7⟩ := hOneBound_60 a a' L L' t y D subringMvPowerSeries (ofApply_8 (den true)) (hXInProof_4 (den false)) hgood hDv hCNeAdd
    (xLeMul_10 hJ₁ m₁ hPowBound_75) (xLeMul_10 hJ₁ m₄ hS₂)
    (xLeMul_10 hJ₁ m₁ hComputable_16) (xLeMul_10 hJ₁ m₄ hDen_5)
    (xLeMul_10 hJ₁ m₄ hMvPolynomialIdentity_13) hn hnS (xLeMul_10 hJ₁ m₂ hComputable_21)
    (xLeMul_10 hJ₁ hMaxEqLeTrans hHPdimT_3)
  obtain ⟨finiteIndexInProof_22, rpowLeRpowOfExponentLe⟩ := hCardIdentity_45 𝒞 (finrank ℚ L) (finrank ℚ L')
    (normAlgebraMap D subringMvPowerSeries (ofApply_8 (den true)) (hXInProof_4 (den false)) g e a a') S hValuationIdentity_3 hSp
  let ζ : depthInProof 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ := inlInr_64 ofApply_8 hXInProof_4 inlInrCone finiteIndexInProof_22
  obtain ⟨hdInProof, hComputable_23⟩ := rpowLeRpowOfExponentLe ζ fun _ => rfl
  have hPolynomialNeFindSpec : D.DenMinpolyCondition _ _ true t y ζ := hQQ
  have hComputable_6 : subringMvPowerSeries.DenMinpolyCondition _ _ false t y ζ := hSumPiEquivProdPi
  have hComputable_4 : InrInlCondition_5 _ _ D subringMvPowerSeries ζ := pointSubmodule_4
  have hDenIdentity_8 : IsCoprimeCondition _ _ (normAlgebraMap D subringMvPowerSeries (ζ (den true)) (ζ (den false)) g e a a') S ζ :=
    hdInProof
  obtain ⟨hAevalIdentity_6, hunit⟩ := hPdimTConj 𝒞 g e d a a' K a₀ α L L' t y D subringMvPowerSeries S ζ hgood hDv hCNeAdd hPolynomialNeFindSpec hComputable_6 hComputable_4 hDenIdentity_8
  have hu : ζ (surjectiveIffValuation 2) = (padicValIntInProof S (normAlgebraMap D subringMvPowerSeries (ofApply_8 (den true)) (hXInProof_4 (den false))
      g e a a').num : ℤ) := by
    rw [hdInProof.2.2.2.1, numIdentity hdInProof]
  have ha₁ : 2 ≤ (a : ℝ) * ε := by
    have h₁ : 2 / ε ≤ (a : ℝ) := by
      have := Nat.le_ceil (2 / ε)
      have h₂ : ((⌈2 / ε⌉₊ + 1 : ℕ) : ℝ) ≤ a := by exact_mod_cast ha
      push_cast at h₂
      linarith
    exact (div_le_iff₀ hε).mp h₁
  have ha₀ : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h; simp at ha₁; linarith
    · exact h
  have hSphereMembership := arithmeticCondition_171 a a' ha₀ L L' t y D subringMvPowerSeries (ofApply_8 (den true)) (hXInProof_4 (den false)) S hgood hDv hDb hSp hAddIdentity_10
    hn hCNeAdd hDen_4 hnS hHPdimT
  have hArithmeticEqLog : Arithmetic.intLogHeight (ofApply_8 (den true)) = Real.log (ofApply_8 (den true)) := arithmeticEqLog_3 hn
  have hd₁ : (1 : ℝ) ≤ finrank ℚ L' := by exact_mod_cast Module.finrank_pos
  have ha₂ : (1 : ℝ) ≤ a := by exact_mod_cast ha₀
  have hMaxEqMaxLe_9 : max C₂ 0 ≤ |C₂| := max_le (le_abs_self _) (abs_nonneg _)
  refine ⟨ζ, hAevalIdentity_6, hunit, ?_, ?_, ?_, ?_⟩
  · rw [hu]
    exact_mod_cast valuePos_65 hSp _
  · intro l
    change Arithmetic.intLogHeight (ζ l) ≤ C * (logHeightFinrank t + 1)
    rcases l with ⟨c, l⟩ | l | i
    · cases c
      · exact xLeMul_10 hJ₁ hDen_17 (hHPdimT_2 _ rfl)
      · have h₁ := arithmeticLeLog_5 hn (hComputable_17 (Sum.inl (true, l)) rfl)
        have h₂ := mul_le_mul_of_nonneg_right (le_abs_self C₂) hJ₁
        have h₃ := mul_le_mul_of_nonneg_right hDen_7 hJ₁
        change Arithmetic.intLogHeight (ofApply_8 _) ≤ C * (logHeightFinrank t + 1)
        linarith [mul_nonneg (abs_nonneg C₂) hJImpl]
    · exact xLeMul_10 hJ₁ hDen_9 (hLeRfl l)
    · have h₁ := hComputable_23 i
      have h₂ := mul_le_mul_of_nonneg_right (le_abs_self C₇)
        (mul_nonneg hsum hJ₁)
      have h₃ := mul_le_mul_of_nonneg_right hDen_10 hJ₁
      change Arithmetic.intLogHeight (finiteIndexInProof_22 i) ≤ C * (logHeightFinrank t + 1)
      linarith
  · intro l hl
    rcases l with ⟨c, l⟩ | l
    · cases c
      · exact absurd hl (by simp [inlInProof_9])
      · have h₁ := arithmeticLeLog_5 hn (hComputable_17 (Sum.inl (true, l)) rfl)
        change Arithmetic.intLogHeight (ofApply_8 _) ≤ Arithmetic.intLogHeight (ofApply_8 (den true)) + C
        rw [hArithmeticEqLog]
        linarith [abs_nonneg C₂]
    · exact absurd hl (by simp [inlInProof_9])
  · change (a' : ℝ) * Arithmetic.intLogHeight (ofApply_8 (den true)) + ε * a * (logHeight t / finrank ℚ L) / 2 ≤
      Real.log ((ζ (surjectiveIffValuation 2) : ℤ) : ℝ)
    rw [hu, hArithmeticEqLog, ← hN, Int.cast_natCast]
    set Q := (g : ℝ) * (logHeight (fun f => aeval (𝒞.elimAlgebraMap t y) (𝒞.W f)) / finrank ℚ L') -
      e * logHeightFinrank t - g * (Real.log |(discr L : ℝ)| / finrank ℚ L) with hQ
    have hQ₁ : ε * logHeightFinrank t + C < Q := by rw [hQ]; linarith
    have sumBound : (1 : ℝ) ≤ a * finrank ℚ L' := one_le_mul_of_one_le_of_one_le ha₂ hd₁
    have h₁ := mul_le_mul_of_nonneg_left hQ₁.le (by positivity : (0 : ℝ) ≤ a * finrank ℚ L')
    have h₂ : (a : ℝ) * ε / 2 ≤ finrank ℚ L' * ((a : ℝ) * ε - 1) := by
      have h := mul_le_mul_of_nonneg_right hd₁ (by linarith : (0 : ℝ) ≤ a * ε - 1)
      linarith
    have h₃ := mul_le_mul_of_nonneg_right h₂ hJImpl
    have h₄ := mul_le_mul_of_nonneg_right sumBound hC₀
    have h₅ := mul_le_mul_of_nonneg_right (le_abs_self C₈) hsum
    linarith

end Arithmetic.AbelianHeights
