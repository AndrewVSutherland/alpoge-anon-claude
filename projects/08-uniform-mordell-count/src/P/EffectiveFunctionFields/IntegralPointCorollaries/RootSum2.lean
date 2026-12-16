module
public import P.EffectiveFunctionFields.IntegralPointCorollaries.LiftCondition
public import P.EffectiveFunctionFields.IntegralPointCorollaries.EncardNeMax
public import P.EffectiveFunctionFields.IntegralPointCorollaries.RootFacts2
public import P.EffectiveFunctionFields.IntegralPointCorollaries.LeTransEncardLeEncard
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Corollaries.Integral
open NumberField Height Module Polynomial AbcStatement Arithmetic.V.EffectiveForm Corollaries.ModelValuationSubringFieldAdjoinData Corollaries.Curves

private lemma logNonneg_2 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))

theorem uNeFinrank_2 (rootInProof : NumberFieldCondition_10) (idxInProof : NumberFieldCondition_22)
    (sum : ErrNumberFieldCondition_3) {G : ℕ → ℕ} (fibre : CorollariesCondition_4 G) {F : Type} [Field F] [NumberField F] {a b c : F}
    (hc : c ≠ 0) (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (hN : ((2 * G (2 * 10 ^ 6) + 25 : ℕ) : ℕ∞) < (goodPlaceIntegralPoints a b c).encard) :
    ∃ u : F, u ≠ 0 ∧ ht (u ^ 4 * a) + ht (u ^ 6 * b) ≤
      ht c + 2400 + 400 * (G (2 * 10 ^ 6 + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
  obtain ⟨HasDerivAtCondition, -, hH⟩ := rootInProof
  set N₀ := 2 * G (2 * 10 ^ 6) + 20 with hN₀
  set S := {p ∈ goodPlaceIntegralPoints a b c | p.1 ≠ 0 ∧ p.2 ≠ 0}
  have hS : (N₀ : ℕ∞) < S.encard := by
    by_contra hle
    replace hle := not_lt.mp hle
    have hsub : goodPlaceIntegralPoints a b c ⊆ S ∪
        {p : F × F | p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ (p.1 = 0 ∨ p.2 = 0)} := by
      intro p hp
      by_cases h : p.1 ≠ 0 ∧ p.2 ≠ 0
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp.1, by tauto⟩
    have : (goodPlaceIntegralPoints a b c).encard ≤ ((2 * G (2 * 10 ^ 6) + 25 : ℕ) : ℕ∞) := by
      calc _ ≤ _ := Set.encard_le_encard hsub
        _ ≤ _ := Set.encard_union_le _ _
        _ ≤ (N₀ : ℕ∞) + 5 := add_le_add hle (encardBound_6 a b)
        _ = _ := by rw [hN₀]; push_cast; ring
    exact absurd hN (not_lt.mpr this)
  have hSneImpl : S.Nonempty := Set.encard_pos.mp (zero_le.trans_lt hS)
  have hPolynomialMembership : ∀ p ∈ S, p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b := fun p hp => hp.1.1
  set W := (fun p : F × F => logHeightFinrank_2 a b p.1) '' S
  have hsizeInProof_2 : BddBelow W := ⟨0, by
    rintro _ ⟨p, hp, rfl⟩
    exact (hH F a b p.1 p.2 (hPolynomialMembership p hp) hdisc).1⟩
  obtain ⟨_, ⟨P₀, hP₀, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hSneImpl.image _) (lt_add_one (sInf W))
  have hinf : ∀ p ∈ S, sInf W ≤ logHeightFinrank_2 a b p.1 := fun p hp => csInf_le hsizeInProof_2 ⟨p, hp, rfl⟩
  set u := P₀.1 / P₀.2
  have hu : u ≠ 0 := div_ne_zero hP₀.2.1 hP₀.2.2
  have hBaseChangeIdentity_3 := (idxInProof F a b P₀.1 P₀.2 (hPolynomialMembership P₀ hP₀) hdisc).2
  have hModularFormIdentity : 4 * (u ^ 4 * a) ^ 3 + 27 * (u ^ 6 * b) ^ 2 = u ^ 12 * (4 * a ^ 3 + 27 * b ^ 2) := by ring
  have hinj : Set.InjOn (fun p : F × F => (u ^ 2 * p.1, u ^ 3 * p.2)) S := by
    rintro ⟨x, y⟩ - ⟨x', y'⟩ - h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨mul_left_cancel₀ (pow_ne_zero _ hu) h.1, mul_left_cancel₀ (pow_ne_zero _ hu) h.2⟩
  have hT : ∀ p ∈ (fun p : F × F => (u ^ 2 * p.1, u ^ 3 * p.2)) '' S,
      p.2 ^ 2 = p.1 ^ 3 + u ^ 4 * a * p.1 + u ^ 6 * b ∧ ∀ w : FinitePlace F, w 6 = 1 → w c = 1 →
        w (u ^ 4 * a) ≤ 1 → w (u ^ 6 * b) ≤ 1 → w (4 * (u ^ 4 * a) ^ 3 + 27 * (u ^ 6 * b) ^ 2) = 1 →
          w p.1 ≤ 1 := by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨?_, fun w hw hw' ha hb hD => hp.1.2 w u hw hw' ha hb (by rw [← hModularFormIdentity]; exact hD)⟩
    dsimp only
    linear_combination u ^ 6 * hPolynomialMembership p hp
  have hk : 10 ^ 4 * (199 + 1) = 2 * 10 ^ 6 := by norm_num
  obtain ⟨_, ⟨p, hp, rfl⟩, hpleImpl⟩ := sum G (fun _ _ => True) (fun g d L => G (g + d) * (1 + L)) fibre 199 F
    (u ^ 4 * a) (u ^ 6 * b) c _ trivial hc (by rw [hModularFormIdentity]; exact mul_ne_zero (pow_ne_zero _ hu) hdisc) hT
    (by rw [hinj.encard_image, hk]; exact hS)
  have hinv := (hH F a b p.1 p.2 (hPolynomialMembership p hp) hdisc).2.2.1 u hu
  rw [hinv, hk] at hpleImpl
  refine ⟨u, hu, ?_⟩
  set L := Real.log |(discr F : ℝ)|
  set E : ℝ := (G (2 * 10 ^ 6 + finrank ℚ F) : ℝ) * (1 + L) with hE
  have hE0 : 0 ≤ E := mul_nonneg (Nat.cast_nonneg _) (by linarith [logNonneg_2 F])
  rw [max_eq_right hE0] at hpleImpl
  have h1 := hinf p hp
  have hPowEqLeTrans_16 : 400 * (G (2 * 10 ^ 6 + finrank ℚ F) : ℝ) * (1 + L) = 400 * E := by rw [hE]; ring
  rw [hPowEqLeTrans_16]
  push_cast at hpleImpl
  linarith

private lemma xLePow_4 {G : ℕ → ℕ} (hG : ValuationCondition G) {x i : ℕ} (b j : ℕ) (hx : x ≤ G^[i] b) (hij : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans ((iterateSuccPos G hG).2.2.2.1 i j b b hij le_rfl)

private lemma powBoundInProof_1521 {G : ℕ → ℕ} (hG : ValuationCondition G) (d : ℕ) :
    2400 + 400 * G (2 * 10 ^ 6 + d) ≤ G^[99] d := by
  obtain ⟨-, -, -, hmono, hHmonoArithmetic, h9Impl, -⟩ := iterateSuccPos G hG
  have hc : ∀ n ≤ 10 ^ 9, n ≤ G^[3] d := fun n hn => hn.trans (h9Impl d)
  have hd : d ≤ G^[3] d := hmono 0 3 d d (by norm_num) le_rfl
  have h4 := (hHmonoArithmetic 3 d _ _ (hc (2 * 10 ^ 6) (by norm_num)) hd).1
  have h5 := (hHmonoArithmetic 4 d _ _ h4 h4).2.2.2.2.2
  have h6Impl := (hHmonoArithmetic 5 d _ _ (xLePow_4 hG d 5 (hc 400 (by norm_num)) (by norm_num)) h5).2.1
  have h7 := (hHmonoArithmetic 6 d _ _ (xLePow_4 hG d 6 (hc 2400 (by norm_num)) (by norm_num)) h6Impl).1
  exact xLePow_4 hG d 99 h7 (by norm_num)

private lemma maxLePow_35 {G : ℕ → ℕ} (hG : ValuationCondition G) :
    max (2 * G (2 * 10 ^ 6) + 25) (2 * G (2 * 10 ^ 6) + 20 +
      (G (1 + 100 * (1 + (2400 + 400 * G (2 * 10 ^ 6 + 1)) + (2400 + 400 * G (2 * 10 ^ 6 + 1) +
        2 * G (2 * 10 ^ 6 + 1) + 10))) + G (1 + 100 * (1 + (2400 + 400 * G (2 * 10 ^ 6 + 1)) +
          (2400 + 400 * G (2 * 10 ^ 6 + 1) + 2 * G (2 * 10 ^ 6 + 1) + 10))))) ≤ G^[99] 0 := by
  obtain ⟨-, -, -, -, hHmonoArithmetic, h9Impl, -⟩ := iterateSuccPos G hG
  have up := fun {x i : ℕ} (j : ℕ) (hx : x ≤ G^[i] 0) (hij : i ≤ j) => xLePow_4 hG 0 j hx hij
  have hc : ∀ n ≤ 10 ^ 9, n ≤ G^[3] 0 := fun n hn => hn.trans (h9Impl 0)
  have dotProductInProof := (hHmonoArithmetic 3 0 _ _ (hc (2 * 10 ^ 6) (by norm_num)) (hc 0 (by norm_num))).2.2.2.2.2
  have mvPolynomialInl := (hHmonoArithmetic 3 0 _ _ (hc (2 * 10 ^ 6 + 1) (by norm_num)) (hc 0 (by norm_num))).2.2.2.2.2
  have b0Impl := (hHmonoArithmetic 5 0 _ _ (up 5 (hc 2400 (by norm_num)) (by norm_num))
    (hHmonoArithmetic 4 0 _ _ (up 4 (hc 400 (by norm_num)) (by norm_num)) mvPolynomialInl).2.1).1
  have x2Impl := (hHmonoArithmetic 4 0 _ _ (up 4 (hc 2 (by norm_num)) (by norm_num)) mvPolynomialInl).2.1
  have b1Impl := (hHmonoArithmetic 7 0 _ _ (hHmonoArithmetic 6 0 _ _ b0Impl (up 6 x2Impl (by norm_num))).1 (up 7 (hc 10 (by norm_num)) (by norm_num))).1
  have s1 := (hHmonoArithmetic 7 0 _ _ (up 7 (hc 1 (by norm_num)) (by norm_num)) (up 7 b0Impl (by norm_num))).1
  have s2 := (hHmonoArithmetic 8 0 _ _ s1 b1Impl).1
  have hH := (hHmonoArithmetic 9 0 _ _ (up 9 (hc 100 (by norm_num)) (by norm_num)) s2).2.1
  have g1 := (hHmonoArithmetic 10 0 _ _ (up 10 (hc 1 (by norm_num)) (by norm_num)) hH).1
  have toFunInvFun_3 := (hHmonoArithmetic 11 0 _ _ g1 g1).2.2.2.2.2
  have gg := (hHmonoArithmetic 12 0 _ _ toFunInvFun_3 toFunInvFun_3).1
  have k2Impl := (hHmonoArithmetic 4 0 _ _ (up 4 (hc 2 (by norm_num)) (by norm_num)) dotProductInProof).2.1
  have hFacts := (hHmonoArithmetic 5 0 _ _ k2Impl (up 5 (hc 20 (by norm_num)) (by norm_num))).1
  have hFacts_2 := (hHmonoArithmetic 5 0 _ _ k2Impl (up 5 (hc 25 (by norm_num)) (by norm_num))).1
  have tot := (hHmonoArithmetic 13 0 _ _ (up 13 hFacts (by norm_num)) gg).1
  exact max_le (up 99 hFacts_2 (by norm_num)) (up 99 tot (by norm_num))

private lemma encardLeMax_2 (rootInProof : NumberFieldCondition_10) (idxInProof : NumberFieldCondition_22)
    (sum : ErrNumberFieldCondition_3) {G : ℕ → ℕ} (facts : NumberFieldIntermediateField G) (fibre : CorollariesCondition_4 G) {a b : ℚ}
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    (goodPlaceIntegralPoints a b 1).encard ≤ (max (2 * G (2 * 10 ^ 6) + 25) (2 * G (2 * 10 ^ 6) + 20 +
      (G (1 + 100 * (1 + (2400 + 400 * G (2 * 10 ^ 6 + 1)) + (2400 + 400 * G (2 * 10 ^ 6 + 1) +
        2 * G (2 * 10 ^ 6 + 1) + 10))) + G (1 + 100 * (1 + (2400 + 400 * G (2 * 10 ^ 6 + 1)) +
          (2400 + 400 * G (2 * 10 ^ 6 + 1) + 2 * G (2 * 10 ^ 6 + 1) + 10))))) : ℕ) := by
  set X := G (2 * 10 ^ 6 + 1)
  set B₀ := 2400 + 400 * X
  set B₁ := B₀ + 2 * X + 10
  set CoeffWeightedHomogeneousComponent := 100 * (1 + B₀ + B₁)
  by_cases finsuppSingle_53 : (goodPlaceIntegralPoints a b 1).encard ≤ (2 * G (2 * 10 ^ 6) + 25 : ℕ)
  · exact finsuppSingle_53.trans (by exact_mod_cast le_max_left _ _)
  have hd : finrank ℚ ℚ = 1 := finrank_self ℚ
  have hL : Real.log |(discr ℚ : ℝ)| = 0 := by rw [discr_rat]; simp
  have h1 : ht (1 : ℚ) = 0 := by simp [ht, logHeight₁_one]
  obtain ⟨u, hu, hab⟩ := uNeFinrank_2 rootInProof idxInProof sum fibre one_ne_zero hΔ (not_le.1 finsuppSingle_53)
  rw [hd, hL, h1] at hab
  have hab' : ht (u ^ 4 * a) + ht (u ^ 6 * b) ≤ (B₀ : ℝ) := by
    have e : ((B₀ : ℕ) : ℝ) = 2400 + 400 * (G (2 * 10 ^ 6 + 1) : ℝ) := by simp only [B₀, X]; norm_cast
    rw [e]; linarith
  obtain ⟨HasDerivAtCondition, -, hh⟩ := rootInProof
  have hAevalIdentity_43 : 4 * (u ^ 4 * a) ^ 3 + 27 * (u ^ 6 * b) ^ 2 = u ^ 12 * (4 * a ^ 3 + 27 * b ^ 2) := by ring
  have hValueNeZero_15 : 4 * (u ^ 4 * a) ^ 3 + 27 * (u ^ 6 * b) ^ 2 ≠ 0 := by
    rw [hAevalIdentity_43]; exact mul_ne_zero (pow_ne_zero _ hu) hΔ
  have homogeneousComponentMemMove : ∀ p ∈ goodPlaceIntegralPoints a b 1, (u ^ 3 * p.2) ^ 2 = (u ^ 2 * p.1) ^ 3 + u ^ 4 * a * (u ^ 2 * p.1) +
      u ^ 6 * b ∧ logHeightFinrank_2 (u ^ 4 * a) (u ^ 6 * b) (u ^ 2 * p.1) = logHeightFinrank_2 a b p.1 := by
    intro p hp
    have hPolynomialMembership : (u ^ 3 * p.2) ^ 2 = (u ^ 2 * p.1) ^ 3 + u ^ 4 * a * (u ^ 2 * p.1) + u ^ 6 * b := by
      linear_combination u ^ 6 * hp.1
    exact ⟨hPolynomialMembership, (hh ℚ a b p.1 p.2 hp.1 hΔ).2.2.1 u hu⟩
  have hsplit : goodPlaceIntegralPoints a b 1 ⊆ {p ∈ goodPlaceIntegralPoints a b 1 | (B₁ : ℝ) < logHeightFinrank_2 a b p.1} ∪
      {p ∈ goodPlaceIntegralPoints a b 1 | logHeightFinrank_2 a b p.1 ≤ B₁} := fun p hp =>
    (lt_or_ge (B₁ : ℝ) (logHeightFinrank_2 a b p.1)).elim (fun h => Or.inl ⟨hp, h⟩) fun h => Or.inr ⟨hp, h⟩
  have hhi : {p ∈ goodPlaceIntegralPoints a b 1 | (B₁ : ℝ) < logHeightFinrank_2 a b p.1}.encard ≤
      (2 * G (2 * 10 ^ 6) + 20 : ℕ) := by
    by_contra hlt
    have hinj : Set.InjOn (fun p : ℚ × ℚ => (u ^ 2 * p.1, u ^ 3 * p.2))
        {p ∈ goodPlaceIntegralPoints a b 1 | (B₁ : ℝ) < logHeightFinrank_2 a b p.1} := by
      rintro ⟨x₁, y₁⟩ - ⟨x₂, y₂⟩ - h
      simp only [Prod.mk.injEq] at h
      rw [mul_left_cancel₀ (pow_ne_zero 2 hu) h.1, mul_left_cancel₀ (pow_ne_zero 3 hu) h.2]
    have hk : 10 ^ 4 * (199 + 1) = 2 * 10 ^ 6 := by norm_num
    obtain ⟨p, hpT, hp⟩ := sum G (fun _ _ => True) (fun g d L => G (g + d) * (1 + L)) fibre 199 ℚ
      (u ^ 4 * a) (u ^ 6 * b) 1 ((fun p : ℚ × ℚ => (u ^ 2 * p.1, u ^ 3 * p.2)) ''
        {p ∈ goodPlaceIntegralPoints a b 1 | (B₁ : ℝ) < logHeightFinrank_2 a b p.1}) trivial one_ne_zero hValueNeZero_15 (by
        rintro _ ⟨q, hq, rfl⟩
        refine ⟨(homogeneousComponentMemMove q hq.1).1, fun w h6Impl hc' ha hb hw => hq.1.2 w u h6Impl hc' ha hb ?_⟩
        rwa [← hAevalIdentity_43])
      (by rw [hinj.encard_image, hk]; exact not_le.1 hlt)
    obtain ⟨q, hq, rfl⟩ := hpT
    rw [hk, hd, hL, h1] at hp
    dsimp only at hp
    rw [(homogeneousComponentMemMove q hq.1).2] at hp
    have hClosedBallMembership : (0 : ℝ) ≤ X := Nat.cast_nonneg _
    rw [max_eq_right (by positivity)] at hp
    have := hq.2
    simp only [B₁, B₀, X] at this hab'
    push_cast at this hab' hp
    linarith
  have hlo : {p ∈ goodPlaceIntegralPoints a b 1 | logHeightFinrank_2 a b p.1 ≤ B₁}.encard ≤ G (1 + CoeffWeightedHomogeneousComponent) + G (1 + CoeffWeightedHomogeneousComponent) := by
    have hN := (facts ℚ).2 CoeffWeightedHomogeneousComponent
    rw [hd] at hN
    refine (encardBound_5 _ (fun x => x ^ 3 + a * x + b) {x : ℚ | ht x ≤ CoeffWeightedHomogeneousComponent}
      (pow_ne_zero 2 hu) fun p hp => ⟨hp.1.1, ?_⟩).trans (add_le_add hN hN)
    obtain ⟨hPolynomialMembership, hw⟩ := homogeneousComponentMemMove p hp.1
    have h2 := (idxInProof ℚ _ _ _ _ hPolynomialMembership hValueNeZero_15).1
    rw [hw] at h2
    have h3 := hp.2
    have h4 : 0 ≤ ht (u ^ 3 * p.2) := div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    show ht (u ^ 2 * p.1) ≤ (CoeffWeightedHomogeneousComponent : ℝ)
    simp only [CoeffWeightedHomogeneousComponent]
    push_cast
    linarith
  calc (goodPlaceIntegralPoints a b 1).encard
      ≤ {p ∈ goodPlaceIntegralPoints a b 1 | (B₁ : ℝ) < logHeightFinrank_2 a b p.1}.encard +
        {p ∈ goodPlaceIntegralPoints a b 1 | logHeightFinrank_2 a b p.1 ≤ B₁}.encard :=
        (Set.encard_le_encard hsplit).trans (Set.encard_union_le _ _)
    _ ≤ ((2 * G (2 * 10 ^ 6) + 20 : ℕ) : ℕ∞) + (G (1 + CoeffWeightedHomogeneousComponent) + G (1 + CoeffWeightedHomogeneousComponent) : ℕ) := by
        gcongr
        exact_mod_cast hlo
    _ ≤ _ := by exact_mod_cast le_max_right _ _

theorem rootSum_2 : LiftCondition_237 := by
  intro rootInProof idxInProof sum G G' hlift facts fibre
  have hG := hlift.1
  have hFieldTermLeMul : 2 * G (2 * 10 ^ 6) + 25 ≤ G' 0 := by
    have := (powBoundInProof_1521 hG 0).trans (hlift.2 0)
    simp only [add_zero] at this
    omega
  refine ⟨fun a b hΔ hred => ?_, fun F _ _ a b c hc hΔ hN => ?_⟩
  · have hCoeffDistinct_3 : 4 * (a : ℚ) ^ 3 + 27 * (b : ℚ) ^ 2 ≠ 0 := by exact_mod_cast hΔ
    refine (Set.encard_le_encard (powDivisibility_14                        hred)).trans
      ((encardLeMax_2 rootInProof idxInProof sum                              facts fibre hCoeffDistinct_3).trans ?_)
    exact_mod_cast (maxLePow_35 hG).trans (hlift.2 0)
  · obtain ⟨u, hu, h⟩ := uNeFinrank_2 rootInProof idxInProof sum fibre hc hΔ
      (lt_of_le_of_lt (by exact_mod_cast hFieldTermLeMul) hN)
    refine ⟨u, hu, h.trans ?_⟩
    have hL := logNonneg_2 F
    have hK : (2400 : ℝ) + 400 * (G (2 * 10 ^ 6 + finrank ℚ F) : ℝ) ≤ G' (finrank ℚ F) := by
      exact_mod_cast (powBoundInProof_1521 hG _).trans (hlift.2 _)
    have hX : (0 : ℝ) ≤ G (2 * 10 ^ 6 + finrank ℚ F) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hK (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)]

end Corollaries.Integral
