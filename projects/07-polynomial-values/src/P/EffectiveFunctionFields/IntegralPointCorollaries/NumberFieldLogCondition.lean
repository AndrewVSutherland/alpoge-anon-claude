module
public import P.EffectiveFunctionFields.IntegralPointCorollaries.LiftCondition
public import P.EffectiveFunctionFields.IntegralPointCorollaries.RootSum2
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Corollaries.Integral
open NumberField Height Module Polynomial AbcStatement Arithmetic.V.EffectiveForm Corollaries.ModelValuationSubringFieldAdjoinData Corollaries.Curves

def NumberFieldLogCondition_15 (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b c : F) (H : ℕ), c ≠ 0 →
  ht c ≤ H → Real.log |(discr F : ℝ)| ≤ H → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    (goodPlaceIntegralPoints a b c).encard ≤ G (finrank ℚ F + H)

private lemma logNonneg_23 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))

private lemma xLePow_49 {G : ℕ → ℕ} (hG : ValuationCondition G) {x i : ℕ} (b j : ℕ) (hx : x ≤ G^[i] b) (hij : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans ((iterateSuccPos G hG).2.2.2.1 i j b b hij le_rfl)

private lemma maxLePow_19 {G : ℕ → ℕ} (hG : ValuationCondition G) (d H X B₀ B₁ CoeffWeightedHomogeneousComponent : ℕ) (hX : X = G (2 * 10 ^ 6 + d))
    (hB₀ : B₀ = H + 2400 + 400 * X * (1 + H)) (hB₁ : B₁ = B₀ + H + 2 * X * (1 + H) + 10)
    (boundedDegree_138 : CoeffWeightedHomogeneousComponent = 100 * (1 + B₀ + B₁)) :
    max (2 * G (2 * 10 ^ 6) + 25) (2 * G (2 * 10 ^ 6) + 20 + (G (d + CoeffWeightedHomogeneousComponent) + G (d + CoeffWeightedHomogeneousComponent))) ≤ G^[99] (d + H) := by
  subst hX hB₀ hB₁ boundedDegree_138
  obtain ⟨-, -, -, hmono, hHmonoArithmetic, h9Impl, -⟩ := iterateSuccPos G hG
  set b := d + H
  have up : ∀ {x i : ℕ} (j : ℕ), x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun j hx hij =>
    xLePow_49 hG b j hx hij
  have hc : ∀ n ≤ 10 ^ 9, n ≤ G^[3] b := fun n hn => hn.trans (h9Impl b)
  have hd : d ≤ G^[3] b := hmono 0 3 d b (by norm_num) (by omega)
  have hH : H ≤ G^[3] b := hmono 0 3 H b (by norm_num) (by omega)
  have s1 := (hHmonoArithmetic 3 b _ _ (hc (2 * 10 ^ 6) (by norm_num)) hd).1
  have mvPolynomialInl := (hHmonoArithmetic 4 b _ _ s1 s1).2.2.2.2.2
  have hMemFilterIdentity := (hHmonoArithmetic 3 b _ _ (hc 1 (by norm_num)) hH).1
  have hFacts_7 := (hHmonoArithmetic 5 b _ _ (up 5 (hc 400 (by norm_num)) (by norm_num)) mvPolynomialInl).2.1
  have hFacts_4 := (hHmonoArithmetic 6 b _ _ hFacts_7 (up 6 hMemFilterIdentity (by norm_num))).2.1
  have a1 := (hHmonoArithmetic 3 b _ _ hH (hc 2400 (by norm_num))).1
  have b0Impl := (hHmonoArithmetic 7 b _ _ (up 7 a1 (by norm_num)) hFacts_4).1
  have p2 := (hHmonoArithmetic 5 b _ _ (up 5 (hc 2 (by norm_num)) (by norm_num)) mvPolynomialInl).2.1
  have hFacts_5 := (hHmonoArithmetic 6 b _ _ p2 (up 6 hMemFilterIdentity (by norm_num))).2.1
  have c1 := (hHmonoArithmetic 8 b _ _ b0Impl (up 8 hH (by norm_num))).1
  have c2 := (hHmonoArithmetic 9 b _ _ c1 (up 9 hFacts_5 (by norm_num))).1
  have b1Impl := (hHmonoArithmetic 10 b _ _ c2 (up 10 (hc 10 (by norm_num)) (by norm_num))).1
  have e1 := (hHmonoArithmetic 8 b _ _ (up 8 (hc 1 (by norm_num)) (by norm_num)) b0Impl).1
  have e2 := (hHmonoArithmetic 11 b _ _ (up 11 e1 (by norm_num)) b1Impl).1
  have hb := (hHmonoArithmetic 12 b _ _ (up 12 (hc 100 (by norm_num)) (by norm_num)) e2).2.1
  have detIsHomogeneous := (hHmonoArithmetic 13 b _ _ (up 13 hd (by norm_num)) hb).1
  have gg := (hHmonoArithmetic 14 b _ _ detIsHomogeneous detIsHomogeneous).2.2.2.2.2
  have hFacts_3 := (hHmonoArithmetic 15 b _ _ gg gg).1
  have dotProductInProof := (hHmonoArithmetic 3 b _ _ (hc (2 * 10 ^ 6) (by norm_num)) (hc (2 * 10 ^ 6) (by norm_num))).2.2.2.2.2
  have k2Impl := (hHmonoArithmetic 4 b _ _ (up 4 (hc 2 (by norm_num)) (by norm_num)) dotProductInProof).2.1
  have hFacts := (hHmonoArithmetic 5 b _ _ k2Impl (up 5 (hc 20 (by norm_num)) (by norm_num))).1
  have hFacts_2 := (hHmonoArithmetic 5 b _ _ k2Impl (up 5 (hc 25 (by norm_num)) (by norm_num))).1
  have tot := (hHmonoArithmetic 16 b _ _ (up 16 hFacts (by norm_num)) hFacts_3).1
  exact max_le (up 99 hFacts_2 (by norm_num)) (up 99 tot (by norm_num))

private lemma encardLeMax (rootInProof : NumberFieldCondition_10) (idxInProof : NumberFieldCondition_22)
    (sum : ErrNumberFieldCondition_3) {G : ℕ → ℕ} (facts : NumberFieldIntermediateField G) (fibre : CorollariesCondition_4 G) {F : Type} [Field F]
    [NumberField F] {a b c : F} {H : ℕ} (hc : c ≠ 0) (hCLeH : ht c ≤ H) (logDiscr_22 : Real.log |(discr F : ℝ)| ≤ H)
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) {X B₀ B₁ CoeffWeightedHomogeneousComponent : ℕ} (hX : X = G (2 * 10 ^ 6 + finrank ℚ F))
    (hB₀ : B₀ = H + 2400 + 400 * X * (1 + H)) (hB₁ : B₁ = B₀ + H + 2 * X * (1 + H) + 10)
    (boundedDegree_138 : CoeffWeightedHomogeneousComponent = 100 * (1 + B₀ + B₁)) :
    (goodPlaceIntegralPoints a b c).encard ≤ (max (2 * G (2 * 10 ^ 6) + 25) (2 * G (2 * 10 ^ 6) + 20 +
      (G (finrank ℚ F + CoeffWeightedHomogeneousComponent) + G (finrank ℚ F + CoeffWeightedHomogeneousComponent))) : ℕ) := by
  by_cases finsuppSingle_53 : (goodPlaceIntegralPoints a b c).encard ≤ (2 * G (2 * 10 ^ 6) + 25 : ℕ)
  · exact finsuppSingle_53.trans (by exact_mod_cast le_max_left _ _)
  obtain ⟨u, hu, hab⟩ := uNeFinrank_2 rootInProof idxInProof sum fibre hc hΔ (not_le.1 finsuppSingle_53)
  rw [← hX] at hab
  set L := Real.log |(discr F : ℝ)|
  have hL0Impl : 0 ≤ L := logNonneg_23 F
  have hClosedBallMembership : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have derivInProof_3 : (X : ℝ) * (1 + L) ≤ X * (1 + H) := mul_le_mul_of_nonneg_left (by linarith) hClosedBallMembership
  have hSubmatrixIdentity_2 : (B₀ : ℝ) = H + 2400 + 400 * (X * (1 + H)) := by rw [hB₀]; push_cast; ring
  have hAddIdentity_423 : (B₁ : ℝ) = B₀ + H + 2 * (X * (1 + H)) + 10 := by rw [hB₁]; push_cast; ring
  have hAddIdentity_214 : (CoeffWeightedHomogeneousComponent : ℝ) = 100 * (1 + B₀ + B₁) := by rw [boundedDegree_138]; push_cast; ring
  have hab' : ht (u ^ 4 * a) + ht (u ^ 6 * b) ≤ (B₀ : ℝ) := by
    have e : 400 * (X : ℝ) * (1 + L) = 400 * (X * (1 + L)) := by ring
    rw [e] at hab
    linarith
  obtain ⟨HasDerivAtCondition, -, hh⟩ := rootInProof
  have hAevalIdentity_43 : 4 * (u ^ 4 * a) ^ 3 + 27 * (u ^ 6 * b) ^ 2 = u ^ 12 * (4 * a ^ 3 + 27 * b ^ 2) := by ring
  have hValueNeZero_15 : 4 * (u ^ 4 * a) ^ 3 + 27 * (u ^ 6 * b) ^ 2 ≠ 0 := by
    rw [hAevalIdentity_43]; exact mul_ne_zero (pow_ne_zero _ hu) hΔ
  have homogeneousComponentMemMove : ∀ p ∈ goodPlaceIntegralPoints a b c, (u ^ 3 * p.2) ^ 2 = (u ^ 2 * p.1) ^ 3 + u ^ 4 * a * (u ^ 2 * p.1) +
      u ^ 6 * b ∧ logHeightFinrank_2 (u ^ 4 * a) (u ^ 6 * b) (u ^ 2 * p.1) = logHeightFinrank_2 a b p.1 := by
    intro p hp
    have hPolynomialMembership : (u ^ 3 * p.2) ^ 2 = (u ^ 2 * p.1) ^ 3 + u ^ 4 * a * (u ^ 2 * p.1) + u ^ 6 * b := by
      linear_combination u ^ 6 * hp.1
    exact ⟨hPolynomialMembership, (hh F a b p.1 p.2 hp.1 hΔ).2.2.1 u hu⟩
  have hsplit : goodPlaceIntegralPoints a b c ⊆ {p ∈ goodPlaceIntegralPoints a b c | (B₁ : ℝ) < logHeightFinrank_2 a b p.1} ∪
      {p ∈ goodPlaceIntegralPoints a b c | logHeightFinrank_2 a b p.1 ≤ B₁} := fun p hp =>
    (lt_or_ge (B₁ : ℝ) (logHeightFinrank_2 a b p.1)).elim (fun h => Or.inl ⟨hp, h⟩) fun h => Or.inr ⟨hp, h⟩
  have hhi : {p ∈ goodPlaceIntegralPoints a b c | (B₁ : ℝ) < logHeightFinrank_2 a b p.1}.encard ≤
      (2 * G (2 * 10 ^ 6) + 20 : ℕ) := by
    by_contra hlt
    have hinj : Set.InjOn (fun p : F × F => (u ^ 2 * p.1, u ^ 3 * p.2))
        {p ∈ goodPlaceIntegralPoints a b c | (B₁ : ℝ) < logHeightFinrank_2 a b p.1} := by
      rintro ⟨x₁, y₁⟩ - ⟨x₂, y₂⟩ - h
      simp only [Prod.mk.injEq] at h
      rw [mul_left_cancel₀ (pow_ne_zero 2 hu) h.1, mul_left_cancel₀ (pow_ne_zero 3 hu) h.2]
    have hk : 10 ^ 4 * (199 + 1) = 2 * 10 ^ 6 := by norm_num
    obtain ⟨p, hpT, hp⟩ := sum G (fun _ _ => True) (fun g d L => G (g + d) * (1 + L)) fibre 199 F
      (u ^ 4 * a) (u ^ 6 * b) c ((fun p : F × F => (u ^ 2 * p.1, u ^ 3 * p.2)) ''
        {p ∈ goodPlaceIntegralPoints a b c | (B₁ : ℝ) < logHeightFinrank_2 a b p.1}) trivial hc hValueNeZero_15 (by
        rintro _ ⟨q, hq, rfl⟩
        refine ⟨(homogeneousComponentMemMove q hq.1).1, fun w h6Impl hc' ha hb hw => hq.1.2 w u h6Impl hc' ha hb ?_⟩
        rwa [← hAevalIdentity_43])
      (by rw [hinj.encard_image, hk]; exact not_le.1 hlt)
    obtain ⟨q, hq, rfl⟩ := hpT
    rw [hk] at hp
    dsimp only at hp
    rw [(homogeneousComponentMemMove q hq.1).2, ← hX, max_eq_right (by positivity)] at hp
    have := hq.2
    push_cast at hp
    have hCastNonnegIdentity_7 : (0 : ℝ) ≤ B₀ := Nat.cast_nonneg _
    linarith
  have hlo : {p ∈ goodPlaceIntegralPoints a b c | logHeightFinrank_2 a b p.1 ≤ B₁}.encard ≤
      G (finrank ℚ F + CoeffWeightedHomogeneousComponent) + G (finrank ℚ F + CoeffWeightedHomogeneousComponent) := by
    have hN := (facts F).2 CoeffWeightedHomogeneousComponent
    refine (encardBound_5 _ (fun x => x ^ 3 + a * x + b) {x : F | ht x ≤ CoeffWeightedHomogeneousComponent}
      (pow_ne_zero 2 hu) fun p hp => ⟨hp.1.1, ?_⟩).trans (add_le_add hN hN)
    obtain ⟨hPolynomialMembership, hw⟩ := homogeneousComponentMemMove p hp.1
    have h2 := (idxInProof F _ _ _ _ hPolynomialMembership hValueNeZero_15).1
    rw [hw] at h2
    have h3 := hp.2
    have h4 : 0 ≤ ht (u ^ 3 * p.2) := div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    show ht (u ^ 2 * p.1) ≤ (CoeffWeightedHomogeneousComponent : ℝ)
    linarith
  calc (goodPlaceIntegralPoints a b c).encard
      ≤ {p ∈ goodPlaceIntegralPoints a b c | (B₁ : ℝ) < logHeightFinrank_2 a b p.1}.encard +
        {p ∈ goodPlaceIntegralPoints a b c | logHeightFinrank_2 a b p.1 ≤ B₁}.encard :=
        (Set.encard_le_encard hsplit).trans (Set.encard_union_le _ _)
    _ ≤ ((2 * G (2 * 10 ^ 6) + 20 : ℕ) : ℕ∞) + (G (finrank ℚ F + CoeffWeightedHomogeneousComponent) + G (finrank ℚ F + CoeffWeightedHomogeneousComponent) : ℕ) := by
        gcongr
        exact_mod_cast hlo
    _ ≤ _ := by exact_mod_cast le_max_right _ _

theorem finrankInProof_12 (rootInProof : NumberFieldCondition_10) (idxInProof : NumberFieldCondition_22) (sum : ErrNumberFieldCondition_3)
    (G G' : ℕ → ℕ) (hL : Lift G G') (facts : NumberFieldIntermediateField G) (fibre : CorollariesCondition_4 G) : NumberFieldLogCondition_15 G' := by
  intro F _ _ a b c H hc hCLeH logDiscr_22 hΔ
  obtain ⟨X, hX⟩ : ∃ X, X = G (2 * 10 ^ 6 + finrank ℚ F) := ⟨_, rfl⟩
  obtain ⟨B₀, hB₀⟩ : ∃ B₀, B₀ = H + 2400 + 400 * X * (1 + H) := ⟨_, rfl⟩
  obtain ⟨B₁, hB₁⟩ : ∃ B₁, B₁ = B₀ + H + 2 * X * (1 + H) + 10 := ⟨_, rfl⟩
  obtain ⟨CoeffWeightedHomogeneousComponent, boundedDegree_138⟩ : ∃ CoeffWeightedHomogeneousComponent, CoeffWeightedHomogeneousComponent = 100 * (1 + B₀ + B₁) := ⟨_, rfl⟩
  refine (encardLeMax rootInProof idxInProof sum facts fibre hc hCLeH logDiscr_22 hΔ hX hB₀ hB₁ boundedDegree_138).trans ?_
  exact_mod_cast (maxLePow_19 hL.1 _ H X B₀ B₁ CoeffWeightedHomogeneousComponent hX hB₀ hB₁ boundedDegree_138).trans (hL.2 _)

end Corollaries.Integral
