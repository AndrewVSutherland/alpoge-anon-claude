import P.TranscendenceValuations.ProjectiveLineMaps.MkOfDetNeZeroGeneralLinearGroup

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ProjectiveLineDynamics.mvPolynomialInProof_2
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

private theorem sizeBound (m0 : modelInProof_2) (maxLeMaxRightMap : M3Impl) (modelInProof : NumberFieldValuationCondition) (lieInProof_5 : NumberFieldFinrankCondition_161) (modelInProof_5 : NumberFieldCardCondition_20) (f1 : hcoordEach) {de : ℕ} (hde : 2 ≤ de)
    {K : Type} [Field K] [NumberField K] (f : ProjectiveLineEndomorphism K de) {σ σ' : K →+* AlgebraicNumbersImpl} (hσ : σ ≠ σ') {a b c e : AlgebraicNumbersImpl}
    (hNeInProof : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0)) {X' : Finset K}
    (rel : ∀ x ∈ X', a * σ x * σ' x + b * σ x + c * σ' x + e = 0) {T₀ : Finset (Option K)} (hc : 2 * de < T₀.card)
    (h₀ : ∀ x ∈ T₀, x ∈ X'.image some ∧ evalDistinct f x ∈ X'.image some) :
    ∃ (K' : Type) (_ : Field K') (_ : NumberField K') (f' : ProjectiveLineEndomorphism K' de) (T' : Finset (Option K')),
      2 * finrank ℚ K' ≤ finrank ℚ K ∧ T'.card = T₀.card ∧
      ∀ η : ℝ, 0 ≤ η → (∀ x ∈ T₀, canonicalHeight f x ≤ η * size f) → ∀ x ∈ T', canonicalHeight f' x ≤ η * size f' := by
  obtain ⟨C₃, -, maxLeMaxRightMap⟩ := maxLeMaxRightMap de hde
  have d0 : 0 < finrank ℚ K := finrank_pos
  have d1 : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast d0
  have ne : ∀ (g : ProjectiveLineEndomorphism K de) v, v ≠ 0 → g.arithmeticActionImpl v ≠ 0 := fun g => (m0 K de g).2.2.2.2.2.2.2.1
  obtain ⟨u, hu⟩ := f1 K AlgebraicNumbersImpl σ σ' a b c e X' (by
    have := (card_le_card fun x (hx : x ∈ T₀) => (h₀ x hx).1).trans card_image_le
    omega) hNeInProof rel
  obtain ⟨g, -, g₂, g₃⟩ := modelInProof de hde K f u
  let K' := σ.eqLocusField σ'
  have lift : ∀ y ∈ X'.image some, ∃ y' : Option K', y'.map K'.subtype = Pt.valuationStrictBound u y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    cases h : Pt.valuationStrictBound u (some x) with
    | none => exact ⟨none, rfl⟩
    | some t => exact ⟨some ⟨t, hu x hx t h⟩, rfl⟩
  choose! l hl using lift
  have hImageEqCard : (T₀.image l).card = T₀.card := card_image_of_injOn fun x hx y hy h =>
    Pt.injectiveInProof_81 u (by rw [← hl x (h₀ x hx).1, ← hl y (h₀ y hy).1, h])
  have comm : ∀ x, evalDistinct g (Pt.valuationStrictBound u x) = Pt.valuationStrictBound u (evalDistinct f x) := fun x => by
    obtain ⟨c, hc, h⟩ := Pt.existsAlgebraMapRange (Pt.mulVecDistinct u (Pt.valueNeZero_10 x))
    rw [evalDistinct, evalDistinct, Pt.mulVecIdentity_2 u (ne f _ (Pt.valueNeZero_10 x)), Pt.valuationStrictBound, h, (m0 K de g).2.2.2.2.2.2.2.2,
      Pt.mulDivMulLeftEq_2 (pow_ne_zero _ hc), (g₃ _).1]
  obtain ⟨f', hf'⟩ := modelInProof_5 K' K K'.subtype de g (T₀.image l) (by omega) fun x' hx' => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hx'
    exact ⟨l (evalDistinct f x), by rw [hl x (h₀ x hx).1, hl _ (h₀ x hx).2, comm]⟩
  obtain ⟨-, k₂, k₃⟩ := lieInProof_5 de hde K' K K'.subtype f' g hf'
  refine ⟨K', inferInstance, inferInstance, f', T₀.image l, ?_, hImageEqCard, fun η hη h x' hx' => ?_⟩
  · have a₁ := finrank_mul_finrank ℚ K' K
    have a₂ : finrank K' K ≠ 1 := fun h => hσ (RingHom.ext fun x => by
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (1 : K) one_ne_zero).1 h x
      have : x = c := by rw [← hc, Subfield.smul_def, smul_eq_mul, mul_one]
      rw [this]; exact c.2)
    have a₃ : finrank K' K ≠ 0 := fun h => by rw [h] at a₁; omega
    rw [← a₁, mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hx'
    have a₁ := (k₃ _ (Pt.valueNeZero_10 (l x))).1
    have a₂ : (fun j => K'.subtype (homogeneousCoords (l x) j)) = homogeneousCoords ((l x).map K'.subtype) := by
      cases l x <;> funext j <;> fin_cases j <;> simp [homogeneousCoords]
    rw [a₂, hl x (h₀ x hx).1, Pt.valuationStrictBound, (maxLeMaxRightMap K g _ (Pt.mulVecDistinct u (Pt.valueNeZero_10 x))).2.2.2.2.2,
      (g₃ _).2 (Pt.valueNeZero_10 x)] at a₁
    have a₃ : hvImpl f (homogeneousCoords x) ≤ η * size f := h x hx
    rw [g₂] at k₂
    refine le_of_mul_le_mul_left ?_ (by linarith : (0 : ℝ) < finrank ℚ K)
    rw [sizeIdentity_5, ← a₁]
    nlinarith [mul_le_mul_of_nonneg_left a₃ (Nat.cast_nonneg (finrank ℚ K') : (0 : ℝ) ≤ _),
      mul_le_mul_of_nonneg_left k₂ hη]

private theorem instConjActToConjAct {w s h C : ℝ} (w1Impl : 1 ≤ w) (hs : 0 ≤ s) (hC : 1 ≤ C) (a : h ≤ w * (s / w ^ 1000)) :
    w ^ 413 * w ^ 9 * h ≤ 2 * C * s := by
  have finsuppStrictBound : 0 < w := by linarith
  have a' : s / w ^ 1000 ≤ s / w ^ 423 := div_le_div_of_nonneg_left hs (pow_pos finsuppStrictBound _) (pow_le_pow_right₀ w1Impl (by norm_num))
  have a'' := (le_div_iff₀' (pow_pos finsuppStrictBound _)).1 a'
  rw [← pow_add]
  refine (mul_le_mul_of_nonneg_left a (pow_pos finsuppStrictBound _).le).trans ?_
  rw [← mul_assoc, ← pow_succ]
  exact a''.trans (le_mul_of_one_le_left hs (by linarith))

private theorem topEqLam {W : ℕ} (h : 1024 ≤ W) : W ^ 413 ≤ W ^ 670 ∧ 1 ≤ W ^ 670 ∧ W ^ 670 * W * 6 ≤ W ^ 672 ∧
    W ≤ W ^ 672 ∧ W ^ 672 * 3 ≤ W ^ 673 :=
  ⟨Nat.pow_le_pow_right (by omega) (by norm_num), Nat.one_le_pow _ _ (by omega),
    by rw [pow_succ W 671, pow_succ W 670]; exact Nat.mul_le_mul_left _ (by omega), Nat.le_self_pow (by norm_num) _,
    by rw [pow_succ W 672]; exact Nat.mul_le_mul_left _ (by omega)⟩

private theorem countImpl (modelInProof_8 : EvalDistinctCardCondition_2) {de E A W B : ℕ} {K : Type} [Field K] (f : ProjectiveLineEndomorphism K de) (minSqrt : ProjectiveLineEndomorphism K E)
    (hde : 1 ≤ de) (hE : 1 ≤ E) (weierstrassCurve_3 : de ≤ W) (ContainsSpecialLinearCharZero : E ≤ A) (AB : A * W * 6 ≤ B) (T : Finset (Option K)) {X' : Finset K}
    (hX' : X' ⊆ ((T ∪ T.image (evalDistinct f)).filter fun y => evalDistinct minSqrt y ≠ none).eraseNone)
    (mvPolynomialBound_4 : ((T ∪ T.image (evalDistinct f)).filter fun y => evalDistinct minSqrt y ≠ none).eraseNone.card ≤ X'.card + A) :
    T.card ≤ (T.filter fun x => x ∈ X'.image some ∧ evalDistinct f x ∈ X'.image some).card + B := by
  set T₁ := T ∪ T.image (evalDistinct f) with hT₁
  set Bd := T₁ \ X'.image some with hBd
  have cBImpl : Bd.card ≤ 3 * A := by
    have a₁ : X'.image some ⊆ T₁ := fun y hy => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      exact (mem_filter.1 (mem_eraseNone.1 (hX' hx))).1
    have a₂ := card_sdiff_add_card_eq_card a₁
    rw [card_image_of_injective _ (Option.some_injective K), ← hBd] at a₂
    have a₃ := card_filter_add_card_filter_not (s := T₁) fun y => evalDistinct minSqrt y ≠ none
    have a₄ := modelInProof_8 K _ minSqrt none (T₁.filter fun y => ¬ evalDistinct minSqrt y ≠ none) hE fun y hy => not_not.1 (mem_filter.1 hy).2
    have a₅ := pred_card_le_card_erase (s := T₁.filter fun y => evalDistinct minSqrt y ≠ none) (a := none)
    rw [← card_eraseNone_eq_card_erase] at a₅
    omega
  have a₁ : T ⊆ (T.filter fun x => x ∈ X'.image some ∧ evalDistinct f x ∈ X'.image some) ∪
      (Bd ∪ Bd.biUnion fun y => T.filter fun x => evalDistinct f x = y) := fun x hx => by
    by_cases h₁ : x ∈ X'.image some
    · by_cases h₂ : evalDistinct f x ∈ X'.image some
      · exact mem_union_left _ (mem_filter.2 ⟨hx, h₁, h₂⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_biUnion.2 ⟨_, mem_sdiff.2
          ⟨mem_union_right _ (mem_image_of_mem _ hx), h₂⟩, mem_filter.2 ⟨hx, rfl⟩⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_sdiff.2 ⟨mem_union_left _ hx, h₁⟩))
  refine (card_le_card a₁).trans ((card_union_le _ _).trans (Nat.add_le_add_left ((card_union_le _ _).trans ?_) _))
  have a₂ := (card_biUnion_le_card_mul Bd _ W fun y _ => (modelInProof_8 K de f y (T.filter fun x => evalDistinct f x = y) hde
    fun x hx => (mem_filter.1 hx).2).trans weierstrassCurve_3).trans (Nat.mul_le_mul_right _ cBImpl)
  have a₃ : A ≤ A * W := Nat.le_mul_of_pos_right _ (by omega)
  rw [mul_assoc] at a₂
  omega

private theorem algebraMapMemEval {t t₀ de W B B' : ℕ} (h₁ : t ≤ t₀ + B) (h₂ : t₀ ≤ 2 * de) (h₃ : de ≤ W) (h₄ : W ≤ B)
    (h₅ : B * 3 ≤ B') : t ≤ B' := by omega

theorem centerInvariantModel : CenterInvariant → modelInProof_2 → M3Impl → NumberFieldValuationCondition → NumberFieldValuationCondition_2 → NumberFieldFinrankCondition_161 → NumberFieldCardCondition_20 → EvalDistinctCardCondition_2 → hcoordEach → NumberFieldLamCondition → NumberFieldFinrankCondition_80 → NumberFieldAlgebraicNumbersCondition_14 := by
  intro key m0 maxLeMaxRightMap modelInProof sizeInProof lieInProof_5 modelInProof_5 modelInProof_8 f1 f2 mvPolynomialIInfNonnegMap de C hde hC sup K _ _ f T i W σ σ' hW h₀ heightLeFinrank
  have desc := @sizeBound m0 maxLeMaxRightMap modelInProof lieInProof_5 modelInProof_5 f1 de hde K _ _ f σ σ'
  obtain ⟨C₃, -, maxLeMaxRightMap⟩ := maxLeMaxRightMap de hde
  have d0 : 0 < finrank ℚ K := finrank_pos
  have d1 : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast d0
  have hs := (mvPolynomialIInfNonnegMap de hde K f ∅).1
  have i0 : i ≠ 0 := fun h => by rw [h, pow_zero] at hW; omega
  have weierstrassCurve_3 : de ≤ W := by rw [hW]; exact Nat.le_self_pow i0 de
  have uniformPointsIffValuationSubring : 1024 ≤ W := by omega
  have IsOpenConvexCondition : finrank ℚ K ≤ W := by omega
  have hEraseNone : 1 ≤ de := by omega
  have w1Impl : (1 : ℝ) ≤ W := by exact_mod_cast (by omega : 1 ≤ W)
  have s0 : 0 ≤ size f := by linarith
  have s1 : size f ≤ 2 * C * size f := le_mul_of_one_le_left s0 (by linarith)
  have toFunFinsupp : 2 * C * size f / finrank ℚ K * finrank ℚ K = 2 * C * size f := div_mul_cancel₀ _ (by linarith)
  have s2 : C * logHeightLeFinrank_2 f ≤ 2 * C * size f / finrank ℚ K * finrank ℚ K := by
    rw [toFunFinsupp]; exact (mul_le_mul_of_nonneg_left heightLeFinrank (by linarith)).trans (le_of_eq (by ring))
  have U1Impl : 1 ≤ 2 * C * size f / finrank ℚ K := by rw [le_div_iff₀ (by linarith)]; linarith
  have ne : ∀ (g : ProjectiveLineEndomorphism K de) v, v ≠ 0 → g.arithmeticActionImpl v ≠ 0 := fun g => (m0 K de g).2.2.2.2.2.2.2.1
  have finrankEqSubmodule : ∀ n, ∃ j, de ^ j = W ^ n := fun n => ⟨i * n, by rw [pow_mul, ← hW]⟩
  intro smImpl hσ polynomialMvPolynomial
  obtain ⟨i₀, p₀⟩ := finrankEqSubmodule 9
  obtain ⟨i₁, p₁⟩ := finrankEqSubmodule 247
  obtain ⟨J, isPrimeInProof_24⟩ := finrankEqSubmodule 413
  obtain ⟨P, eD, eQImpl, e₀, e₁, cardInProof_2, epImpl, matrixInProof_52⟩ := f2 W uniformPointsIffValuationSubring
  obtain ⟨n₁, -, n₃, n₄, hSummableIdentity⟩ := topEqLam uniformPointsIffValuationSubring
  obtain ⟨minSqrt, hJImpl⟩ := sizeInProof K de J f
  have small : ∀ y ∈ T ∪ T.image (evalDistinct f), canonicalHeight f y ≤ W * (size f / W ^ 1000) := by
    intro y hy
    rcases mem_union.1 hy with hy | hy
    · exact (smImpl y hy).trans (le_mul_of_one_le_left (div_nonneg s0 (pow_nonneg (Nat.cast_nonneg _) _)) w1Impl)
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      rw [sizeIdentity_5, evalDistinct, (maxLeMaxRightMap K f _ (ne f _ (Pt.valueNeZero_10 x))).2.2.2.2.2, (maxLeMaxRightMap K f _ (Pt.valueNeZero_10 x)).2.2.2.1]
      exact mul_le_mul (Nat.cast_le.2 weierstrassCurve_3) (smImpl x hx) (maxLeMaxRightMap K f _ (Pt.valueNeZero_10 x)).2.1 (Nat.cast_nonneg _)
  have mulEqCard : ∀ x ∈ ((T ∪ T.image (evalDistinct f)).filter fun y => evalDistinct minSqrt y ≠ none).eraseNone, f.arithmeticActionImpl^[J] ![x, 1] 1 ≠ 0 ∧
      P.E * P.s₀ * hvImpl f ![x, 1] ≤ 2 * C * size f / finrank ℚ K * finrank ℚ K := fun x hx => by
    obtain ⟨h₁, h₂⟩ := mem_filter.1 (mem_eraseNone.1 hx)
    refine ⟨fun h => h₂ (by rw [evalDistinct, hJImpl, homogeneousCoords, abelianVarietyGrpProper, if_pos h]), ?_⟩
    rw [toFunFinsupp, cardInProof_2, e₀, Nat.cast_pow, Nat.cast_pow]
    have a := small (some x) h₁
    rw [sizeIdentity_5, homogeneousCoords] at a
    exact instConjActToConjAct w1Impl s0 hC a
  obtain ⟨a, b, c, e, hNeInProof, X', hX', mvPolynomialBound_4, rel⟩ := key K σ σ' P _ _ _ (eD.symm ▸ Nat.pow_le_pow_left IsOpenConvexCondition 2) U1Impl
    (by rw [epImpl, eQImpl, Nat.cast_pow]; exact polynomialMvPolynomial)
    ((sup K f _ s2).2 P i₀ i₁ J _ (e₀.trans p₀.symm) (e₁.trans p₁.symm) (cardInProof_2.trans isPrimeInProof_24.symm) mulEqCard)
  have gam_2 := countImpl modelInProof_8 f minSqrt hEraseNone (Nat.one_le_pow _ _ hEraseNone) weierstrassCurve_3 (isPrimeInProof_24.le.trans n₁) n₃ T hX'
    (mvPolynomialBound_4.trans (Nat.add_le_add_left matrixInProof_52 _))
  by_cases hc : (T.filter fun x => x ∈ X'.image some ∧ evalDistinct f x ∈ X'.image some).card ≤ 2 * de
  · exact .inl (algebraMapMemEval gam_2 hc weierstrassCurve_3 n₄ hSummableIdentity)
  obtain ⟨K', _, _, f', T', k₁, k₂, k₃⟩ := desc hσ hNeInProof rel (not_le.1 hc) fun x hx => (mem_filter.1 hx).2
  exact .inr ⟨K', inferInstance, inferInstance, f', T', k₁, by rw [k₂]; exact gam_2,
    fun η hη h => k₃ η hη fun x hx => h x (mem_filter.1 hx).1⟩

end ProjectiveLineDynamics.mvPolynomialInProof_2
