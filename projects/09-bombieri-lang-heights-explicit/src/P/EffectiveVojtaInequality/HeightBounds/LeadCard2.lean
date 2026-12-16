import P.EffectiveVojtaInequality.HeightBounds.ArithmeticCondition

noncomputable section
namespace Arithmetic.TangentFormHeights.ValuationConditionCondition
open Finset NumberField Height Module IsWeightedHomogeneousLogHeightTheory V V.valuationInProof V.valuationInProof.FinprodEqProdOfMulSupportSubsetLogTheory

theorem leadCard_3 : ArithmeticCondition_377 := by
  intro leadInProof_9 hOfInjectiveIdentity S Λ lead hl
  refine ⟨Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3), ?_⟩
  intro F _ _ x v hΛ h hN
  classical
  set c0 : ℝ := Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3) with hc0
  have hinf := fun w : InfinitePlace F => leadInProof_9 S Λ lead hl F x v h hN hΛ w
  have hfin := fun w : FinitePlace F => hOfInjectiveIdentity S Λ lead hl F x v h hN hΛ w
  choose a ha hab using hinf
  choose b hb hbu hbbImpl using hfin
  refine ⟨a, b, ha, hb, ?_⟩
  set m : {p : (S.σ → S.σ ⊕ S.ν) × (S.σ → S.σ ⊕ S.ν) // S.β ∘ p.1 = S.β ∘ .inl ∧ S.β ∘ p.2 = S.β ∘ .inl} → F :=
    fun p => matrixInProof_80 Λ x v p.1.1 p.1.2 with hm
  have houseInProof_8 : logHeightSubmatrix S Λ x v = logHeight m := rfl
  obtain ⟨T1, coefficientNormInProof⟩ := oneIdentity_39 x
  obtain ⟨T2Impl, hT2Impl⟩ := oneIdentity_39 m
  obtain ⟨SpanBoundArithmeticActionCondition, coefficientNormMvPolynomial⟩ := oneIdentity_39 (fun k : S.Frame => S.matrixLead lead x v k)
  set T := T1 ∪ T2Impl ∪ SpanBoundArithmeticActionCondition with hT
  have hMulBound_26 : ∀ w ∉ T, w ∉ T1 := fun w hw h1 => hw (by simp [hT, h1])
  have hEquivIdentity_4 : ∀ w ∉ T, w ∉ T2Impl := fun w hw h2 => hw (by simp [hT, h2])
  have hEquivIdentity_5 : ∀ w ∉ T, w ∉ SpanBoundArithmeticActionCondition := fun w hw h3 => hw (by simp [hT, h3])
  have hidImpl : m ⟨(Sum.inl, Sum.inl), rfl, rfl⟩ = 1 := by
    have hvImpl := h.2.2.1
    have hdetImpl : (Matrix.of fun s t => v s (Sum.inl t)).det = 1 := by
      convert Matrix.det_one (n := S.σ) (R := F)
      ext s t
      simp [hvImpl, Matrix.one_apply]
    show matrixInProof_80 Λ x v Sum.inl Sum.inl = 1
    rw [matrixInProof_80, hdetImpl, one_mul]
    refine Finset.prod_eq_one fun t _ => ?_
    split_ifs with ht
    · exact div_self (hΛ _ ht)
    · rfl
  have hnone : ∀ w ∉ T, ¬ ∃ l ∈ Λ, ∃ l', S.β l' = S.β l ∧ w (x l) < w (x l') := by
    rintro w hw ⟨l, hSubmoduleIdentity_14, l', -, hlt⟩
    rw [coefficientNormInProof w (hMulBound_26 w hw) l (hΛ l hSubmoduleIdentity_14)] at hlt
    by_cases h0 : x l' = 0
    · rw [h0, map_zero] at hlt
      exact absurd hlt (not_lt.2 zero_le_one)
    · rw [coefficientNormInProof w (hMulBound_26 w hw) l' h0] at hlt
      exact lt_irrefl _ hlt
  set P : InfinitePlace F → ℝ := fun w => Real.log (⨆ J, w (m J)) with hP
  set P' : FinitePlace F → ℝ := fun w => Real.log (⨆ J, w (m J)) with hP'
  set M : S.σ → InfinitePlace F → ℝ := fun s w => Real.log (⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) with hM
  set M' : S.σ → FinitePlace F → ℝ := fun s w => Real.log (⨆ l : {l // S.β l = S.β (.inl s)}, w (x l))
    with hM'
  set castAddNatAdd : InfinitePlace F → ℝ := fun w => Real.log (w (S.matrixLead lead x v (a w))) with hJvImpl
  set realInProof_100 : FinitePlace F → ℝ := fun w => Real.log (w (S.matrixLead lead x v (b w))) with hValuePos_35
  set ind : FinitePlace F → ℝ := fun w => @ite _ (∃ t, w (S.inlInProof_8 lead x (b w) t) ≠ 1) (Classical.propDecidable _)
    (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0 with hind
  set logLeFinrank : FinitePlace F → ℝ := fun w => @ite _ (∃ l ∈ Λ, ∃ l', S.β l' = S.β l ∧ w (x l) < w (x l'))
    (Classical.propDecidable _) (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0 with hcnt
  have hH : logHeight m = ∑ w : InfinitePlace F, (w.mult : ℝ) * P w + ∑ w ∈ T, P' w :=
    heightEqInfinitePlace m ⟨(Sum.inl, Sum.inl), rfl, rfl⟩ hidImpl T fun w hw i hi => hT2Impl w (hEquivIdentity_4 w hw) i hi
  have hB : ∀ s, logHeightInProof S.β x (S.β (.inl s)) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + ∑ w ∈ T, M' s w := fun s =>
    heightEqInfinitePlace (fun l : {l // S.β l = S.β (.inl s)} => x l) ⟨.inl (lead (S.β (.inl s))), hl s⟩ (hN.2 s) T
      fun w hw l hl' => coefficientNormInProof w (hMulBound_26 w hw) l hl'
  have hF : infinitePlaceMult (S.matrixLead lead x v) (S.inlInProof_8 lead x) a b =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * castAddNatAdd w + ∑ w ∈ T, (realInProof_100 w - ind w) := by
    rw [infinitePlaceMult]
    congr 1
    apply finsum_eq_sum_of_support_subset
    intro w hw
    by_contra hwTImpl
    apply hw
    have hu : ¬ ∃ t, w (S.inlInProof_8 lead x (b w) t) ≠ 1 := fun hu => hnone w hwTImpl (hbu w hu)
    simp only [hu, ↓reduceIte, sub_zero]
    rw [coefficientNormMvPolynomial w (hEquivIdentity_5 w hwTImpl) (b w) (hb w).1, Real.log_one]
  have hC : finitePlaceLog S.β Λ x = ∑ w ∈ T, logLeFinrank w := by
    rw [finitePlaceLog]
    apply finsum_eq_sum_of_support_subset
    intro w hw
    by_contra hwTImpl
    apply hw
    simp only [hnone w hwTImpl, ↓reduceIte]
  have hvb : ∀ w : InfinitePlace F, P w ≤ castAddNatAdd w + ∑ s, M s w + c0 := by
    intro w
    have hIdealEqBy : 0 < w (S.matrixLead lead x v (a w)) := w.1.pos (ha w).1
    have hMPos : ∀ s, 0 < ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := fun s =>
      lt_of_lt_of_le zero_lt_one (le_ciSup_of_le (Finite.bddAbove_range _)
        (⟨.inl (lead (S.β (.inl s))), hl s⟩ : {l // S.β l = S.β (.inl s)}) (by rw [hN.2 s, map_one]))
    have hPosOfMulPosRightIdentity : 0 < ⨆ J, w (m J) := lt_of_lt_of_le zero_lt_one
      (le_ciSup_of_le (Finite.bddAbove_range _) ⟨(Sum.inl, Sum.inl), rfl, rfl⟩ (by rw [hidImpl, map_one]))
    have hK : 0 < ((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ := by positivity
    have hprodImpl : 0 < ∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := Finset.prod_pos fun s _ => hMPos s
    have hle : (⨆ J, w (m J)) ≤ (((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ) *
        ((∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.matrixLead lead x v (a w))) :=
      Real.iSup_le (fun J => hab w J.1.1 J.1.2 J.2.1 J.2.2) (by positivity)
    have differentiableOnEqExp := Real.log_le_log hPosOfMulPosRightIdentity hle
    rw [Real.log_mul hK.ne' (mul_pos hprodImpl hIdealEqBy).ne', Real.log_mul hprodImpl.ne' hIdealEqBy.ne',
      Real.log_prod (fun s _ => (hMPos s).ne'), ← mul_pow, Real.log_pow] at differentiableOnEqExp
    simp only [hP, hJvImpl, hM, hc0]
    linarith
  have hwb : ∀ w : FinitePlace F, P' w ≤ realInProof_100 w + ∑ s, M' s w := by
    intro w
    have hIdealEqBy : 0 < w (S.matrixLead lead x v (b w)) := w.1.pos (hb w).1
    have hMPos : ∀ s, 0 < ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := fun s =>
      lt_of_lt_of_le zero_lt_one (le_ciSup_of_le (Finite.bddAbove_range _)
        (⟨.inl (lead (S.β (.inl s))), hl s⟩ : {l // S.β l = S.β (.inl s)}) (by rw [hN.2 s, map_one]))
    have hPosOfMulPosRightIdentity : 0 < ⨆ J, w (m J) := lt_of_lt_of_le zero_lt_one
      (le_ciSup_of_le (Finite.bddAbove_range _) ⟨(Sum.inl, Sum.inl), rfl, rfl⟩ (by rw [hidImpl, map_one]))
    have hprodImpl : 0 < ∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := Finset.prod_pos fun s _ => hMPos s
    have hle : (⨆ J, w (m J)) ≤
        (∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.matrixLead lead x v (b w)) :=
      Real.iSup_le (fun J => hbbImpl w J.1.1 J.1.2 J.2.1 J.2.2) (by positivity)
    have differentiableOnEqExp := Real.log_le_log hPosOfMulPosRightIdentity hle
    rw [Real.log_mul hprodImpl.ne' hIdealEqBy.ne', Real.log_prod (fun s _ => (hMPos s).ne')] at differentiableOnEqExp
    simp only [hP', hValuePos_35, hM']
    linarith
  have hic : ∀ w, ind w ≤ logLeFinrank w := by
    intro w
    simp only [hind, hcnt]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (hbu w h1) h2
    · exact Real.log_natCast_nonneg _
    · exact le_rfl
  have hmult : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have e1 : ∑ w : InfinitePlace F, (w.mult : ℝ) * P w ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * castAddNatAdd w +
      ∑ s, ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + c0 * finrank ℚ F := by
    calc ∑ w : InfinitePlace F, (w.mult : ℝ) * P w ≤
          ∑ w : InfinitePlace F, ((w.mult : ℝ) * castAddNatAdd w + ∑ s, (w.mult : ℝ) * M s w + (w.mult : ℝ) * c0) :=
        Finset.sum_le_sum fun w _ => by
          rw [← Finset.mul_sum, ← mul_add, ← mul_add]
          exact mul_le_mul_of_nonneg_left (hvb w) (Nat.cast_nonneg _)
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm, ← Finset.sum_mul, hmult,
          mul_comm (finrank ℚ F : ℝ)]
  have e2 : ∑ w ∈ T, P' w ≤ ∑ w ∈ T, (realInProof_100 w - ind w) + ∑ s, ∑ w ∈ T, M' s w + ∑ w ∈ T, logLeFinrank w := by
    calc ∑ w ∈ T, P' w ≤ ∑ w ∈ T, ((realInProof_100 w - ind w) + ∑ s, M' s w + logLeFinrank w) :=
        Finset.sum_le_sum fun w _ => by linarith [hwb w, hic w]
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm]
  have e3Impl : ∑ s, logHeightInProof S.β x (S.β (.inl s)) =
      ∑ s, ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + ∑ s, ∑ w ∈ T, M' s w := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => hB s
  rw [houseInProof_8, hH, hF, e3Impl, hC]
  linarith

end Arithmetic.TangentFormHeights.ValuationConditionCondition
