module
public import P.ArithmeticVariants.SharpInequalityAssembly.DualConditionCondition
public import P.EffectiveVojtaInequality.HeightBounds.LeadCard

@[expose] public section

noncomputable section
namespace Arithmetic.V.GrowthSteps
open Finset NumberField Height Module Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.HeightBounds Arithmetic.V.valuationInProof IsWeightedHomogeneousLogHeightTheory System
  FinprodEqProdOfMulSupportSubsetLogTheory CoeApplyMapNegEqMapTheory

private theorem frameLeMatrixLead (S : System) (lead : S.B → S.σ) (hl : S.InlLeadCondition_2 lead)
    (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F)
    (h : S.OrderReductionHypotheses x v) (hN : S.InlLeadCondition lead x) :
    ∃ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
      (∀ w, S.matrixLead lead x v (a w) ≠ 0) ∧ (∀ w, S.matrixLead lead x v (b w) ≠ 0) ∧
      logHeight (S.inlInProof_3 v) ≤ infinitePlaceMult (S.matrixLead lead x v) (S.inlInProof_8 lead x) a b +
        ∑ s, logHeightInProof S.β x (S.β (.inl s)) +
        Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3) * finrank ℚ F := by
  classical
  set c0 : ℝ := Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3) with hc0
  choose a ha hab using fun w : InfinitePlace F => matrixLeadLeCard S h hl hN w
  choose b hb hbu hbbImpl using fun w : FinitePlace F => matrixLeadLeInl S h hl hN w
  refine ⟨a, b, fun w => (ha w).1, fun w => (hb w).1, ?_⟩
  obtain ⟨T1, coefficientNormInProof⟩ := oneIdentity_39 x
  obtain ⟨T2Impl, hT2Impl⟩ := oneIdentity_39 (S.inlInProof_3 v)
  obtain ⟨SpanBoundArithmeticActionCondition, coefficientNormMvPolynomial⟩ := oneIdentity_39 (fun k : S.Frame => S.matrixLead lead x v k)
  set T := T1 ∪ T2Impl ∪ SpanBoundArithmeticActionCondition with hT
  have hMulBound_26 : ∀ w ∉ T, w ∉ T1 := fun w hw h1 => hw (by simp [hT, h1])
  have hEquivIdentity_4 : ∀ w ∉ T, w ∉ T2Impl := fun w hw h2 => hw (by simp [hT, h2])
  have hEquivIdentity_5 : ∀ w ∉ T, w ∉ SpanBoundArithmeticActionCondition := fun w hw h3 => hw (by simp [hT, h3])
  have hidImpl : S.inlInProof_3 v ⟨Sum.inl, rfl⟩ = 1 := by
    change (Matrix.of fun s t => v s (Sum.inl t)).det = 1
    convert Matrix.det_one (n := S.σ) (R := F)
    ext s t
    simp [h.2.2.1, Matrix.one_apply]
  set P : InfinitePlace F → ℝ := fun w => Real.log (⨆ J, w (S.inlInProof_3 v J)) with hP
  set P' : FinitePlace F → ℝ := fun w => Real.log (⨆ J, w (S.inlInProof_3 v J)) with hP'
  set M : S.σ → InfinitePlace F → ℝ :=
    fun s w => Real.log (⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) with hM
  set M' : S.σ → FinitePlace F → ℝ :=
    fun s w => Real.log (⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) with hM'
  set castAddNatAdd : InfinitePlace F → ℝ := fun w => Real.log (w (S.matrixLead lead x v (a w))) with hJvImpl
  set realInProof_100 : FinitePlace F → ℝ := fun w => Real.log (w (S.matrixLead lead x v (b w))) with hValuePos_35
  have hH : logHeight (S.inlInProof_3 v) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * P w + ∑ w ∈ T, P' w :=
    heightEqInfinitePlace (S.inlInProof_3 v) ⟨Sum.inl, rfl⟩ hidImpl T fun w hw i hi => hT2Impl w (hEquivIdentity_4 w hw) i hi
  have hB : ∀ s, logHeightInProof S.β x (S.β (.inl s)) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + ∑ w ∈ T, M' s w := fun s =>
    heightEqInfinitePlace (fun l : {l // S.β l = S.β (.inl s)} => x l)
      ⟨.inl (lead (S.β (.inl s))), hl s⟩ (hN.2 s) T fun w hw l hl' => coefficientNormInProof w (hMulBound_26 w hw) l hl'
  have hF : infinitePlaceMult (S.matrixLead lead x v) (S.inlInProof_8 lead x) a b =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * castAddNatAdd w + ∑ w ∈ T, realInProof_100 w := by
    rw [infinitePlaceMult]
    congr 1
    refine (finsum_congr (g := realInProof_100) fun w => ?_).trans ?_
    · have hn : ¬ ∃ i, w (S.inlInProof_8 lead x (b w) i) ≠ 1 := fun ⟨i, hi⟩ => hi (hbu w i)
      simp only [hn, ↓reduceIte, sub_zero, hValuePos_35]
    apply finsum_eq_sum_of_support_subset
    intro w hw
    by_contra hwTImpl
    apply hw
    dsimp only
    rw [coefficientNormMvPolynomial w (hEquivIdentity_5 w hwTImpl) (b w) (hb w).1, Real.log_one]
  have hvb : ∀ w : InfinitePlace F, P w ≤ castAddNatAdd w + ∑ s, M s w + c0 := by
    intro w
    have hIdealEqBy : 0 < w (S.matrixLead lead x v (a w)) := w.1.pos (ha w).1
    have hInlIdentity_3 : ∀ s, 0 < ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := fun s =>
      lt_of_lt_of_le zero_lt_one (le_ciSup_of_le (Finite.bddAbove_range _)
        (⟨.inl (lead (S.β (.inl s))), hl s⟩ : {l // S.β l = S.β (.inl s)})
        (by rw [hN.2 s, map_one]))
    have hMvPolynomialEqZero_2 : 0 < ⨆ J, w (S.inlInProof_3 v J) := lt_of_lt_of_le zero_lt_one
      (le_ciSup_of_le (Finite.bddAbove_range _) ⟨Sum.inl, rfl⟩ (by rw [hidImpl, map_one]))
    have hK : 0 < ((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ := by
      positivity
    have hprodImpl : 0 < ∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) :=
      Finset.prod_pos fun s _ => hInlIdentity_3 s
    have hle : (⨆ J, w (S.inlInProof_3 v J)) ≤
        (((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ) *
        ((∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.matrixLead lead x v (a w))) :=
      Real.iSup_le (hab w) (by positivity)
    have differentiableOnEqExp := Real.log_le_log hMvPolynomialEqZero_2 hle
    rw [Real.log_mul hK.ne' (mul_pos hprodImpl hIdealEqBy).ne', Real.log_mul hprodImpl.ne' hIdealEqBy.ne',
      Real.log_prod (fun s _ => (hInlIdentity_3 s).ne'), ← mul_pow, Real.log_pow] at differentiableOnEqExp
    simp only [hP, hJvImpl, hM, hc0]
    linarith
  have hwb : ∀ w : FinitePlace F, P' w ≤ realInProof_100 w + ∑ s, M' s w := by
    intro w
    have hIdealEqBy : 0 < w (S.matrixLead lead x v (b w)) := w.1.pos (hb w).1
    have hInlIdentity_3 : ∀ s, 0 < ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := fun s =>
      lt_of_lt_of_le zero_lt_one (le_ciSup_of_le (Finite.bddAbove_range _)
        (⟨.inl (lead (S.β (.inl s))), hl s⟩ : {l // S.β l = S.β (.inl s)})
        (by rw [hN.2 s, map_one]))
    have hMvPolynomialEqZero_2 : 0 < ⨆ J, w (S.inlInProof_3 v J) := lt_of_lt_of_le zero_lt_one
      (le_ciSup_of_le (Finite.bddAbove_range _) ⟨Sum.inl, rfl⟩ (by rw [hidImpl, map_one]))
    have hprodImpl : 0 < ∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) :=
      Finset.prod_pos fun s _ => hInlIdentity_3 s
    have hle : (⨆ J, w (S.inlInProof_3 v J)) ≤
        (∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.matrixLead lead x v (b w)) :=
      Real.iSup_le (hbbImpl w) (by positivity)
    have differentiableOnEqExp := Real.log_le_log hMvPolynomialEqZero_2 hle
    rw [Real.log_mul hprodImpl.ne' hIdealEqBy.ne', Real.log_prod (fun s _ => (hInlIdentity_3 s).ne')] at differentiableOnEqExp
    simp only [hP', hValuePos_35, hM']
    linarith
  have hmult : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have e1 : ∑ w : InfinitePlace F, (w.mult : ℝ) * P w ≤
      ∑ w : InfinitePlace F, (w.mult : ℝ) * castAddNatAdd w +
        ∑ s, ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + c0 * finrank ℚ F := by
    calc ∑ w : InfinitePlace F, (w.mult : ℝ) * P w ≤
          ∑ w : InfinitePlace F,
            ((w.mult : ℝ) * castAddNatAdd w + ∑ s, (w.mult : ℝ) * M s w + (w.mult : ℝ) * c0) :=
        Finset.sum_le_sum fun w _ => by
          rw [← Finset.mul_sum, ← mul_add, ← mul_add]
          exact mul_le_mul_of_nonneg_left (hvb w) (Nat.cast_nonneg _)
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm, ← Finset.sum_mul,
          hmult, mul_comm (finrank ℚ F : ℝ)]
  have e2 : ∑ w ∈ T, P' w ≤ ∑ w ∈ T, realInProof_100 w + ∑ s, ∑ w ∈ T, M' s w := by
    calc ∑ w ∈ T, P' w ≤ ∑ w ∈ T, (realInProof_100 w + ∑ s, M' s w) := Finset.sum_le_sum fun w _ => hwb w
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_comm]
  have e3Impl : ∑ s, logHeightInProof S.β x (S.β (.inl s)) =
      ∑ s, ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + ∑ s, ∑ w ∈ T, M' s w := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => hB s
  rw [hH, hF, e3Impl]
  linarith

private theorem cardBound_298 {a : ℕ} {G G' : ℕ → ℕ} (hS : MatrixTranslateIsSymmPhaseCases a G G')
    (σ ν : Type) [Fintype σ] [Fintype ν] :
    Fintype.card σ * Real.log (((Fintype.card σ : ℝ) + 1) * 3) ≤
      G' (Fintype.card (σ ⊕ ν)) := by
  set n := Fintype.card σ
  set m := Fintype.card (σ ⊕ ν)
  have hnm : n ≤ m := by simp [n, m, Fintype.card_sum]
  have he : 3 ≤ (a + 10) ^ 2 :=
    (by norm_num : 3 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)
  have hidImpl : ∀ b, b ≤ G b := fun b =>
    ((show b ≤ a + b + 2 by omega).trans (Nat.le_self_pow (by positivity) _)).trans (hS.1.2 b)
  have hG : G m ≤ G' m := by
    have h9Impl : G^[9] m = G^[8] (G m) := Function.iterate_succ_apply G 8 m
    exact (Function.id_le_iterate_of_id_le hidImpl 8 (G m)).trans (h9Impl ▸ hS.2 m)
  have hpowImpl : n * ((n + 1) * 3) ≤ arithmeticInProof a m := by
    have hn' : n * ((n + 1) * 3) ≤ m * ((m + 1) * 3) := Nat.mul_le_mul hnm (by omega)
    have h4 : m * ((m + 1) * 3) ≤ (m + 2) ^ 3 := by
      rw [pow_succ, pow_two]
      nlinarith
    have h5 : (m + 2) ^ 3 ≤ (a + m + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h6Impl : (a + m + 2) ^ 3 ≤ (a + m + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) he
    exact hn'.trans (h4.trans (h5.trans h6Impl))
  have differentiableOnEqExp : Real.log (((n : ℝ) + 1) * 3) ≤ ((n : ℝ) + 1) * 3 := Real.log_le_self (by positivity)
  calc (n : ℝ) * Real.log (((n : ℝ) + 1) * 3) ≤ n * (((n : ℝ) + 1) * 3) :=
        mul_le_mul_of_nonneg_left differentiableOnEqExp (Nat.cast_nonneg _)
    _ ≤ G' m := by exact_mod_cast (hpowImpl.trans (hS.1.2 m)).trans hG

theorem leadGcongr_2 : IntermediateFieldSubmoduleMatrixData SystemLeadCondition_4 := by
  intro a G G' hS S lead hl F _ _ x v h hN
  obtain ⟨a, b, ha, hb, hle⟩ := frameLeMatrixLead S lead hl F x v h hN
  refine ⟨a, b, ha, hb, hle.trans ?_⟩
  gcongr
  exact cardBound_298 hS S.σ S.ν

end Arithmetic.V.GrowthSteps
