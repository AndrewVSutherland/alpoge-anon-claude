module
public import P.EffectiveVojtaInequality.HeightBounds.DualConditionCondition
public import P.EffectiveVojtaInequality.HeightBounds.LeadCard

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.HeightBounds
open Finset NumberField Height Module Arithmetic.V.valuationInProof System IsWeightedHomogeneousLogHeightTheory FinprodEqProdOfMulSupportSubsetLogTheory CoeApplyMapNegEqMapTheory
open Fintype (card)

private theorem frameLeMatrixLead_2 (S : System) (lead : S.B → S.σ) (hl : S.InlLeadCondition_2 lead) (F : Type) [Field F]
    [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) (h : S.OrderReductionHypotheses x v) (hN : S.InlLeadCondition lead x) :
    ∃ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
      (∀ w, S.matrixLead lead x v (a w) ≠ 0) ∧ (∀ w, S.matrixLead lead x v (b w) ≠ 0) ∧
      logHeight (S.inlInProof_3 v) ≤ infinitePlaceMult (S.matrixLead lead x v) (S.inlInProof_8 lead x) a b +
        ∑ s, logHeightInProof S.β x (S.β (.inl s)) +
          Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3) * finrank ℚ F := by
  classical
  set c0 : ℝ := Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3) with hc0
  have hinf := fun w : InfinitePlace F => matrixLeadLeCard S h hl hN w
  have hfin := fun w : FinitePlace F => matrixLeadLeInl S h hl hN w
  choose a ha hab using hinf
  choose b hb hbu hbbImpl using hfin
  refine ⟨a, b, fun w => (ha w).1, fun w => (hb w).1, ?_⟩
  obtain ⟨T1, coefficientNormInProof⟩ := oneIdentity_39 x
  obtain ⟨T2Impl, hT2Impl⟩ := oneIdentity_39 (S.inlInProof_3 v)
  obtain ⟨SpanBoundArithmeticActionCondition, coefficientNormMvPolynomial⟩ := oneIdentity_39 (fun k : S.Frame => S.matrixLead lead x v k)
  set T := T1 ∪ T2Impl ∪ SpanBoundArithmeticActionCondition with hT
  have hMulBound_26 : ∀ w ∉ T, w ∉ T1 := fun w hw h1 => hw (by simp [hT, h1])
  have hEquivIdentity_4 : ∀ w ∉ T, w ∉ T2Impl := fun w hw h2 => hw (by simp [hT, h2])
  have hEquivIdentity_5 : ∀ w ∉ T, w ∉ SpanBoundArithmeticActionCondition := fun w hw h3 => hw (by simp [hT, h3])
  have hidImpl : S.inlInProof_3 v ⟨Sum.inl, rfl⟩ = 1 := by
    have hvImpl := h.2.2.1
    show (Matrix.of fun s t => v s (Sum.inl t)).det = 1
    convert Matrix.det_one (n := S.σ) (R := F)
    ext s t
    simp [hvImpl, Matrix.one_apply]
  set P : InfinitePlace F → ℝ := fun w => Real.log (⨆ J, w (S.inlInProof_3 v J)) with hP
  set P' : FinitePlace F → ℝ := fun w => Real.log (⨆ J, w (S.inlInProof_3 v J)) with hP'
  set M : S.σ → InfinitePlace F → ℝ := fun s w => Real.log (⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) with hM
  set M' : S.σ → FinitePlace F → ℝ := fun s w => Real.log (⨆ l : {l // S.β l = S.β (.inl s)}, w (x l))
    with hM'
  set castAddNatAdd : InfinitePlace F → ℝ := fun w => Real.log (w (S.matrixLead lead x v (a w))) with hJvImpl
  set realInProof_100 : FinitePlace F → ℝ := fun w => Real.log (w (S.matrixLead lead x v (b w))) with hValuePos_35
  have hH : logHeight (S.inlInProof_3 v) = ∑ w : InfinitePlace F, (w.mult : ℝ) * P w + ∑ w ∈ T, P' w :=
    heightEqInfinitePlace (S.inlInProof_3 v) ⟨Sum.inl, rfl⟩ hidImpl T fun w hw i hi => hT2Impl w (hEquivIdentity_4 w hw) i hi
  have hB : ∀ s, logHeightInProof S.β x (S.β (.inl s)) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + ∑ w ∈ T, M' s w := fun s =>
    heightEqInfinitePlace (fun l : {l // S.β l = S.β (.inl s)} => x l) ⟨.inl (lead (S.β (.inl s))), hl s⟩ (hN.2 s) T
      fun w hw l hl' => coefficientNormInProof w (hMulBound_26 w hw) l hl'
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
    show Real.log (w (S.matrixLead lead x v (b w))) = 0
    rw [coefficientNormMvPolynomial w (hEquivIdentity_5 w hwTImpl) (b w) (hb w).1, Real.log_one]
  have hvb : ∀ w : InfinitePlace F, P w ≤ castAddNatAdd w + ∑ s, M s w + c0 := by
    intro w
    have hIdealEqBy : 0 < w (S.matrixLead lead x v (a w)) := w.1.pos (ha w).1
    have hMPos : ∀ s, 0 < ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := fun s =>
      lt_of_lt_of_le zero_lt_one (le_ciSup_of_le (Finite.bddAbove_range _)
        (⟨.inl (lead (S.β (.inl s))), hl s⟩ : {l // S.β l = S.β (.inl s)}) (by rw [hN.2 s, map_one]))
    have hPosOfMulPosRightIdentity : 0 < ⨆ J, w (S.inlInProof_3 v J) := lt_of_lt_of_le zero_lt_one
      (le_ciSup_of_le (Finite.bddAbove_range _) ⟨Sum.inl, rfl⟩ (by rw [hidImpl, map_one]))
    have hK : 0 < ((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ := by positivity
    have hprodImpl : 0 < ∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := Finset.prod_pos fun s _ => hMPos s
    have hle : (⨆ J, w (S.inlInProof_3 v J)) ≤ (((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ) *
        ((∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.matrixLead lead x v (a w))) :=
      Real.iSup_le (hab w) (by positivity)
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
    have hPosOfMulPosRightIdentity : 0 < ⨆ J, w (S.inlInProof_3 v J) := lt_of_lt_of_le zero_lt_one
      (le_ciSup_of_le (Finite.bddAbove_range _) ⟨Sum.inl, rfl⟩ (by rw [hidImpl, map_one]))
    have hprodImpl : 0 < ∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := Finset.prod_pos fun s _ => hMPos s
    have hle : (⨆ J, w (S.inlInProof_3 v J)) ≤
        (∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.matrixLead lead x v (b w)) :=
      Real.iSup_le (hbbImpl w) (by positivity)
    have differentiableOnEqExp := Real.log_le_log hPosOfMulPosRightIdentity hle
    rw [Real.log_mul hprodImpl.ne' hIdealEqBy.ne', Real.log_prod (fun s _ => (hMPos s).ne')] at differentiableOnEqExp
    simp only [hP', hValuePos_35, hM']
    linarith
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
  have e2 : ∑ w ∈ T, P' w ≤ ∑ w ∈ T, realInProof_100 w + ∑ s, ∑ w ∈ T, M' s w := by
    calc ∑ w ∈ T, P' w ≤ ∑ w ∈ T, (realInProof_100 w + ∑ s, M' s w) := Finset.sum_le_sum fun w _ => hwb w
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_comm]
  have e3Impl : ∑ s, logHeightInProof S.β x (S.β (.inl s)) =
      ∑ s, ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + ∑ s, ∑ w ∈ T, M' s w := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => hB s
  rw [hH, hF, e3Impl]
  linarith

private theorem addLePow_151 {k n : ℕ} (hk : k ≤ n) : k * ((k + 1) * 3) ≤ (n + 2) ^ (n + 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.le_zero.mp hk]
  have h3 : n + 2 ≤ (n + 2) ^ n := Nat.le_self_pow hn.ne' _
  have hp : (n + 2) ^ (n + 2) = (n + 2) ^ n * (n + 2) ^ 2 := pow_add _ _ _
  have hkkImpl : k * ((k + 1) * 3) ≤ n * ((n + 1) * 3) := Nat.mul_le_mul hk (Nat.mul_le_mul_right _ (by omega))
  rw [hp]
  nlinarith

private theorem logBound_5 {G G' : ℕ → ℕ} (hG : Lift G G') (k n : ℕ) (hk : k ≤ n) :
    (k : ℝ) * Real.log (((k : ℝ) + 1) * 3) ≤ G' n := by
  have hidImpl : id ≤ G := fun b => (Nat.le_self_pow (by omega) b).trans
    ((Nat.pow_le_pow_left (by omega) _).trans (hG.1.2 b))
  have hitImpl : G n ≤ G^[99] n := by
    rw [Function.iterate_succ_apply]
    exact Function.id_le_iterate_of_id_le hidImpl 98 (G n)
  have hnatImpl : k * ((k + 1) * 3) ≤ G' n := ((addLePow_151 hk).trans (hG.1.2 n)).trans (hitImpl.trans (hG.2 n))
  have differentiableOnEqExp : Real.log (((k : ℝ) + 1) * 3) ≤ ((k : ℝ) + 1) * 3 :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  calc (k : ℝ) * Real.log (((k : ℝ) + 1) * 3) ≤ (k : ℝ) * (((k : ℝ) + 1) * 3) :=
        mul_le_mul_of_nonneg_left differentiableOnEqExp (Nat.cast_nonneg _)
    _ ≤ G' n := by exact_mod_cast hnatImpl

theorem leadGcongr : LiftCondition_34 := by
  intro G G' hG S lead hl F _ _ x v h hN
  obtain ⟨a, b, ha, hb, hle⟩ := frameLeMatrixLead_2 S lead hl F x v h hN
  refine ⟨a, b, ha, hb, hle.trans ?_⟩
  have hc := logBound_5 hG (card S.σ) (card (S.σ ⊕ S.ν)) (by rw [Fintype.card_sum]; omega)
  gcongr

end Arithmetic.V.EffectiveForm.HeightBounds
