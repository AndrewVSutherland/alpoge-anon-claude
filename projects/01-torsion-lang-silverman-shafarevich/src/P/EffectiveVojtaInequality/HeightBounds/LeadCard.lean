module
public import P.EffectiveVojtaInequality.HeightBounds.MatrixLeadLeInl

@[expose] public section

noncomputable section
namespace Arithmetic.V.valuationInProof.FinprodEqProdOfMulSupportSubsetLogTheory
open Finset NumberField Height Module

theorem oneIdentity_39 {F : Type} [Field F] [NumberField F] {ι : Type} [Finite ι] (f : ι → F) :
    ∃ T : Finset (FinitePlace F), ∀ w ∉ T, ∀ i, f i ≠ 0 → w (f i) = 1 := by
  classical
  have hfin : (⋃ i ∈ {i | f i ≠ 0}, Function.mulSupport fun w : FinitePlace F => w (f i)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun i hi => FinitePlace.hasFiniteMulSupport hi
  refine ⟨hfin.toFinset, fun w hw i hi => ?_⟩
  by_contra hNeInProof
  apply hw
  rw [Set.Finite.mem_toFinset]
  exact Set.mem_biUnion hi hNeInProof

theorem heightEqInfinitePlace {F : Type} [Field F] [NumberField F] {ι : Type} [Finite ι] (y : ι → F) (i0 : ι)
    (hy : y i0 = 1) (T : Finset (FinitePlace F)) (hT : ∀ w ∉ T, ∀ i, y i ≠ 0 → w (y i) = 1) :
    logHeight y = ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (⨆ i, v (y i)) +
      ∑ w ∈ T, Real.log (⨆ i, w (y i)) := by
  have hy0 : y ≠ 0 := fun h0 => by
    have := congrFun h0 i0
    rw [hy, Pi.zero_apply] at this
    exact one_ne_zero this
  have hinf : ∀ v : InfinitePlace F, 1 ≤ ⨆ i, v (y i) := fun v =>
    le_ciSup_of_le (Finite.bddAbove_range _) i0 (by rw [hy, map_one])
  have hfin : ∀ w : FinitePlace F, 1 ≤ ⨆ i, w (y i) := fun w =>
    le_ciSup_of_le (Finite.bddAbove_range _) i0 (by rw [hy, map_one])
  have hout : ∀ w ∉ T, (⨆ i, w (y i)) = 1 := fun w hw =>
    le_antisymm (Real.iSup_le (fun i => by
      by_cases hi : y i = 0
      · rw [hi, map_zero]; exact zero_le_one
      · rw [hT w hw i hi]) zero_le_one) (hfin w)
  rw [logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hy0,
    finprod_eq_prod_of_mulSupport_subset (s := T) _ (fun w hw => by
      by_contra hwTImpl
      exact hw (hout w hwTImpl))]
  have h1 : 0 < ∏ v : InfinitePlace F, (⨆ i, v (y i)) ^ v.mult :=
    Finset.prod_pos fun v _ => pow_pos (lt_of_lt_of_le zero_lt_one (hinf v)) _
  have h2 : 0 < ∏ w ∈ T, ⨆ i, w (y i) := Finset.prod_pos fun w _ => lt_of_lt_of_le zero_lt_one (hfin w)
  rw [Real.log_mul h1.ne' h2.ne', Real.log_prod (fun v _ => (pow_pos (lt_of_lt_of_le zero_lt_one (hinf v)) _).ne'),
    Real.log_prod (fun w _ => (lt_of_lt_of_le zero_lt_one (hfin w)).ne')]
  simp only [Real.log_pow]

end Arithmetic.V.valuationInProof.FinprodEqProdOfMulSupportSubsetLogTheory

namespace Arithmetic.V.valuationInProof
open Finset NumberField Height Module System IsWeightedHomogeneousLogHeightTheory FinprodEqProdOfMulSupportSubsetLogTheory CoeApplyMapNegEqMapTheory

theorem leadCard : SystemLeadCondition_11 := by
  intro S lead hl
  refine ⟨Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3), ?_⟩
  intro F _ _ x v h hN
  classical
  set c0 : ℝ := Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3) with hc0
  have hinf := fun w : InfinitePlace F => matrixLeadLeCard S h hl hN w
  have hfin := fun w : FinitePlace F => matrixLeadLeInl S h hl hN w
  choose a ha hab using hinf
  choose b hb hbu hbbImpl using hfin
  refine ⟨a, b, ha, hb, ?_⟩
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
      rw [if_neg hn, sub_zero, hValuePos_35]
    apply finsum_eq_sum_of_support_subset
    intro w hw
    by_contra hwTImpl
    apply hw
    simp only [hValuePos_35]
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

end Arithmetic.V.valuationInProof
