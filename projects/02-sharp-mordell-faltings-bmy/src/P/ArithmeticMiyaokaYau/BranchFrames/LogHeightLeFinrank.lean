import P.ArithmeticMiyaokaYau.BranchFrames.Coord2
import P.ArithmeticMiyaokaYau.BranchFrames.SchemeCondition

noncomputable section

namespace Arithmetic.Parshin.DataImpl.SubringOrderExponentTestData

open Module FunctionFieldCurves IntermediateField SpecialisationHeights UnivFilterCondition Filter DynamicalSetting Val
open scoped Classical NNReal

theorem logHeightLeFinrank_3 (truncCarrier : TruncCarrier) (reflInProof_15 : PointsImpl) (ofPowerSeriesInProof_2 : SubMatrixLowRelEqCases) (branchInProof_30 : FinrankFrameCondition) (polynomialMvPolynomial : AbsoluteValueCondition) (argumentInProof_13 : ExtIsNonarchimedeanCondition)
    (branchInProof_28 : AbsoluteValuePlaceCondition) : NumberFieldFinrankCondition_17 := by
  intro E _ _ _ T S K _ _ _ D N J f f₁ Z V y l hD hlocNoeth hf hV hZImpl hfE hlocNoeth_2 hP hFs
  obtain ⟨hna, haddImpl, hscImpl, -, differentiableOnEqExp⟩ := argumentInProof_13 E T
  have hm : 2 ≤ S.m := hD.low.2.2.2
  have hmem : ∀ i, f i ∈ D.X.R S.m 0 := fun i => hf.2 ▸ Submodule.subset_span ⟨i, rfl⟩
  have hmemImpl : ∀ i, D.f i ∈ D.X.R S.m 0 := fun i => hD.basis.1.2 ▸ Submodule.subset_span ⟨i, rfl⟩
  have hCoordMemMaxContactIdeal : ∀ i, f₁ i ∈ D.X.R 1 0 := fun i => hV.1.2 ▸ Submodule.subset_span ⟨i, rfl⟩
  have hBasisIdentity_3 : ∀ i, D.f₁ i ∈ D.X.R 1 0 := fun i => hD.basis.2.2 ▸ Submodule.subset_span ⟨i, rfl⟩
  have hw : 0 < S.m := by omega
  have hEvalEqNorm := (ofPowerSeriesInProof_2 AlgebraicClosureCarrier K D.X S.s D.b hD.branch S.L' S.m S.M' D.Q' _ f hw hD.valuationBound_2.2.1 hD.normLePow.2.1 hmem hf).2
    S.σ' D.f hD.basis.1 hD.unit.1
  have hN₁ := (ofPowerSeriesInProof_2 AlgebraicClosureCarrier K D.X S.s D.b hD.branch S.L₁ 1 S.M₁ D.Q₁ _ f₁ one_pos hD.valuationBound_2.2.2 hD.normLePow.2.2 hCoordMemMaxContactIdeal
    hV.1).2 S.σ₁ D.f₁ hD.basis.2 hD.unit.2
  have hPf := reflInProof_15 AlgebraicClosureCarrier K D.X S.s D.b hD.branch S.L' S.m S.M' D.Q' _ D.f hw hD.valuationBound_2.2.1 hD.normLePow.2.1 hmemImpl
  have hBranchIdentity_2 := reflInProof_15 AlgebraicClosureCarrier K D.X S.s D.b hD.branch S.L₁ 1 S.M₁ D.Q₁ _ D.f₁ one_pos hD.valuationBound_2.2.2 hD.normLePow.2.2 hBasisIdentity_3
  have hGf := branchInProof_28 AlgebraicClosureCarrier K D.X S.s D.b hD.branch S.L' S.m S.M' D.Q' _ f hw hD.valuationBound_2.2.1 hD.normLePow.2.1 hmem
  have hBranchIdentity := branchInProof_28 AlgebraicClosureCarrier K D.X S.s D.b hD.branch S.L₁ 1 S.M₁ D.Q₁ _ f₁ one_pos hD.valuationBound_2.2.2 hD.normLePow.2.2 hCoordMemMaxContactIdeal
  have hvol : ∀ v ∈ Set.range T.inf ∪ Set.range T.fin,
      D.ackBound.integralIdentity v + l v ≤ -Real.log (v ((valuationBound_9 D.Q' f).submatrix id S.σ').det) := by
    intro v hvImpl
    have hwt : ∀ j, 0 < wt v D.b (fun j => (D.Q' j).val D.X.x) S.m j := fun j => by
      obtain ⟨c, hc0, hc⟩ := (hPf.2.2 v).1 j
      rw [hc]; exact v.pos hc0
    have hR := (truncCarrier AlgebraicClosureCarrier (Fin S.M') _ (valuationBound_9 D.Q' D.f)).2 v _ (fun j => (hwt j).le)
    have hpos : 0 < submatrixDet v (valuationBound_9 D.Q' D.f) (wt v D.b (fun j => (D.Q' j).val D.X.x) S.m) :=
      hR.2.2.2.2 (hPf.1 hD.basis.1.1) hwt
    have hdetImpl : 0 < v ((valuationBound_9 D.Q' f).submatrix id S.σ').det := v.pos hEvalEqNorm.1
    have e : submatrixDet v (valuationBound_9 D.Q' f) (wt v D.b (fun j => (D.Q' j).val D.X.x) S.m) =
        submatrixDet v ((valuationBound_9 D.Q' f).submatrix id S.σ' * valuationBound_9 D.Q' D.f) (wt v D.b (fun j => (D.Q' j).val D.X.x) S.m) :=
      congrArg (fun A => submatrixDet v A (wt v D.b (fun j => (D.Q' j).val D.X.x) S.m)) hEvalEqNorm.2.1
    have hg : placeInProof_2 v D.X D.b S.L' S.m f ≤ Real.exp (-l v) := by
      unfold placeInProof_2
      refine Real.iSup_le (fun Q => ?_) (Real.exp_pos _).le
      have h1 := hP.integralIdentity v hvImpl Q.1 (fun j => (Q.2 j).1)
      calc natDegreeEqDet v D.X D.b S.m f Q.1 = Real.exp (-l v) * (Real.exp (l v) * natDegreeEqDet v D.X D.b S.m f Q.1) := by
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        _ ≤ Real.exp (-l v) * 1 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = Real.exp (-l v) := mul_one _
    have hM : v ((valuationBound_9 D.Q' f).submatrix id S.σ').det *
        submatrixDet v (valuationBound_9 D.Q' D.f) (wt v D.b (fun j => (D.Q' j).val D.X.x) S.m) ≤ Real.exp (-l v) := by
      rw [← hR.1, ← e, ← hGf v]; exact hg
    have hl := Real.log_le_log (mul_pos hdetImpl hpos) hM
    rw [Real.log_mul hdetImpl.ne' hpos.ne', Real.log_exp] at hl
    have ev : D.ackBound.integralIdentity v = Real.log (submatrixDet v (valuationBound_9 D.Q' D.f) (wt v D.b (fun j => (D.Q' j).val D.X.x) S.m)) := rfl
    linarith
  have hLogIdentity_176 : ∀ v : AbsoluteValue AlgebraicClosureCarrier ℝ, Real.log (placeInProof_2 v D.X D.b S.L₁ 1 f₁) =
      Real.log (v ((valuationBound_9 D.Q₁ f₁).submatrix id S.σ₁).det) + D.ackBound.logInProof_44 v := by
    intro v
    have hwt : ∀ j, 0 < wt v D.b (fun j => (D.Q₁ j).val D.X.x) 1 j := fun j => by
      obtain ⟨c, hc0, hc⟩ := (hBranchIdentity_2.2.2 v).1 j
      rw [hc]; exact v.pos hc0
    have hR := (truncCarrier AlgebraicClosureCarrier (Fin S.M₁) _ (valuationBound_9 D.Q₁ D.f₁)).2 v _ (fun j => (hwt j).le)
    have hpos : 0 < submatrixDet v (valuationBound_9 D.Q₁ D.f₁) (wt v D.b (fun j => (D.Q₁ j).val D.X.x) 1) :=
      hR.2.2.2.2 (hBranchIdentity_2.1 hD.basis.2.1) hwt
    have hdetImpl : 0 < v ((valuationBound_9 D.Q₁ f₁).submatrix id S.σ₁).det := v.pos hN₁.1
    have e : submatrixDet v (valuationBound_9 D.Q₁ f₁) (wt v D.b (fun j => (D.Q₁ j).val D.X.x) 1) =
        submatrixDet v ((valuationBound_9 D.Q₁ f₁).submatrix id S.σ₁ * valuationBound_9 D.Q₁ D.f₁) (wt v D.b (fun j => (D.Q₁ j).val D.X.x) 1) :=
      congrArg (fun A => submatrixDet v A (wt v D.b (fun j => (D.Q₁ j).val D.X.x) 1)) hN₁.2.1
    have ev : D.ackBound.logInProof_44 v = Real.log (submatrixDet v (valuationBound_9 D.Q₁ D.f₁) (wt v D.b (fun j => (D.Q₁ j).val D.X.x) 1)) := rfl
    rw [hBranchIdentity v, e, hR.1, Real.log_mul hdetImpl.ne' hpos.ne', ev]
  have hg2 : (0 : ℝ) ≤ 2 * S.g - 2 := by
    have h := hD.low.1
    have : (2 : ℝ) ≤ S.g := by exact_mod_cast h
    linarith
  have hLogNonneg_2 : ∀ v ∈ Set.range T.inf ∪ Set.range T.fin, D.ackBound.minInProof_6 J v ≤ y v := by
    rintro v (⟨w, rfl⟩ | ⟨w, rfl⟩)
    · exact (min_le_left _ _).trans (hP.inf w)
    · rcases hP.fin w with h | ⟨hN!, ν, κ, θ, hθ, hc, ht, hy⟩
      · exact (min_le_left _ _).trans h
      · have hL := factorialEqOne_4 (hna w) hlocNoeth hN!
        obtain ⟨-, -, -, h4⟩ := branchInProof_30 S AlgebraicClosureCarrier K D hD (T.fin w) (hna w) hL ν κ.ν
        obtain ⟨hδ, hIcoMembership⟩ := h4 θ hθ hc
        obtain ⟨t1, t2⟩ := polynomialMvPolynomial S AlgebraicClosureCarrier K D hD (T.fin w) ν κ.ν κ.m
        refine (min_le_right _ _).trans ((ciInf_le (Finite.bddBelow_range _) (ν, κ)).trans ?_)
        have e : D.ackBound.maxAevalIdentity J (T.fin w) (ν, κ) = (2 * S.g - 2) * (max ((D.oneLeValuation ν).aevalIdentity_4 (T.fin w) κ.ν)
          (valuationEqOne_2 (T.fin w) D.b D.u 1 - κ.α * rankLeMinpoly (T.fin w) (D.q ν)) + valuationEqOne_2 (T.fin w) D.b D.u S.r -
            valuationEqOne_2 (T.fin w) D.b D.u 1) + 3 * κ.z * rankLeMinpoly (T.fin w) (D.q ν) + S.A * ((D.oneLeValuation ν).delta (T.fin w)
              (wt (T.fin w) D.b D.ackBound.ξ) + (D.oneLeValuation ν).maximalIdealIdentity (T.fin w) κ.ν κ.m) := rfl
        rw [e, hδ, le_antisymm ((t2 0 le_rfl).mpr ht) t1]
        linarith [mul_le_mul_of_nonneg_left
          (max_le_max_right (valuationEqOne_2 (T.fin w) D.b D.u 1 - κ.α * rankLeMinpoly (T.fin w) (D.q ν)) hIcoMembership) hg2]
  have hbnImpl : (0 : ℝ) ≤ S.m * (S.m - 1) / 2 := by
    have : (2 : ℝ) ≤ S.m := by exact_mod_cast hm
    have : (0 : ℝ) ≤ S.m * (S.m - 1) := by nlinarith
    linarith
  have hMulBound_28 : subalgebraInProof E ((valuationBound_9 D.Q' f).submatrix id S.σ').det := subalgebraDet _ fun i j => hfE i (S.σ' j)
  have hd₁ : subalgebraInProof E ((valuationBound_9 D.Q₁ f₁).submatrix id S.σ₁).det := subalgebraDet _ fun i j => hlocNoeth_2 i (S.σ₁ j)
  have hMDivisibility_2 := differentiableOnEqExp _ hMulBound_28
  have hl₁ := differentiableOnEqExp _ hd₁
  have hzInProof := hV.2 E T hZImpl
  have hA1 : submonoidAbsoluteValue T (fun v => -1 * Real.log (v ((valuationBound_9 D.Q' f).submatrix id S.σ').det)) ∧
      T.disjointUnionImpl (fun v => -1 * Real.log (v ((valuationBound_9 D.Q' f).submatrix id S.σ').det)) =
        -1 * T.disjointUnionImpl (fun v => Real.log (v ((valuationBound_9 D.Q' f).submatrix id S.σ').det)) := hscImpl _ (-1) hMDivisibility_2.1
  have hR2Impl := haddImpl (fun v => Real.log (v ((valuationBound_9 D.Q₁ f₁).submatrix id S.σ₁).det))
    (fun v => -1 * Real.log (v ((valuationBound_9 D.Q' f).submatrix id S.σ').det)) hl₁.1 hA1.1
  have hR3 := haddImpl (fun v => -Real.log (placeInProof_2 v D.X D.b S.L₁ 1 f₁))
    (fun v => Real.log (v ((valuationBound_9 D.Q₁ f₁).submatrix id S.σ₁).det) +
      -1 * Real.log (v ((valuationBound_9 D.Q' f).submatrix id S.σ').det)) hzInProof.1 hR2Impl.1
  have hY : submonoidAbsoluteValue T (fun v => S.m * (S.m - 1) / 2 * y v) ∧
      T.disjointUnionImpl (fun v => S.m * (S.m - 1) / 2 * y v) = S.m * (S.m - 1) / 2 * T.disjointUnionImpl y := hscImpl y _ hP.fs.1
  have hCardLeR := haddImpl (fun v => S.m * (S.m - 1) / 2 * y v)
    (fun v => -Real.log (placeInProof_2 v D.X D.b S.L₁ 1 f₁) + (Real.log (v ((valuationBound_9 D.Q₁ f₁).submatrix id S.σ₁).det) +
      -1 * Real.log (v ((valuationBound_9 D.Q' f).submatrix id S.σ').det))) hY.1 hR3.1
  have hG := haddImpl (fun v => D.ackBound.minIntegralIdentity J v) l hFs hP.fs.2
  have hptImpl : ∀ v ∈ Set.range T.inf ∪ Set.range T.fin, D.ackBound.minIntegralIdentity J v + l v ≤
      S.m * (S.m - 1) / 2 * y v + (-Real.log (placeInProof_2 v D.X D.b S.L₁ 1 f₁) +
        (Real.log (v ((valuationBound_9 D.Q₁ f₁).submatrix id S.σ₁).det) +
          -1 * Real.log (v ((valuationBound_9 D.Q' f).submatrix id S.σ').det))) := by
    intro v hvImpl
    have eg : D.ackBound.minIntegralIdentity J v = S.m * (S.m - 1) / 2 * D.ackBound.minInProof_6 J v + D.ackBound.integralIdentity v - D.ackBound.logInProof_44 v := rfl
    have h1 := hvol v hvImpl
    have h2 := hLogIdentity_176 v
    have h3 := mul_le_mul_of_nonneg_left (hLogNonneg_2 v hvImpl) hbnImpl
    linarith
  have hcmp := (haddImpl _ _ hG.1 hCardLeR.1).2.2 0 (fun v => by rw [add_zero]; exact hptImpl _ (.inl ⟨v, rfl⟩))
    (fun v => hptImpl _ (.inr ⟨v, rfl⟩))
  linarith [hG.2.1, hCardLeR.2.1, hR3.2.1, hR2Impl.2.1, hY.2, hA1.2, hMDivisibility_2.2, hl₁.2, hzInProof.2]

end Arithmetic.Parshin.DataImpl.SubringOrderExponentTestData
