import P.ArithmeticMiyaokaYau.BranchFrames.Coord2
import P.ArithmeticMiyaokaYau.BranchFrames.FrameConst

noncomputable section

namespace Arithmetic.Parshin.DataImpl.SubringOrderExponentTestData

open Module FunctionFieldCurves IntermediateField SpecialisationHeights UnivFilterCondition Filter DynamicalSetting Val
open scoped Classical NNReal

theorem mulIdentityBranch (mulIdentity_5 : FrameDerivationCondition_3) (mapMulMulNeZeroEq : SpecialisationHeights.ModelCondition) (evalIdentity_4 : PointsImpl) (co : AbsoluteValueIsNonarchimedean) : FinrankFrameCondition := by
  intro S k K _ _ _ _ D hD v hvImpl h1 ν n
  obtain ⟨c1, c2, c3Impl⟩ := co S k K D hD v hvImpl ν n
  choose ξ hξ using (mulIdentity_5 k K D.X S.s D.b hD.branch).1
  obtain ⟨m1, prodEqMul, maxLeMaxRightMap, modelInProof, sizeInProof⟩ := wBound S.n₀ S.n₁
  have bas := (hD.cell ν).2.2
  let d (w : ℕ) : ℝ := maxTop v (valuationBound_9 D.Q (D.G ν w)) (wt v D.b D.ackBound.ξ w)
  have key (w) (hw : w ∈ toNNRealIdentity S.n₀ S.n₁) : 1 ≤ d w ∧ (∀ δ, d w ≤ Real.exp δ → CondSuccCondition v D.X D.b w (D.G ν w) δ) ∧
      (CondSuccCondition v D.X D.b w (D.G ν w) 0 → d w = 1) := by
    obtain ⟨w1Impl, w2Impl⟩ := addBound_45 hD.low.2.1 hD.low.2.2.1 hw
    obtain ⟨p1, -, p2⟩ := evalIdentity_4 k K D.X S.s D.b hD.branch S.L w S.M D.Q _ (D.G ν w) (by omega) (hD.valuationBound_2.1.mono w2Impl)
      hD.normLePow.1 (BijectiveOfRealCondition.zModIff (bas w hw))
    obtain ⟨p2, p3Impl⟩ := p2 v
    replace p3Impl := p3Impl hvImpl h1
    have pos (j) : 0 < wt v D.b D.ackBound.ξ w j := (p2 j).elim fun c h => (v.pos h.1).trans_eq h.2.symm
    obtain ⟨-, -, r1, -, r2⟩ := (mapMulMulNeZeroEq.mvPolynomialIffEval k _ _ (valuationBound_9 D.Q (D.G ν w))).2 v _ fun j => (pos j).le
    obtain ⟨d1, d2⟩ := mapMulMulNeZeroEq.polynomialMvPolynomial_2 k _ _ v (valuationBound_9 D.Q (D.G ν w)) (wt v D.b D.ackBound.ξ w) hvImpl fun j => (p2 j).imp fun _ h => h.2
    refine ⟨r1, fun δ h => ⟨(bas w hw).2, fun a => ?_⟩, fun h => (d2 fun a => ?_).2⟩
    · obtain ⟨a1, a2⟩ := d1 (r2 (p1 (bas w hw).1) pos) a
      rw [p3Impl]
      exact ⟨a1.trans (mul_le_mul_of_nonneg_right h (Real.iSup_nonneg fun j => mul_nonneg (v.nonneg _) (pos j).le)),
        a2.trans (mul_le_mul_of_nonneg_right h (Real.iSup_nonneg fun j => v.nonneg _))⟩
    · have := h.2 a
      rw [p3Impl, Real.exp_zero, one_mul, one_mul] at this
      exact le_antisymm this.2 this.1
  have e : (D.oneLeValuation ν).delta v (wt v D.b D.ackBound.ξ) =
    Real.log (d 2 * d S.n₀ * d S.n₁ * d (2 * S.n₀ + S.n₁ - 1) * d (2 * S.n₀ + S.n₁ + 1)) := rfl
  have op (t : ℝ) (ht : 0 ≤ t) : (∀ η ∈ mulEqCol v D.X S.n₀ S.n₁ (D.G ν) (D.q ν) n, ∀ a, v (evalEqZero D.X D.b (D.u a) η) ≤ t) ↔
      ∀ a, idealMembership_2 v ((D.oneLeValuation ν).matrixDim_2 n) ((D.oneLeValuation ν).dimCarrier v n) ((D.oneLeValuation ν).p a) ≤ t := by
    have lin (a) (c : Fin (dim S.g 2) → k) : evalEqZero D.X D.b (D.u a) (∑ i, c i • D.G ν 2 i) = ∑ i, c i * (D.oneLeValuation ν).p a i := by
      rw [← hξ _ _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (BijectiveOfRealCondition.zModIff (bas 2 m1) i)), map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hξ _ _ (BijectiveOfRealCondition.zModIff (bas 2 m1) i)]; rfl
    have o := (mapMulMulNeZeroEq.spanInProof_7 k _ _ v _ _ hvImpl c1).2 c2
    refine ⟨fun h a => (o _ t ht).mp fun c hc => lin a c ▸ h _ ((c3Impl _).mpr ⟨c, hc, rfl⟩) a, fun h η hη a => ?_⟩
    obtain ⟨c, hc, rfl⟩ := (c3Impl η).mp hη
    exact lin a c ▸ (o _ t ht).mpr (h a) c hc
  have k1Impl := (key _ m1).1
  have k2Impl := (key _ prodEqMul).1
  have k3 := (key _ maxLeMaxRightMap).1
  have k4 := (key _ modelInProof).1
  have k5 := (key _ sizeInProof).1
  have maximalIdealIdentity_2 {a₁ a₂ a₃ a₄ a₅ : ℝ} (h₁ : 1 ≤ a₁) (h₂ : 1 ≤ a₂) (h₃ : 1 ≤ a₃) (h₄ : 1 ≤ a₄) (h₅ : 1 ≤ a₅) :
      a₁ ≤ a₁ * (a₂ * a₃ * (a₄ * a₅)) := le_mul_of_one_le_right (by linarith)
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h₂ h₃) (one_le_mul_of_one_le_of_one_le h₄ h₅))
  have t0 : (0 : ℝ) < max 1 (⨆ a, idealMembership_2 v ((D.oneLeValuation ν).matrixDim_2 n) ((D.oneLeValuation ν).dimCarrier v n) ((D.oneLeValuation ν).p a)) :=
    lt_max_of_lt_left one_pos
  refine ⟨e ▸ Real.log_nonneg (by linarith [maximalIdealIdentity_2 k1Impl k2Impl k3 k4 k5]), Real.log_nonneg (le_max_left _ _),
    fun δ hδ => ⟨(hD.cell ν).1, fun w hw => (key w hw).2.1 _ (le_trans ?_ (Real.exp_le_exp.mpr hδ)),
    (op _ (Real.exp_pos _).le).mpr fun a => ?_⟩, fun θ hθ h => ⟨?_, ?_⟩⟩
  · rw [e, Real.exp_log (by positivity)]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    exacts [by linarith [maximalIdealIdentity_2 k1Impl k2Impl k3 k4 k5], by linarith [maximalIdealIdentity_2 k2Impl k1Impl k3 k4 k5], by linarith [maximalIdealIdentity_2 k3 k2Impl k1Impl k4 k5],
      by linarith [maximalIdealIdentity_2 k4 k2Impl k3 k1Impl k5], by linarith [maximalIdealIdentity_2 k5 k2Impl k3 k4 k1Impl]]
  · rw [MatrixDimDimData.aevalIdentity_4, Real.exp_log t0]
    exact le_max_of_le_right (le_ciSup_of_le (Finite.bddAbove_range _) a le_rfl)
  · rw [e, (key _ m1).2.2 (h.isOpenMemTarget _ m1), (key _ prodEqMul).2.2 (h.isOpenMemTarget _ prodEqMul), (key _ maxLeMaxRightMap).2.2 (h.isOpenMemTarget _ maxLeMaxRightMap),
      (key _ modelInProof).2.2 (h.isOpenMemTarget _ modelInProof), (key _ sizeInProof).2.2 (h.isOpenMemTarget _ sizeInProof)]
    simp
  · rw [MatrixDimDimData.aevalIdentity_4, Real.log_le_iff_le_exp t0]
    exact max_le (Real.one_le_exp hθ) (Real.iSup_le ((op _ (Real.exp_pos _).le).mp h.op) (Real.exp_pos _).le)

end Arithmetic.Parshin.DataImpl.SubringOrderExponentTestData
