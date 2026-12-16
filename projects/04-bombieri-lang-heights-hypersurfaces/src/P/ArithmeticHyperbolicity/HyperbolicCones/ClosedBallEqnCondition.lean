import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.HyperbolicCones.IooMembership
import P.ArithmeticHyperbolicity.HyperbolicCones.Matrix

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex Matrix

namespace Arithmetic.Hyperbolic

open AestronglyMeasurableDerivDerivFunTheory LinearIndependentLeSpanPiEqSumUnivTheory

variable {N n : ℕ}

private lemma eqnCondition_4 (C : Cone N n) {y V W : Space N} (hV : C.EqnCondition y V) (hW : C.EqnCondition y W) :
    C.EqnCondition y (V + W) := fun j => by rw [dotProduct_add, hV j, hW j, add_zero]

private lemma dotProductSmulSmulZero (C : Cone N n) {y V : Space N} (c : ℂ) (hV : C.EqnCondition y V) :
    C.EqnCondition y (c • V) := fun j => by rw [dotProduct_smul, hV j, smul_zero]

private lemma eqnCondition_5 (C : Cone N n) {y V W : Space N} (hV : C.EqnCondition y V) (hW : C.EqnCondition y W) :
    C.EqnCondition y (V - W) := fun j => by rw [dotProduct_sub, hV j, hW j, sub_zero]

private lemma algebraMapGt_2 (C : Cone N n) {y : Space N} {ι : Type} (s : Finset ι) (c : ι → ℂ)
    (V : ι → Space N) (hV : ∀ i, C.EqnCondition y (V i)) : C.EqnCondition y (∑ i ∈ s, c i • V i) :=
  Finset.sum_induction _ (C.EqnCondition y) (fun _ _ => eqnCondition_4 C) (fun j => by simp)
    fun i _ => dotProductSmulSmulZero C (c i) (hV i)

private lemma aEqB_40 {A B : Matrix (Fin N) (Fin N) ℂ} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun v => by simpa using h v)

private lemma linearIndependentInProof_2 {m : ℕ} {F L : Fin m → Space N}
    (h : ∀ a b, L a ⬝ᵥ F b = if a = b then 1 else 0) : LinearIndependent ℂ F := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have := congrArg (fun v => L i ⬝ᵥ v) hg
  simpa [dotProduct_sum, dotProduct_smul, h] using this

private lemma matrixGt_38 {M : ℂ → Fin N → Fin N → ℂ} {v : ℂ → Space N} (hM : ContinuousOnClosedBallCondition M) (hvImpl : ContinuousOnClosedBallCondition v) :
    ContinuousOnClosedBallCondition (fun z => Matrix.of (M z) *ᵥ v z) := by
  refine continuousOnPiDifferentiableOnPi fun k => ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  exact sumGt_12 _ fun l _ => mulGt_12 (continuousApplyCompContinuousOnGt (continuousApplyCompContinuousOnGt hM k) l) (continuousApplyCompContinuousOnGt hvImpl l)

private lemma matrixGt_35 {M : ℂ → Fin N → Fin N → ℂ} {v : ℂ → Space N} (hM : ContinuousOnClosedBallCondition M) (hvImpl : ContinuousOnClosedBallCondition v) :
    ContinuousOnClosedBallCondition (fun z => v z ᵥ* Matrix.of (M z)) := by
  refine continuousOnPiDifferentiableOnPi fun k => ?_
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply]
  exact sumGt_12 _ fun l _ => mulGt_12 (continuousApplyCompContinuousOnGt hvImpl l) (continuousApplyCompContinuousOnGt (continuousApplyCompContinuousOnGt hM l) k)

private lemma matrixGt_36 {M M' : ℂ → Fin N → Fin N → ℂ} (hM : ContinuousOnClosedBallCondition M) (hM' : ContinuousOnClosedBallCondition M') :
    ContinuousOnClosedBallCondition (fun z k l => (Matrix.of (M z) * Matrix.of (M' z)) k l) := by
  refine continuousOnPiDifferentiableOnPi fun k => continuousOnPiDifferentiableOnPi fun l => ?_
  simp only [Matrix.mul_apply, Matrix.of_apply]
  exact sumGt_12 _ fun j _ => mulGt_12 (continuousApplyCompContinuousOnGt (continuousApplyCompContinuousOnGt hM k) j) (continuousApplyCompContinuousOnGt (continuousApplyCompContinuousOnGt hM' j) l)

private lemma matrixEqV_4 (valueInProof_6 : ClosedBallCondition) (C : Cone N n) {X : ℂ → Space N}
    (hX : ContinuousOnClosedBallCondition X) (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.pts) :
    ∃ R : ℂ → Fin N → Fin N → ℂ, ContinuousOnClosedBallCondition R ∧ ∀ z ∈ closedBall (0 : ℂ) 1,
      (∀ V, C.EqnCondition (X z) (Matrix.of (R z) *ᵥ V)) ∧
      ∀ V, C.EqnCondition (X z) V → Matrix.of (R z) *ᵥ V = V := by
  obtain ⟨ι, _, m, Q, hQ⟩ := mvPolynomialIdentity_256 C
  obtain ⟨g, hg, hg1⟩ := valueInProof_6 ι (fun z i => MvPolynomial.eval (X z) (m i))
    (continuousOnPiDifferentiableOnPi fun i => mvPolynomialGt_7 hX (m i)) (by
      intro z hz h
      obtain ⟨i, hi⟩ := (hQ _ (hXC z hz)).1
      exact hi (congrFun h i))
  refine ⟨fun z k l => ∑ i, g z i * MvPolynomial.eval (X z) (Q i k l), ?_, ?_⟩
  · exact continuousOnPiDifferentiableOnPi fun k => continuousOnPiDifferentiableOnPi fun l =>
      sumGt_12 _ fun i _ => mulGt_12 (continuousApplyCompContinuousOnGt hg i) (mvPolynomialGt_7 hX _)
  intro z hz
  have key : ∀ V, Matrix.of (fun k l => ∑ i, g z i * MvPolynomial.eval (X z) (Q i k l)) *ᵥ V =
      ∑ i, g z i • (Matrix.of (fun k l => MvPolynomial.eval (X z) (Q i k l)) *ᵥ V) := by
    intro V
    ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨-, hT, hF⟩ := hQ _ (hXC z hz)
  refine ⟨fun V => ?_, fun V hV => ?_⟩
  · rw [key]
    exact algebraMapGt_2 C _ _ _ fun i => hT i V
  · rw [key]
    simp_rw [hF _ V hV, smul_smul, ← Finset.sum_smul]
    have h1 := hg1 z hz
    simp only [dotProduct] at h1
    rw [h1, one_smul]

theorem closedBallEqnCondition : ArithmeticHyperbolicCondition_32 := by
  intro hclosedInProof_3 valueInProof_6 psumInProof_3 N n C X hX hXC
  obtain ⟨R, hR, hRT⟩ := matrixEqV_4 valueInProof_6 C hX hXC
  obtain ⟨a, ha, ha1Impl⟩ := valueInProof_6 (Fin N) X hX fun z hz => (hXC z hz).1
  have hNormLeT : ∀ z ∈ closedBall (0 : ℂ) 1, C.EqnCondition (X z) (X z) := by
    intro z hz
    obtain ⟨V, hV⟩ := ((hclosedInProof_3 N n C).2.2 (X z) (hXC z hz)).2.1
    simpa using hV.2.1 0
  set P : ℂ → Fin N → Fin N → ℂ := fun z k l => R z k l - X z k * ∑ j, a z j * R z j l with hPdef
  have hPv : ∀ z V, Matrix.of (P z) *ᵥ V = Matrix.of (R z) *ᵥ V - (a z ⬝ᵥ (Matrix.of (R z) *ᵥ V)) • X z := by
    intro z V
    ext k
    simp only [hPdef, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (f := fun x y => _)]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hPdimT : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ V, C.EqnCondition (X z) (Matrix.of (P z) *ᵥ V) := fun z hz V => by
    rw [hPv]; exact eqnCondition_5 C ((hRT z hz).1 V) (dotProductSmulSmulZero C _ (hNormLeT z hz))
  have hAsIdealIffValuation : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ V, a z ⬝ᵥ (Matrix.of (P z) *ᵥ V) = 0 := fun z hz V => by
    rw [hPv, dotProduct_sub, dotProduct_smul, ha1Impl z hz, smul_eq_mul, mul_one, sub_self]
  have hdimLe_2 : ∀ z ∈ closedBall (0 : ℂ) 1, Matrix.of (P z) *ᵥ X z = 0 := fun z hz => by
    rw [hPv, (hRT z hz).2 _ (hNormLeT z hz), ha1Impl z hz, one_smul, sub_self]
  have logHeightInProof_11 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ V,
      Matrix.of (P z) *ᵥ (Matrix.of (P z) *ᵥ V) = Matrix.of (P z) *ᵥ V := fun z hz V => by
    rw [hPv (z := z) (V := Matrix.of (P z) *ᵥ V), (hRT z hz).2 _ (hPdimT z hz V), hAsIdealIffValuation z hz V, zero_smul, sub_zero]
  have hSubGtIdentity : ContinuousOnClosedBallCondition P := continuousOnPiDifferentiableOnPi fun k => continuousOnPiDifferentiableOnPi fun l => subGt_7 (continuousApplyCompContinuousOnGt (continuousApplyCompContinuousOnGt hR k) l)
    (mulGt_12 (continuousApplyCompContinuousOnGt hX k) (sumGt_12 _ fun j _ => mulGt_12 (continuousApplyCompContinuousOnGt ha j)
      (continuousApplyCompContinuousOnGt (continuousApplyCompContinuousOnGt hR j) l)))
  obtain ⟨U, W, hU, hW, hUW⟩ := psumInProof_3 N P hSubGtIdentity fun z hz =>
    aEqB_40 fun V => by rw [← Matrix.mulVec_mulVec, logHeightInProof_11 z hz]
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  obtain ⟨V, hV⟩ := ((hclosedInProof_3 N n C).2.2 (X 0) (hXC 0 h0)).2.1
  obtain ⟨ℓ, hℓ⟩ := spaceIdentity_2 _ hV.2.2
  set f : Fin n → Space N := fun j => Matrix.of (P 0) *ᵥ V j with hfdefImpl
  have hPf : ∀ j, Matrix.of (P 0) *ᵥ f j = f j := fun j => logHeightInProof_11 0 h0 (V j)
  have hSupportEqSubset_2 : ∀ j k, ℓ j.succ ⬝ᵥ f k = if j = k then 1 else 0 := by
    intro j k
    have hVLeK : C.EqnCondition (X 0) (V k) := by simpa using hV.2.1 k.succ
    have e1 := hℓ j.succ k.succ
    have e0 := hℓ j.succ 0
    simp only [Fin.cons_succ, Fin.cons_zero, Fin.succ_inj, Fin.succ_ne_zero, ite_false] at e1 e0
    rw [hfdefImpl]
    simp only
    rw [hPv, (hRT 0 h0).2 _ hVLeK, dotProduct_sub, dotProduct_smul, e0, e1, smul_zero, sub_zero]
  set B : ℂ → Fin n → Space N := fun z j => Matrix.of (U z) *ᵥ f j with hBdefImpl
  set L : ℂ → Fin (n + 1) → Space N := fun z =>
    Fin.cons (a z ᵥ* Matrix.of (R z)) fun j => ℓ j.succ ᵥ* (Matrix.of (W z) * Matrix.of (P z)) with hLdef
  have castInProof_95 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ j, B z j = Matrix.of (P z) *ᵥ B z j := fun z hz j => by
    simp only [hBdefImpl]
    calc Matrix.of (U z) *ᵥ f j = Matrix.of (U z) *ᵥ (Matrix.of (P 0) *ᵥ f j) := by rw [hPf]
      _ = (Matrix.of (P z) * Matrix.of (U z)) *ᵥ f j := by rw [Matrix.mulVec_mulVec, (hUW z hz).2]
      _ = Matrix.of (P z) *ᵥ (Matrix.of (U z) *ᵥ f j) := by rw [← Matrix.mulVec_mulVec]
  have hClosedBallCons : ∀ z ∈ closedBall (0 : ℂ) 1, C.OrthonormalCondition (X z) (Fin.cons (X z) (B z)) ∧
      ∀ a b, L z a ⬝ᵥ (Fin.cons (X z) (B z) : Fin (n + 1) → Space N) b = if a = b then 1 else 0 := by
    intro z hz
    have hMulLeT_2 : ∀ j, C.EqnCondition (X z) (B z j) := fun j => by rw [castInProof_95 z hz j]; exact hPdimT z hz _
    have hSpanGtWithLp : ∀ a b, L z a ⬝ᵥ (Fin.cons (X z) (B z) : Fin (n + 1) → Space N) b = if a = b then 1 else 0 := by
      intro b c
      refine Fin.cases ?_ (fun j => ?_) b <;> refine Fin.cases ?_ (fun k => ?_) c
      · simp only [hLdef, Fin.cons_zero, ite_true]
        rw [← Matrix.dotProduct_mulVec, (hRT z hz).2 _ (hNormLeT z hz), ha1Impl z hz]
      · simp only [hLdef, Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero k).symm, ite_false]
        rw [← Matrix.dotProduct_mulVec, (hRT z hz).2 _ (hMulLeT_2 k), castInProof_95 z hz k, hAsIdealIffValuation z hz]
      · simp only [hLdef, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero j, ite_false]
        rw [← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec, hdimLe_2 z hz, Matrix.mulVec_zero, dotProduct_zero]
      · simp only [hLdef, Fin.cons_succ, Fin.succ_inj]
        rw [← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec, ← castInProof_95 z hz k, hBdefImpl]
        simp only
        rw [Matrix.mulVec_mulVec, (hUW z hz).1, Matrix.one_mulVec, hSupportEqSubset_2]
    refine ⟨⟨hXC z hz, fun b => ?_, linearIndependentInProof_2 hSpanGtWithLp⟩, hSpanGtWithLp⟩
    refine Fin.cases ?_ (fun j => ?_) b
    · simpa using hNormLeT z hz
    · simpa using hMulLeT_2 j
  have hMatrixGtIdentity : ContinuousOnClosedBallCondition B := continuousOnPiDifferentiableOnPi fun j => matrixGt_38 hU (continuousOnConstDifferentiableOnGt (f j))
  have hByIdentity_42 : ContinuousOnClosedBallCondition L := by
    refine continuousOnPiDifferentiableOnPi fun b => ?_
    refine Fin.cases ?_ (fun j => ?_) b
    · simpa [hLdef] using matrixGt_35 hR ha
    · have h := matrixGt_35 (matrixGt_36 hW hSubGtIdentity) (continuousOnConstDifferentiableOnGt (E := Space N) (ℓ j.succ))
      simp only [hLdef, Fin.cons_succ]
      exact h
  obtain ⟨T1, coefficientNormInProof⟩ := iooMembership hX
  obtain ⟨T2Impl, hT2Impl⟩ := iooMembership hMatrixGtIdentity
  obtain ⟨SpanBoundArithmeticActionCondition, coefficientNormMvPolynomial⟩ := iooMembership hByIdentity_42
  refine ⟨max (max T1 T2Impl) SpanBoundArithmeticActionCondition, fun r hr => ⟨fun z => B (r * z), fun z => L (r * z), ?_, ?_, ?_, ?_⟩⟩
  · intro z hz
    have hDistLeE : ((r : ℂ) * z) ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
      have h1 := mem_closedBall_zero_iff.mp hz
      nlinarith [norm_nonneg z, hr.1, hr.2]
    exact hClosedBallCons _ hDistLeE
  · exact arithmeticHyperbolic_2 (coefficientNormInProof r hr) (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact arithmeticHyperbolic_2 (hT2Impl r hr) (le_trans (le_max_right _ _) (le_max_left _ _))
  · exact arithmeticHyperbolic_2 (coefficientNormMvPolynomial r hr) (le_max_right _ _)

end Arithmetic.Hyperbolic
