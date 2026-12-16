import P.ArithmeticHyperbolicity.LogGeneralType.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.HyperbolicCones.IooMembership
import P.ArithmeticHyperbolicity.HyperbolicCones.Matrix
import P.ArithmeticHyperbolicity.HyperbolicCones.MatrixEqSuccAbove
import P.ArithmeticHyperbolicity.HyperbolicCones.SpaceEqZero

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex Matrix

namespace Arithmetic.Hyperbolic.Log

open Arithmetic.Hyperbolic Arithmetic.Hyperbolic.AestronglyMeasurableDerivDerivFunTheory Arithmetic.Hyperbolic.LinearIndependentLeSpanPiEqSumUnivTheory SuccSuccAboveSuccVecConsTheory RangeSubtypeSpanImageTheory

variable {N n : ℕ}

private lemma valueMemSubmodule_2 (C : Pair N n) (y : Space N) (c : Space C.R) :
    sumEqRange C.value y c ∈ Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval y (C.value i l)) :=
  (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨c, by ext l; simp [sumEqRange]⟩

private lemma mvPolynomialMemSubmodule_6 (C : Pair N n) {y : Space N} (hy : y ∈ C.pts) :
    (fun a => MvPolynomial.eval y (C.euler a)) ∈
      Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval y (C.value i l)) := by
  obtain ⟨c, -, hc⟩ := (C.fibre y hy).2.2.2.1
  rw [← hc]
  exact valueMemSubmodule_2 C y c

private lemma mvPolynomialNeZero_38 (C : Pair N n) {y : Space N} (hy : y ∈ C.pts) :
    (fun a => MvPolynomial.eval y (C.euler a)) ≠ 0 := by
  intro h0
  obtain ⟨c, hf, hc⟩ := (C.fibre y hy).2.2.2.1
  have := (C.fibre y hy).2.2.1 c (hc.trans h0)
  exact hy.1 (hf.symm.trans this)

private lemma prodGt_34 {ι : Type} (s : Finset ι) {f : ι → ℂ → ℂ} (hf : ∀ i ∈ s, ContinuousOnClosedBallCondition (f i)) :
    ContinuousOnClosedBallCondition (fun z => ∏ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOnConstDifferentiableOnGt (1 : ℂ)
  | insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact mulGt_12 (hf i (Finset.mem_insert_self i s)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma detGt_3 {m : ℕ} {M : ℂ → Matrix (Fin m) (Fin m) ℂ} (hM : ∀ i j, ContinuousOnClosedBallCondition fun z => M z i j) :
    ContinuousOnClosedBallCondition fun z => (M z).det := by
  simp only [Matrix.det_apply']
  exact sumGt_12 _ fun σ _ => mulGt_12 (continuousOnConstDifferentiableOnGt _) (prodGt_34 _ fun i _ => hM _ _)

private lemma finrankEqAdd_5 (C : Pair N n) {y : Space N} (hy : y ∈ C.pts) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval y (C.value i l))) = n + 1 := by
  have h := (C.fibre y hy).2.1
  rw [Matrix.rank_eq_finrank_span_row] at h
  exact h

private lemma valueEqMvPolynomial (C : Pair N n) (y : Space N) (c : Space C.R) :
    sumEqRange C.value y c = ∑ i, c i • fun l => MvPolynomial.eval y (C.value i l) := by
  ext l; simp [sumEqRange]

private lemma closedBallEqW (valueInProof_6 : ClosedBallCondition) (C : Pair N n) {X : ℂ → Space N} (hX : ContinuousOnClosedBallCondition X)
    (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.pts) :
    ∃ S : ℂ → Fin C.R → Fin C.P → ℂ, ContinuousOnClosedBallCondition S ∧ ∀ z ∈ closedBall (0 : ℂ) 1,
      ∀ w ∈ Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval (X z) (C.value i l)),
        sumEqRange C.value (X z) (Matrix.of (S z) *ᵥ w) = w := by
  classical
  set V : ℂ → Fin C.R → Space C.P := fun z i l => MvPolynomial.eval (X z) (C.value i l) with hVdef
  have hTendstoIdentity : ∀ i l, ContinuousOnClosedBallCondition fun z => V z i l := fun i l => mvPolynomialGt_7 hX _
  set valuationLePow : (Fin (n + 1) → Fin C.R) × (Fin (n + 1) → Fin C.P) → ℂ → Fin (n + 1) → Space C.P → ℂ :=
    fun p z a w => (matrixInProof_350 (fun a' => V z (p.1 (a.succAbove a'))) p.2 w).det with hbdImpl
  have hByIdentity_161 : ∀ p a w, ContinuousOnClosedBallCondition fun z => valuationLePow p z a w := by
    intro p a w
    refine detGt_3 fun i j => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [matrixInProof_350] using continuousOnConstDifferentiableOnGt (w (p.2 j))
    · simpa [matrixInProof_350] using hTendstoIdentity (p.1 (a.succAbove i)) (p.2 j)
  set m : ℂ → (Fin (n + 1) → Fin C.R) × (Fin (n + 1) → Fin C.P) → ℂ :=
    fun z p => (Matrix.of fun a b => V z (p.1 a) (p.2 b)).det with hm
  have hmt : ContinuousOnClosedBallCondition m := continuousOnPiDifferentiableOnPi fun p => detGt_3 fun a b => hTendstoIdentity _ _
  obtain ⟨g, hg, hg1⟩ := valueInProof_6 _ m hmt fun z hz h => by
    obtain ⟨p, hp⟩ := matrixNeZero_29 (V z) (finrankEqAdd_5 C (hXC z hz))
    exact hp (congrFun h p)
  refine ⟨fun z i k => ∑ p, g z p * ∑ a : Fin (n + 1), (if p.1 a = i then (-1 : ℂ) ^ (a : ℕ) else 0) *
    valuationLePow p z a (Pi.single k 1), ?_, ?_⟩
  · exact continuousOnPiDifferentiableOnPi fun i => continuousOnPiDifferentiableOnPi fun k => sumGt_12 _ fun p _ => mulGt_12 (continuousApplyCompContinuousOnGt hg p)
      (sumGt_12 _ fun a _ => mulGt_12 (continuousOnConstDifferentiableOnGt _) (hByIdentity_161 p a _))
  intro z hz w hw
  obtain ⟨s, hs⟩ := spaceEqW _ (finrankEqAdd_5 C (hXC z hz))
  have key : ∀ p, m z p • w = ∑ a : Fin (n + 1), ((-1) ^ (a : ℕ) * valuationLePow p z a w) • V z (p.1 a) := fun p =>
    matrixEqSuccAbove (fun a => V z (p.1 a)) p.2 s w
      (fun a => hs ▸ Submodule.subset_span ⟨p.1 a, rfl⟩) (hs ▸ hw)
  have hlinImpl : ∀ p a, valuationLePow p z a w = ∑ k, w k * valuationLePow p z a (Pi.single k 1) := fun p a => by
    simp only [hbdImpl]
    rw [matrixIdentity_492]
    rfl
  have hS : sumEqRange C.value (X z) (Matrix.of (fun i k => ∑ p, g z p * ∑ a : Fin (n + 1),
      (if p.1 a = i then (-1 : ℂ) ^ (a : ℕ) else 0) * valuationLePow p z a (Pi.single k 1)) *ᵥ w) =
      ∑ p, g z p • ∑ a : Fin (n + 1), ((-1) ^ (a : ℕ) * valuationLePow p z a w) • V z (p.1 a) := by
    rw [valueEqMvPolynomial]
    ext l
    simp only [hlinImpl, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum, ite_mul, zero_mul, mul_ite, mul_zero]
    conv_lhs => rw [Finset.sum_comm]; arg 2; ext k; rw [Finset.sum_comm]; arg 2; ext p; rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [hVdef]
    ring
  rw [hS]
  simp_rw [← key, smul_smul, ← Finset.sum_smul]
  have := hg1 z hz
  simp only [dotProduct] at this
  rw [this, one_smul]

private lemma linearIndependentInProof_2 {m P : ℕ} {F L : Fin m → Space P}
    (h : ∀ a b, L a ⬝ᵥ F b = if a = b then 1 else 0) : LinearIndependent ℂ F := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have := congrArg (fun v => L i ⬝ᵥ v) hg
  simpa [dotProduct_sum, dotProduct_smul, h] using this

private lemma aEqB_40 {P : ℕ} {A B : Matrix (Fin P) (Fin P) ℂ} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun v => by simpa using h v)

private lemma matrixGt_38 {m k : ℕ} {M : ℂ → Fin m → Fin k → ℂ} {v : ℂ → Space k} (hM : ContinuousOnClosedBallCondition M)
    (hvImpl : ContinuousOnClosedBallCondition v) : ContinuousOnClosedBallCondition (fun z => Matrix.of (M z) *ᵥ v z) := by
  refine continuousOnPiDifferentiableOnPi fun i => ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  exact sumGt_12 _ fun l _ => mulGt_12 (continuousApplyCompContinuousOnGt (continuousApplyCompContinuousOnGt hM i) l) (continuousApplyCompContinuousOnGt hvImpl l)

private lemma matrixGt_35 {m k : ℕ} {M : ℂ → Fin m → Fin k → ℂ} {v : ℂ → Space m} (hM : ContinuousOnClosedBallCondition M)
    (hvImpl : ContinuousOnClosedBallCondition v) : ContinuousOnClosedBallCondition (fun z => v z ᵥ* Matrix.of (M z)) := by
  refine continuousOnPiDifferentiableOnPi fun i => ?_
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply]
  exact sumGt_12 _ fun l _ => mulGt_12 (continuousApplyCompContinuousOnGt hvImpl l) (continuousApplyCompContinuousOnGt (continuousApplyCompContinuousOnGt hM l) i)

private lemma matrixGt_36 {P : ℕ} {M M' : ℂ → Fin P → Fin P → ℂ} (hM : ContinuousOnClosedBallCondition M) (hM' : ContinuousOnClosedBallCondition M') :
    ContinuousOnClosedBallCondition (fun z k l => (Matrix.of (M z) * Matrix.of (M' z)) k l) := by
  refine continuousOnPiDifferentiableOnPi fun k => continuousOnPiDifferentiableOnPi fun l => ?_
  simp only [Matrix.mul_apply, Matrix.of_apply]
  exact sumGt_12 _ fun j _ => mulGt_12 (continuousApplyCompContinuousOnGt (continuousApplyCompContinuousOnGt hM k) j) (continuousApplyCompContinuousOnGt (continuousApplyCompContinuousOnGt hM' j) l)

theorem submoduleSpace : ArithmeticHyperbolicCondition_26 := by
  intro valueInProof_6 psumInProof_3 N n C X hX hXC
  set leSuccExacts : ℂ → Submodule ℂ (Space C.P) := fun z =>
    Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval (X z) (C.value i l)) with hWdef
  obtain ⟨S, hS, hSW⟩ := closedBallEqW valueInProof_6 C hX hXC
  set e : ℂ → Space C.P := fun z l => MvPolynomial.eval (X z) (C.euler l) with hedef
  have he : ContinuousOnClosedBallCondition e := continuousOnPiDifferentiableOnPi fun l => mvPolynomialGt_7 hX _
  have heW : ∀ z ∈ closedBall (0 : ℂ) 1, e z ∈ leSuccExacts z := fun z hz => mvPolynomialMemSubmodule_6 C (hXC z hz)
  obtain ⟨a, ha, ha1Impl⟩ := valueInProof_6 (Fin C.P) e he fun z hz => mvPolynomialNeZero_38 C (hXC z hz)
  set R : ℂ → Fin C.P → Fin C.P → ℂ := fun z l k => ∑ i, MvPolynomial.eval (X z) (C.value i l) * S z i k
    with hSubmoduleConditionEqMaxSubmodule
  have hValueEqZero_16 : ∀ z w, Matrix.of (R z) *ᵥ w = sumEqRange C.value (X z) (Matrix.of (S z) *ᵥ w) := by
    intro z w
    ext l
    simp only [hSubmoduleConditionEqMaxSubmodule, sumEqRange, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hValue : ContinuousOnClosedBallCondition R := continuousOnPiDifferentiableOnPi fun l => continuousOnPiDifferentiableOnPi fun k =>
    sumGt_12 _ fun i _ => mulGt_12 (mvPolynomialGt_7 hX _) (continuousApplyCompContinuousOnGt (continuousApplyCompContinuousOnGt hS i) k)
  have hRT : ∀ z ∈ closedBall (0 : ℂ) 1, (∀ w, Matrix.of (R z) *ᵥ w ∈ leSuccExacts z) ∧
      ∀ w ∈ leSuccExacts z, Matrix.of (R z) *ᵥ w = w := fun z hz =>
    ⟨fun w => by rw [hValueEqZero_16]; exact valueMemSubmodule_2 C _ _, fun w hw => by rw [hValueEqZero_16]; exact hSW z hz w hw⟩
  set P : ℂ → Fin C.P → Fin C.P → ℂ := fun z k l => R z k l - e z k * ∑ j, a z j * R z j l with hPdef
  have hPv : ∀ z w, Matrix.of (P z) *ᵥ w = Matrix.of (R z) *ᵥ w - (a z ⬝ᵥ (Matrix.of (R z) *ᵥ w)) • e z := by
    intro z w
    ext k
    simp only [hPdef, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (f := fun x y => _)]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hPdimT : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w, Matrix.of (P z) *ᵥ w ∈ leSuccExacts z := fun z hz w => by
    rw [hPv]; exact Submodule.sub_mem _ ((hRT z hz).1 w) (Submodule.smul_mem _ _ (heW z hz))
  have hAsIdealIffValuation : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w, a z ⬝ᵥ (Matrix.of (P z) *ᵥ w) = 0 := fun z hz w => by
    rw [hPv, dotProduct_sub, dotProduct_smul, ha1Impl z hz, smul_eq_mul, mul_one, sub_self]
  have hPe : ∀ z ∈ closedBall (0 : ℂ) 1, Matrix.of (P z) *ᵥ e z = 0 := fun z hz => by
    rw [hPv, (hRT z hz).2 _ (heW z hz), ha1Impl z hz, one_smul, sub_self]
  have logHeightInProof_11 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w,
      Matrix.of (P z) *ᵥ (Matrix.of (P z) *ᵥ w) = Matrix.of (P z) *ᵥ w := fun z hz w => by
    rw [hPv (z := z) (w := Matrix.of (P z) *ᵥ w), (hRT z hz).2 _ (hPdimT z hz w), hAsIdealIffValuation z hz w, zero_smul, sub_zero]
  have hSubGtIdentity : ContinuousOnClosedBallCondition P := continuousOnPiDifferentiableOnPi fun k => continuousOnPiDifferentiableOnPi fun l => subGt_7 (continuousApplyCompContinuousOnGt (continuousApplyCompContinuousOnGt hValue k) l)
    (mulGt_12 (continuousApplyCompContinuousOnGt he k) (sumGt_12 _ fun j _ => mulGt_12 (continuousApplyCompContinuousOnGt ha j)
      (continuousApplyCompContinuousOnGt (continuousApplyCompContinuousOnGt hValue j) l)))
  obtain ⟨U, W, hU, hW, hUW⟩ := psumInProof_3 C.P P hSubGtIdentity fun z hz =>
    aEqB_40 fun w => by rw [← Matrix.mulVec_mulVec, logHeightInProof_11 z hz]
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  obtain ⟨f, hLinearIndependentIdentity_4, hfW⟩ := spaceEqZero (leSuccExacts 0) (finrankEqAdd_5 C (hXC 0 h0)) (a 0) (e 0)
    (heW 0 h0) (ha1Impl 0 h0)
  obtain ⟨ℓ, hℓ⟩ := spaceIdentity_2 f hLinearIndependentIdentity_4
  have hPf : ∀ j, Matrix.of (P 0) *ᵥ f j = f j := fun j => by
    rw [hPv, (hRT 0 h0).2 _ (hfW j).1, (hfW j).2, zero_smul, sub_zero]
  set B : ℂ → Fin n → Space C.P := fun z j => Matrix.of (U z) *ᵥ f j with hBdefImpl
  set L : ℂ → Fin (n + 1) → Space C.P := fun z =>
    Fin.cons (a z ᵥ* Matrix.of (R z)) fun j => ℓ j ᵥ* (Matrix.of (W z) * Matrix.of (P z)) with hLdef
  set c : ℂ → Fin n → Space C.R := fun z j => Matrix.of (S z) *ᵥ B z j with hCEqAdd
  have castInProof_95 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ j, B z j = Matrix.of (P z) *ᵥ B z j := fun z hz j => by
    simp only [hBdefImpl]
    calc Matrix.of (U z) *ᵥ f j = Matrix.of (U z) *ᵥ (Matrix.of (P 0) *ᵥ f j) := by rw [hPf]
      _ = (Matrix.of (P z) * Matrix.of (U z)) *ᵥ f j := by rw [Matrix.mulVec_mulVec, (hUW z hz).2]
      _ = Matrix.of (P z) *ᵥ (Matrix.of (U z) *ᵥ f j) := by rw [← Matrix.mulVec_mulVec]
  have hBMemW : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ j, B z j ∈ leSuccExacts z := fun z hz j => by
    rw [castInProof_95 z hz j]; exact hPdimT z hz _
  have hValuationSubringIdentity : ∀ z ∈ closedBall (0 : ℂ) 1, C.finrankEqLogHeight (X z) (c z) = Fin.cons (e z) (B z) := by
    intro z hz
    refine funext fun b => Fin.cases ?_ (fun j => ?_) b
    · rfl
    · simp only [Pair.finrankEqLogHeight, Fin.cons_succ, hCEqAdd]
      rw [hSW z hz _ (hBMemW z hz j)]
  have hSpanGtWithLp : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ b d,
      L z b ⬝ᵥ C.finrankEqLogHeight (X z) (c z) d = if b = d then 1 else 0 := by
    intro z hz b d
    rw [hValuationSubringIdentity z hz]
    refine Fin.cases ?_ (fun j => ?_) b <;> refine Fin.cases ?_ (fun k => ?_) d
    · simp only [hLdef, Fin.cons_zero, ite_true]
      rw [← Matrix.dotProduct_mulVec, (hRT z hz).2 _ (heW z hz), ha1Impl z hz]
    · simp only [hLdef, Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero k).symm, ite_false]
      rw [← Matrix.dotProduct_mulVec, (hRT z hz).2 _ (hBMemW z hz k), castInProof_95 z hz k, hAsIdealIffValuation z hz]
    · simp only [hLdef, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero j, ite_false]
      rw [← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec, hPe z hz, Matrix.mulVec_zero, dotProduct_zero]
    · simp only [hLdef, Fin.cons_succ, Fin.succ_inj]
      rw [← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec, ← castInProof_95 z hz k, hBdefImpl]
      simp only
      rw [Matrix.mulVec_mulVec, (hUW z hz).1, Matrix.one_mulVec, hℓ]
  have hMatrixGtIdentity : ContinuousOnClosedBallCondition B := continuousOnPiDifferentiableOnPi fun j => matrixGt_38 hU (continuousOnConstDifferentiableOnGt (f j))
  have hMatrixGtIdentity_3 : ContinuousOnClosedBallCondition c := continuousOnPiDifferentiableOnPi fun j => matrixGt_38 hS (continuousApplyCompContinuousOnGt hMatrixGtIdentity j)
  have hByIdentity_42 : ContinuousOnClosedBallCondition L := by
    refine continuousOnPiDifferentiableOnPi fun b => ?_
    refine Fin.cases ?_ (fun j => ?_) b
    · simpa [hLdef] using matrixGt_35 hValue ha
    · have h := matrixGt_35 (matrixGt_36 hW hSubGtIdentity) (continuousOnConstDifferentiableOnGt (E := Space C.P) (ℓ j))
      simp only [hLdef, Fin.cons_succ]
      exact h
  obtain ⟨T1, coefficientNormInProof⟩ := iooMembership hX
  obtain ⟨T2Impl, hT2Impl⟩ := iooMembership hMatrixGtIdentity_3
  obtain ⟨SpanBoundArithmeticActionCondition, coefficientNormMvPolynomial⟩ := iooMembership hByIdentity_42
  refine ⟨max (max T1 T2Impl) SpanBoundArithmeticActionCondition, fun r hr => ⟨fun z => c (r * z), fun z => L (r * z), ?_, ?_, ?_, ?_⟩⟩
  · intro z hz
    have hDistLeE : ((r : ℂ) * z) ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
      have h1 := mem_closedBall_zero_iff.mp hz
      nlinarith [norm_nonneg z, hr.1, hr.2]
    exact ⟨hXC _ hDistLeE, hSpanGtWithLp _ hDistLeE⟩
  · exact arithmeticHyperbolic_2 (coefficientNormInProof r hr) (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact arithmeticHyperbolic_2 (hT2Impl r hr) (le_trans (le_max_right _ _) (le_max_left _ _))
  · exact arithmeticHyperbolic_2 (coefficientNormMvPolynomial r hr) (le_max_right _ _)

end Arithmetic.Hyperbolic.Log
