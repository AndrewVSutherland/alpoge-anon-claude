import P.ArithmeticHyperbolicity.HyperbolicCones.Regular

noncomputable section

open Metric Set Filter Topology Complex

namespace Arithmetic.Hyperbolic.StepProofs.PtsConditionCondition.StarApplyMatrixDetTheory

variable {N n : ℕ}

lemma normIdentity_3 (c : ℂ) (y : Space N) : detIdentity (c • y) = ‖c‖ ^ 2 * detIdentity y := by
  simp only [detIdentity, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

lemma arithmeticPos_2 {y : Space N} (hy : y ≠ 0) : 0 < detIdentity y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr hi) 2⟩

lemma consSpace_2 (c : ℂ) (y : Space N) (V : Fin n → Space N) :
    (Fin.cons (c • y) (c • V) : Fin (n + 1) → Space N) = c • (Fin.cons y V : Fin (n + 1) → Space N) := by
  funext a
  refine Fin.cases ?_ (fun j => ?_) a <;> simp

lemma normIdentity_17 (hG : DepLamAllDepData) {k : ℕ} (c : ℂ) (B : Fin k → Space N) :
    cardEqT (c • B) = ‖c‖ ^ (2 * k) * cardEqT B := by
  have h := (hG N k).1 B |>.2.2 (c • (1 : Matrix (Fin k) (Fin k) ℂ))
  have hB : (fun a => ∑ b, (c • (1 : Matrix (Fin k) (Fin k) ℂ)) a b • B b) = c • B := by
    funext a
    simp [Matrix.smul_apply, Matrix.one_apply, ite_smul, Finset.sum_ite_eq]
  rw [hB] at h
  rw [h, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, norm_pow, ← pow_mul, mul_comm k 2]

lemma spaceGtDistBound_2 {k : ℕ} :
    Continuous fun p : (Fin k → Fin k → ℂ) × Space k => distBound_4 (Matrix.of p.1) p.2 := by
  simp only [distBound_4, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.star_apply]
  fun_prop

lemma continuousDetIdentity : Continuous fun v : Space N => detIdentity v := by
  unfold detIdentity
  fun_prop

lemma spaceGt {k : ℕ} : Continuous fun B : Fin k → Space N => cardEqT B := by
  unfold cardEqT
  refine Complex.continuous_re.comp (Continuous.matrix_det ?_)
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [Matrix.of_apply, dotProduct, Pi.star_apply]
  fun_prop

lemma continuousAtGt_3 {y V : Space N} (hy : y ≠ 0) :
    ContinuousAt (fun q : Space N × Space N => measurableEqCons q.1 q.2) (y, V) := by
  have h1 : Continuous fun q : Space N × Space N => detIdentity q.1 * detIdentity q.2 - ‖star q.1 ⬝ᵥ q.2‖ ^ 2 := by
    unfold detIdentity
    simp only [dotProduct, Pi.star_apply]
    fun_prop
  have h2 : Continuous fun q : Space N × Space N => detIdentity q.1 ^ 2 :=
    (continuousDetIdentity.comp continuous_fst).pow 2
  exact h1.continuousAt.div h2.continuousAt (pow_ne_zero _ (arithmeticPos_2 hy).ne')

lemma eqnCondition {C : Cone N n} {y V : Space N} (h : C.EqnCondition y V) (c : ℂ) :
    C.EqnCondition y (c • V) := by
  intro j
  rw [dotProduct_smul, h j, smul_zero]

lemma linearIndependentEqDet (hG : DepLamAllDepData) {k : ℕ} {B : Fin k → Space N}
    (hB : LinearIndependent ℂ B) (M : Matrix (Fin k) (Fin k) ℂ) (hM : M.det ≠ 0) :
    LinearIndependent ℂ (fun a => ∑ b, M a b • B b) ∧
      cardEqT (fun a => ∑ b, M a b • B b) = ‖M.det‖ ^ 2 * cardEqT B := by
  have h := (hG N k).1 B
  have hg : cardEqT (fun a => ∑ b, M a b • B b) = ‖M.det‖ ^ 2 * cardEqT B := h.2.2 M
  refine ⟨?_, hg⟩
  have h' := ((hG N k).1 fun a => ∑ b, M a b • B b).2.1
  rw [← h', hg]
  exact mul_pos (by positivity) (h.2.1.mpr hB)

end Arithmetic.Hyperbolic.StepProofs.PtsConditionCondition.StarApplyMatrixDetTheory
