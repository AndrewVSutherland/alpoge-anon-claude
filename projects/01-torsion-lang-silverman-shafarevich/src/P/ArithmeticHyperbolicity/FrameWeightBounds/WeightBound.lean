import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.FrameWeightBounds.Frame
import P.ArithmeticHyperbolicity.FrameWeightBounds.ExpBound
import P.ArithmeticHyperbolicity.FrameWeightBounds.ContDiffOnGt

noncomputable section

open Metric

namespace Arithmetic.Hyperbolic.BddAboveImageConjTransposeTheory

open ConjTransposeContDiffTheory StarEvalTheory

variable {N n R : ℕ}

private theorem detIdentityEqStar (v : Space n) : detIdentity v = (star v ⬝ᵥ v).re := by
  simp only [detIdentity, dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

private theorem starEqDetIdentity_2 (v : Space N) : star v ⬝ᵥ v = (detIdentity v : ℂ) := by
  simp only [detIdentity, dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

private theorem arithmeticPos_2 {y : Space N} (hy : y ≠ 0) : 0 < detIdentity y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact Finset.sum_pos' (fun _ _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hi) 2⟩

private theorem detIdentityEqDistBound (M : Matrix (Fin n) (Fin n) ℂ) (w : Space n) :
    detIdentity (M.mulVec w) = distBound_4 (M.conjTranspose * M) w := by
  rw [detIdentityEqStar, distBound_4, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (star w) M.conjTranspose,
    ← Matrix.star_mulVec]

private theorem distBoundIdentity_3 (s : Matrix (Fin R) (Fin n) ℂ) (c : Matrix (Fin R) (Fin R) ℂ)
    (w : Space n) : distBound_4 (s.conjTranspose * c * s) w = distBound_4 c (s.mulVec w) := by
  simp only [distBound_4]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (star w) s.conjTranspose,
    ← Matrix.star_mulVec]

private theorem starIdentity_28 (y V : Space N) (l : Fin N) :
    spaceInProof_3 y l ⬝ᵥ V = V l - y l * ((star y ⬝ᵥ V) / (detIdentity y : ℂ)) := by
  simp only [spaceInProof_3, dotProduct, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.star_apply, Finset.mul_sum, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem valueEqZero_721 {y : Space N} (hy : y ≠ 0) (l : Fin N) : spaceInProof_3 y l ⬝ᵥ y = 0 := by
  have hm : (detIdentity y : ℂ) ≠ 0 := by exact_mod_cast (arithmeticPos_2 hy).ne'
  rw [starIdentity_28, starEqDetIdentity_2, div_self hm, mul_one, sub_self]

private theorem detIdentityIdentity_16 {y : Space N} (hy : y ≠ 0) (V : Space N) :
    measurableEqCons y V = (∑ l, ‖spaceInProof_3 y l ⬝ᵥ V‖ ^ 2) / detIdentity y := by
  have hm := arithmeticPos_2 hy
  have hmcImpl : (detIdentity y : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have key : ((∑ l, ‖spaceInProof_3 y l ⬝ᵥ V‖ ^ 2 : ℝ) : ℂ) =
      (detIdentity V : ℂ) - (‖star y ⬝ᵥ V‖ ^ 2 : ℝ) / (detIdentity y : ℂ) := by
    rw [← starEqDetIdentity_2 V]
    push_cast
    simp_rw [starIdentity_28, ← Complex.conj_mul', map_sub, map_mul, map_div₀, Complex.conj_ofReal]
    set p := star y ⬝ᵥ V
    have hp : ∑ l, starRingEnd ℂ (y l) * V l = p := rfl
    have hp' : ∑ l, starRingEnd ℂ (V l) * y l = starRingEnd ℂ p := by
      simp [p, dotProduct, map_sum, mul_comm]
    have hy2 : ∑ l, starRingEnd ℂ (y l) * y l = (detIdentity y : ℂ) := starEqDetIdentity_2 y
    have e1 : ∀ l, (starRingEnd ℂ (V l) - starRingEnd ℂ (y l) * (starRingEnd ℂ p / (detIdentity y : ℂ))) *
        (V l - y l * (p / (detIdentity y : ℂ))) = starRingEnd ℂ (V l) * V l
          - (starRingEnd ℂ p / (detIdentity y : ℂ)) * (starRingEnd ℂ (y l) * V l)
          - (p / (detIdentity y : ℂ)) * (starRingEnd ℂ (V l) * y l)
          + (starRingEnd ℂ p / (detIdentity y : ℂ)) * (p / (detIdentity y : ℂ)) * (starRingEnd ℂ (y l) * y l) := fun l => by ring
    simp_rw [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp, hp', hy2]
    have hsvImpl : ∑ l, starRingEnd ℂ (V l) * V l = star V ⬝ᵥ V := rfl
    rw [hsvImpl]
    field_simp
    ring
  have keyImpl : (∑ l, ‖spaceInProof_3 y l ⬝ᵥ V‖ ^ 2 : ℝ) = detIdentity V - ‖star y ⬝ᵥ V‖ ^ 2 / detIdentity y := by
    exact_mod_cast key
  rw [keyImpl, measurableEqCons]
  field_simp

private theorem xEqTrace_2 (hclosedInProof_3 : ConeIsCompactCondition) {C : Cone N n} {X : ℂ → Space N} {B : ℂ → Fin n → Space N}
    {L : ℂ → Fin (n + 1) → Space N} (hX : C.KaehlerDifferentialCondition_2 X B L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    {V : Space N} (hV : C.EqnCondition (X z) V) :
    V = ∑ a, (L z a ⬝ᵥ V) • (Fin.cons (X z) (B z) : Fin (n + 1) → Space N) a := by
  obtain ⟨hF, hSpanGtWithLp⟩ := hX z hz
  have hspanImpl := ((hclosedInProof_3 N n C).2.2 (X z) hF.1).2.2.1 _ hF V hV
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hspanImpl
  have hL : ∀ a, L z a ⬝ᵥ V = μ a := by
    intro a
    rw [← hμ, dotProduct_sum]
    simp_rw [dotProduct_smul, hSpanGtWithLp, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  simp_rw [hL]
  exact hμ.symm

private theorem mvPolynomialEqMulVec (hclosedInProof_3 : ConeIsCompactCondition) {C : Cone N n}
    {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ}
    (hσ : ∀ y ∈ C.pts, ∀ i, C.EqnCondition y fun l => MvPolynomial.eval y (σ i l))
    {X : ℂ → Space N} {B : ℂ → Fin n → Space N} {L : ℂ → Fin (n + 1) → Space N} (hX : C.KaehlerDifferentialCondition_2 X B L)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) {ξ : Space N} (hξ : ξ ⬝ᵥ X z = 0) :
    (fun i => ξ ⬝ᵥ fun l => MvPolynomial.eval (X z) (σ i l)) =
      (imLmEqReLm σ L X z).mulVec fun a => ξ ⬝ᵥ B z a := by
  funext i
  show _ = ∑ a, imLmEqReLm σ L X z i a * (ξ ⬝ᵥ B z a)
  conv_lhs => rw [xEqTrace_2 hclosedInProof_3 hX hz (hσ _ (hX z hz).1.1 i)]
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, imLmEqReLm, Matrix.of_apply]
  rw [dotProduct_add, dotProduct_smul, hξ, smul_zero, zero_add, dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul]

private theorem matrixIdentity_968 (U : ℂ → Fin n → Fin n → ℂ) (B : ℂ → Fin n → Space N) (z : ℂ) (ξ : Space N) :
    (fun j => ξ ⬝ᵥ frameInProof_18 U B z j) = (Matrix.of (U z)).mulVec fun a => ξ ⬝ᵥ B z a := by
  funext j
  show _ = ∑ a, U z j a * (ξ ⬝ᵥ B z a)
  simp only [frameInProof_18, dotProduct_sum, dotProduct_smul, smul_eq_mul]

private theorem sumEqDetIdentity {X : ℂ → Space N} {z : ℂ} (hClosedBallMembership : X z ≠ 0) (U : ℂ → Fin n → Fin n → ℂ)
    (B : ℂ → Fin n → Space N) :
    ∑ j, measurableEqCons (X z) (frameInProof_18 U B z j) =
      (∑ l, detIdentity ((Matrix.of (U z)).mulVec fun a => spaceInProof_3 (X z) l ⬝ᵥ B z a)) / detIdentity (X z) := by
  simp_rw [detIdentityIdentity_16 hClosedBallMembership, ← Finset.sum_div]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← matrixIdentity_968]
  rfl

private theorem distBoundIdentity_16 (hclosedInProof_3 : ConeIsCompactCondition) {C : Cone N n} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ}
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ)
    (hσ : ∀ y ∈ C.pts, ∀ i, C.EqnCondition y fun l => MvPolynomial.eval y (σ i l))
    {X : ℂ → Space N} {B : ℂ → Fin n → Space N} {L : ℂ → Fin (n + 1) → Space N} (hX : C.KaehlerDifferentialCondition_2 X B L)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) (l : Fin N) :
    distBound_4 (Matrix.of (valueConjTranspose σ c L X z)) (fun a => spaceInProof_3 (X z) l ⬝ᵥ B z a) =
      distBound_4 (matrixInProof_115 c (X z)) fun i => spaceInProof_3 (X z) l ⬝ᵥ fun k => MvPolynomial.eval (X z) (σ i k) := by
  rw [mvPolynomialEqMulVec hclosedInProof_3 hσ hX hz (valueEqZero_721 (hX z hz).1.1.1 l)]
  exact distBoundIdentity_3 _ _ _

theorem detIdentityLeField {C : Cone N n}
    {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ)
    (hσ : ∀ y ∈ C.pts, ∀ i, C.EqnCondition y fun l => MvPolynomial.eval y (σ i l))
    (hclosedInProof_3 : ConeIsCompactCondition) {X : ℂ → Space N} {B : ℂ → Fin n → Space N} {L : ℂ → Fin (n + 1) → Space N}
    (hX : C.KaehlerDifferentialCondition_2 X B L) {U : ℂ → Fin n → Fin n → ℂ} {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) {β : ℕ}
    (hle : ∀ w, detIdentity (X z) ^ β * distBound_4 (Matrix.of (valueConjTranspose σ c L X z)) w ≤
      detIdentity ((Matrix.of (U z)).mulVec w)) :
    detIdentity (X z) ^ β * expBound σ c (X z) ≤ ∑ j, measurableEqCons (X z) (frameInProof_18 U B z j) := by
  have hClosedBallMembership := (hX z hz).1.1.1
  rw [sumEqDetIdentity hClosedBallMembership, expBound, mul_div_assoc', Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun l _ => ?_) (arithmeticPos_2 hClosedBallMembership).le
  rw [← distBoundIdentity_16 hclosedInProof_3 c hσ hX hz l]
  exact hle _

theorem fieldEqExpBound {C : Cone N n}
    {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ)
    (hσ : ∀ y ∈ C.pts, ∀ i, C.EqnCondition y fun l => MvPolynomial.eval y (σ i l))
    (hclosedInProof_3 : ConeIsCompactCondition) {X : ℂ → Space N} {B : ℂ → Fin n → Space N} {L : ℂ → Fin (n + 1) → Space N}
    (hX : C.KaehlerDifferentialCondition_2 X B L) {U : ℂ → Fin n → Fin n → ℂ} {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (hSphereMembership_3 : (Matrix.of (U z)).conjTranspose * Matrix.of (U z) = Matrix.of (valueConjTranspose σ c L X z)) :
    ∑ j, measurableEqCons (X z) (frameInProof_18 U B z j) = expBound σ c (X z) := by
  rw [sumEqDetIdentity (hX z hz).1.1.1, expBound]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [detIdentityEqDistBound, hSphereMembership_3, distBoundIdentity_16 hclosedInProof_3 c hσ hX hz l]

private theorem continuousAtExpBound (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {y : Space N} (hy : y ≠ 0) :
    ContinuousAt (expBound σ c) y := by
  have hm : detIdentity y ≠ 0 := (arithmeticPos_2 hy).ne'
  have hContDiffEqContDiffId : Continuous fun y : Space N => detIdentity y := by unfold detIdentity; fun_prop
  have hcert : ∀ i j, ContinuousAt (fun y : Space N => matrixInProof_115 c y i j) y := by
    intro i j
    have h := ((ContDiffOnPiStarNeZeroTheory.contDiffOnGt c).continuousOn.continuousAt
      (isOpen_compl_singleton.mem_nhds hy))
    exact (continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp h)
  have logHeightLeFinrank : ∀ i k, Continuous fun y : Space N => MvPolynomial.eval y (σ i k) :=
    fun i k => MvPolynomial.continuous_eval _
  have mulLeAdd : ∀ l k, ContinuousAt (fun y : Space N => spaceInProof_3 y l k) y := by
    intro l k
    unfold spaceInProof_3
    have : ContinuousAt (fun y : Space N => ((detIdentity y : ℝ) : ℂ)) y :=
      (Complex.continuous_ofReal.comp hContDiffEqContDiffId).continuousAt
    refine continuousAt_const.sub (ContinuousAt.div (by fun_prop) this (by exact_mod_cast hm))
  unfold expBound distBound_4
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  refine ContinuousAt.div ?_ hContDiffEqContDiffId.continuousAt hm
  fun_prop (disch := assumption)

theorem weightBound (hclosedInProof_3 : ConeIsCompactCondition) (C : Cone N n) (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) :
    ∃ A, ∀ y ∈ C.pts, detIdentity y = 1 → expBound σ c y ≤ A := by
  obtain ⟨A, hA⟩ := ((hclosedInProof_3 N n C).1.bddAbove_image (f := expBound σ c)
    fun y hy => (continuousAtExpBound σ c hy.1.1).continuousWithinAt)
  exact ⟨A, fun y hy h1 => hA ⟨y, ⟨hy, h1⟩, rfl⟩⟩

end Arithmetic.Hyperbolic.BddAboveImageConjTransposeTheory
