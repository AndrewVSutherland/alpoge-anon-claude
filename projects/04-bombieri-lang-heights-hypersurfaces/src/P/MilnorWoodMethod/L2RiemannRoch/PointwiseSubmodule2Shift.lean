import P.MilnorWoodMethod.L2RiemannRoch.SaturationPointCount

noncomputable section

namespace Arithmetic.MilnorWood.CountImpl

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic (Space detIdentity)

namespace pointwiseSubmodule_2

lemma detIdentityNonneg {m : ℕ} (ξ : Space m) : 0 ≤ detIdentity ξ :=
  Finset.sum_nonneg fun j _ => by positivity

lemma sumBound_7 {m : ℕ} (ξ : Space m) (i : Fin m) : ‖ξ i‖ ≤ 1 + detIdentity ξ := by
  have h1 : ‖ξ i‖ ^ 2 ≤ detIdentity ξ :=
    Finset.single_le_sum (f := fun j => ‖ξ j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  nlinarith [norm_nonneg (ξ i), sq_nonneg (‖ξ i‖ - 1)]

lemma mvPolynomialLeDetIdentity_3 {m : ℕ} (Q : MvPolynomial (Fin m) ℂ) : ∃ (K : ℝ) (N : ℕ), 1 ≤ K ∧
    ∀ (ξ ζ : Space m) (d : ℝ), 0 ≤ d → d ≤ 1 → (∀ i, ‖ζ i - ξ i‖ ≤ d) →
      ‖MvPolynomial.eval ζ Q‖ ≤ K * (1 + detIdentity ξ) ^ N ∧
      ‖MvPolynomial.eval ζ Q - MvPolynomial.eval ξ Q‖ ≤ K * (1 + detIdentity ξ) ^ N * d := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    refine ⟨‖a‖ + 1, 0, by linarith [norm_nonneg a], fun ξ ζ d hd _ _ => ?_⟩
    simp only [MvPolynomial.eval_C, sub_self, norm_zero, pow_zero, mul_one]
    exact ⟨by linarith, by positivity⟩
  | add p q hp hq =>
    obtain ⟨K1, submoduleMatrix, hK1, h1⟩ := hp
    obtain ⟨K2, N2, hK2, h2⟩ := hq
    refine ⟨K1 + K2, submoduleMatrix + N2, by linarith, fun ξ ζ d hd hd1Impl hζ => ?_⟩
    obtain ⟨a1, b1Impl⟩ := h1 ξ ζ d hd hd1Impl hζ
    obtain ⟨a2, b2Impl⟩ := h2 ξ ζ d hd hd1Impl hζ
    have ht : 1 ≤ 1 + detIdentity ξ := by linarith [detIdentityNonneg ξ]
    have e1 : (1 + detIdentity ξ) ^ submoduleMatrix ≤ (1 + detIdentity ξ) ^ (submoduleMatrix + N2) := pow_le_pow_right₀ ht (by omega)
    have e2 : (1 + detIdentity ξ) ^ N2 ≤ (1 + detIdentity ξ) ^ (submoduleMatrix + N2) := pow_le_pow_right₀ ht (by omega)
    have n1 : 0 ≤ (1 + detIdentity ξ) ^ submoduleMatrix := by positivity
    have n2Impl : 0 ≤ (1 + detIdentity ξ) ^ N2 := by positivity
    simp only [map_add]
    constructor
    · calc _ ≤ ‖MvPolynomial.eval ζ p‖ + ‖MvPolynomial.eval ζ q‖ := norm_add_le _ _
        _ ≤ K1 * (1 + detIdentity ξ) ^ (submoduleMatrix + N2) + K2 * (1 + detIdentity ξ) ^ (submoduleMatrix + N2) := by
          gcongr
          · exact a1.trans (by gcongr)
          · exact a2.trans (by gcongr)
        _ = _ := by ring
    · calc _ = ‖(MvPolynomial.eval ζ p - MvPolynomial.eval ξ p) +
            (MvPolynomial.eval ζ q - MvPolynomial.eval ξ q)‖ := by ring_nf
        _ ≤ ‖MvPolynomial.eval ζ p - MvPolynomial.eval ξ p‖ +
            ‖MvPolynomial.eval ζ q - MvPolynomial.eval ξ q‖ := norm_add_le _ _
        _ ≤ K1 * (1 + detIdentity ξ) ^ (submoduleMatrix + N2) * d + K2 * (1 + detIdentity ξ) ^ (submoduleMatrix + N2) * d := by
          gcongr
          · exact b1Impl.trans (by gcongr)
          · exact b2Impl.trans (by gcongr)
        _ = _ := by ring
  | mul_X p i hp =>
    obtain ⟨K1, submoduleMatrix, hK1, h1⟩ := hp
    refine ⟨3 * K1, submoduleMatrix + 1, by linarith, fun ξ ζ d hd hd1Impl hζ => ?_⟩
    obtain ⟨a1, b1Impl⟩ := h1 ξ ζ d hd hd1Impl hζ
    obtain ⟨a0, -⟩ := h1 ξ ξ 0 le_rfl zero_le_one (fun j => by simp)
    have ht : 1 ≤ 1 + detIdentity ξ := by linarith [detIdentityNonneg ξ]
    have hi : ‖ζ i‖ ≤ 2 * (1 + detIdentity ξ) := by
      have := norm_sub_norm_le (ζ i) (ξ i)
      linarith [sumBound_7 ξ i, hζ i]
    have hu : 0 ≤ (1 + detIdentity ξ) ^ submoduleMatrix := by positivity
    simp only [map_mul, MvPolynomial.eval_X, pow_succ]
    constructor
    · rw [norm_mul]
      calc _ ≤ (K1 * (1 + detIdentity ξ) ^ submoduleMatrix) * (2 * (1 + detIdentity ξ)) := by gcongr
        _ ≤ _ := by
          have : 0 ≤ K1 * (1 + detIdentity ξ) ^ submoduleMatrix * (1 + detIdentity ξ) := by positivity
          nlinarith
    · calc _ = ‖(MvPolynomial.eval ζ p - MvPolynomial.eval ξ p) * ζ i +
            MvPolynomial.eval ξ p * (ζ i - ξ i)‖ := by ring_nf
        _ ≤ ‖MvPolynomial.eval ζ p - MvPolynomial.eval ξ p‖ * ‖ζ i‖ +
            ‖MvPolynomial.eval ξ p‖ * ‖ζ i - ξ i‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
        _ ≤ (K1 * (1 + detIdentity ξ) ^ submoduleMatrix * d) * (2 * (1 + detIdentity ξ)) +
            (K1 * (1 + detIdentity ξ) ^ submoduleMatrix) * d := by
          gcongr
          exact hζ i
        _ ≤ _ := by
          have : 0 ≤ K1 * (1 + detIdentity ξ) ^ submoduleMatrix * d := by positivity
          nlinarith

def shift {n : ℕ} (ξ : Space (n + 1)) (w : ℂ) : Space (n + 1) := ξ + w • Pi.single 0 1

lemma shiftEqAdd_2 {n : ℕ} (ξ : Space (n + 1)) (w : ℂ) : shift ξ w 0 = ξ 0 + w := by
  simp [shift]

lemma shiftEqSucc {n : ℕ} (ξ : Space (n + 1)) (w : ℂ) (j : Fin n) : shift ξ w j.succ = ξ j.succ := by
  simp [shift, Fin.succ_ne_zero]

lemma shiftIdentity_25 {n : ℕ} (ξ : Space (n + 1)) : shift ξ 0 = ξ := by
  simp [shift]

lemma shiftEqNorm {n : ℕ} (ξ : Space (n + 1)) (w : ℂ) : ‖shift ξ w - ξ‖ = ‖w‖ := by
  simp [shift, norm_smul, Pi.norm_single]

lemma differentiableShift {n : ℕ} (ξ : Space (n + 1)) : Differentiable ℂ (shift ξ) :=
  (differentiable_id.smul_const _).const_add ξ

lemma detIdentityBound_26 {n : ℕ} (ξ : Space (n + 1)) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    1 + detIdentity (shift ξ w) ≤ 3 * (1 + detIdentity ξ) := by
  unfold detIdentity
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [shiftEqAdd_2, shiftEqSucc]
  have hs : 0 ≤ ∑ j : Fin n, ‖ξ j.succ‖ ^ 2 := Finset.sum_nonneg fun j _ => by positivity
  have h1 := norm_add_le (ξ 0) w
  have h2 : ‖ξ 0 + w‖ ^ 2 ≤ 2 * ‖ξ 0‖ ^ 2 + 2 := by
    nlinarith [norm_nonneg (ξ 0 + w), norm_nonneg (ξ 0), norm_nonneg w, sq_nonneg (‖ξ 0‖ - ‖w‖)]
  nlinarith

def logArithmetic {X : Type} {n : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X n) (x : X) : ℝ :=
  Real.log (Arithmetic.MilnorWood.sNeMass (fun (_ : Fin 1) (y : X) => MvPolynomial.eval (U.p y) U.Δ) x)

lemma logArithmeticEqLog {X : Type} {n : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X n) (x : X) :
    logArithmetic U x = 2 * Real.log ‖MvPolynomial.eval (U.p x) U.Δ‖ := by
  simp only [logArithmetic, Arithmetic.MilnorWood.sNeMass, detIdentity, Finset.univ_unique, Finset.sum_singleton,
    Real.log_pow]
  push_cast
  ring

lemma logArithmetic_2 {X : Type} [TopologicalSpace X] {n : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X n) (hU : U.MvPolynomialEvalCondition)
    (hQ : U.MvPolynomialEvalCondition_3 fun x => MvPolynomial.eval (U.p x) U.Δ) : U.LinearIndependentCondition (logArithmetic U) := by
  refine ⟨1, fun _ y => MvPolynomial.eval (U.p y) U.Δ, fun _ => hQ, fun x hx => ⟨?_, rfl⟩⟩
  simp only [Arithmetic.MilnorWood.sNeMass, detIdentity, Finset.univ_unique, Finset.sum_singleton]
  exact pow_pos (norm_pos_iff.2 (hU.2.1 x hx)) 2

end pointwiseSubmodule_2

theorem pointwiseSubmodule_2 : ModelConditionCondition_37 := by
  intro L n X _ U φ hU hφ
  obtain ⟨E, c, hE⟩ := L.pointwise (n + 1) X U Unit (fun _ => φ) hU (fun _ => hφ)
  have hasCompactSupportInProof_6 : φ ∈ Submodule.span ℝ (range fun _ : Unit => φ) := Submodule.subset_span ⟨(), rfl⟩
  obtain ⟨hQ, -, -, -, -, -, hα, -, hT⟩ := L.detIdentityZeroLeOne (n + 1) X U hU
  obtain ⟨-, A, C2Impl, hA⟩ := hT φ hφ
  obtain ⟨-, -, circleMapInProof_4, -⟩ := L.fderivIdentity_2 (n + 1) X U hU
  obtain ⟨K, N, hK, aevalEqEvalEval⟩ := pointwiseSubmodule_2.mvPolynomialLeDetIdentity_3 U.Δ
  have hCoefficientNormEqMulPos : 0 < K := by linarith
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = (U.Δ.totalDegree : ℝ) + 1 := ⟨_, rfl⟩
  have hShift : 0 ≤ K0 := by rw [hK0]; positivity
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 * N + A * K0 + c := ⟨_, rfl⟩
  obtain ⟨Lr, hLr⟩ : ∃ Lr : ℝ, Lr = A + 2 * E + 2 := ⟨_, rfl⟩
  refine ⟨M • U.α + (-Lr / 2) • pointwiseSubmodule_2.logArithmetic U, ?_, ?_⟩
  · exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span hα))
      (Submodule.smul_mem _ _ (Submodule.subset_span (pointwiseSubmodule_2.logArithmetic_2 U hU (hQ U.Δ))))
  intro a g hg hg0 hfg
  obtain ⟨-, -, C1, hcomapImpl⟩ := hE φ hasCompactSupportInProof_6 (U.natDegreeIdentity a * g) hfg
  obtain ⟨K1, hK1⟩ : ∃ K1 : ℝ, K1 = (A * K0 + c) * Real.log 3 + (A + 2 * E) * Real.log 2 + C2Impl +
      2 * Real.log 16 + 2 * Real.log K := ⟨_, rfl⟩
  refine ⟨hg, hg0, max C1 1 * Real.exp K1, fun x hx => ?_⟩
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = U.p x := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = 1 + detIdentity ξ := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ‖MvPolynomial.eval ξ U.Δ‖ := ⟨_, rfl⟩
  have hValuationEqZeroLtIff : 0 < δ := by rw [hδ, hξ]; exact norm_pos_iff.2 (hU.2.1 x hx)
  have ht1Impl : 1 ≤ t := by rw [ht]; linarith [pointwiseSubmodule_2.detIdentityNonneg ξ]
  have htposImpl : 0 < t := by linarith
  have hNormEqLtOfLeOfLt : 1 ≤ t ^ N := one_le_pow₀ ht1Impl
  have hPowEqLeSelfPow_2 : δ ≤ K * t ^ N := by
    rw [hδ, ht]; exact (aevalEqEvalEval ξ ξ 0 le_rfl zero_le_one (fun j => by simp)).1
  obtain ⟨R, hR⟩ : ∃ R, R = δ / (2 * K * t ^ N) := ⟨_, rfl⟩
  have hIdealEqPosOfNeZero : 0 < R := by rw [hR]; positivity
  have factorialInProof_189 : R ≤ 1 / 2 := by
    rw [hR, div_le_iff₀ (by positivity)]; nlinarith
  have hMem_2 : ∀ ζ ∈ ball ξ R, δ / 2 ≤ ‖MvPolynomial.eval ζ U.Δ‖ := by
    intro ζ hζ
    have hd : ∀ i, ‖ζ i - ξ i‖ ≤ R := fun i => by
      have := norm_le_pi_norm (ζ - ξ) i
      rw [mem_ball, dist_eq_norm] at hζ
      simp only [Pi.sub_apply] at this
      linarith
    have h1 := (aevalEqEvalEval ξ ζ R hIdealEqPosOfNeZero.le (by linarith) hd).2
    have hMulDistinct_2 : K * (1 + detIdentity ξ) ^ N * R = δ / 2 := by
      rw [hR, ← ht]; field_simp
    have h2 := norm_sub_norm_le (MvPolynomial.eval ξ U.Δ) (MvPolynomial.eval ζ U.Δ)
    have h3 := norm_sub_rev (MvPolynomial.eval ξ U.Δ) (MvPolynomial.eval ζ U.Δ)
    rw [← hδ] at h2
    linarith
  obtain ⟨σ, hσ, hbij⟩ := circleMapInProof_4 (ball ξ R) isOpen_ball (convex_ball ξ R)
    (fun ζ hζ => norm_pos_iff.1 (by linarith [hMem_2 ζ hζ]))
  have hxf : x ∈ U.detLogIff ξ := ⟨hx, hξ.symm⟩
  obtain ⟨i, -, hi⟩ := (hbij ξ (mem_ball_self hIdealEqPosOfNeZero)).surjOn hxf
  have hs := hσ i
  have hgd : DifferentiableOn ℂ (g ∘ σ i) (ball ξ R) := hg _ _ hs
  have hmaps : ∀ w : ℂ, ‖w‖ < R → pointwiseSubmodule_2.shift ξ w ∈ ball ξ R := fun w hw => by
    rw [mem_ball, dist_eq_norm, pointwiseSubmodule_2.shiftEqNorm]; exact hw
  have hdiff : DifferentiableOn ℂ (fun w => g (σ i (pointwiseSubmodule_2.shift ξ w))) (ball 0 R) := by
    refine hgd.comp (pointwiseSubmodule_2.differentiableShift ξ).differentiableOn ?_
    intro w hw; exact hmaps w (by simpa using hw)
  obtain ⟨cc, hcc⟩ : ∃ cc : ℂ, cc = a 0 + ∑ j : Fin n, a j.succ * ξ j.succ - ξ 0 := ⟨_, rfl⟩
  obtain ⟨ρ, hDominantModulusEqLtOfLeOfNe, hRStrictBound, hρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < R ∧ ∀ w : ℂ, ‖w‖ = ρ → R / 8 ≤ ‖w - cc‖ := by
    by_cases hc : ‖cc‖ ≤ 3 * R / 8
    · refine ⟨R / 2, by positivity, by linarith, fun w hw => ?_⟩
      have := norm_sub_norm_le w cc; linarith
    · refine ⟨R / 4, by positivity, by linarith, fun w hw => ?_⟩
      have := norm_sub_norm_le cc w; rw [norm_sub_rev] at this; linarith
  obtain ⟨hLogInProof_27, hLogExpIdentity⟩ : ∃ hLogInProof_27 : ℝ, hLogInProof_27 = M * Real.log t - Lr * Real.log δ := ⟨_, rfl⟩
  have hBd : 0 < max C1 1 * Real.exp (K1 + hLogInProof_27) :=
    mul_pos (lt_max_of_lt_right one_pos) (Real.exp_pos _)
  have hSphereMembership_2 : ∀ w : ℂ, ‖w‖ = ρ →
      ‖g (σ i (pointwiseSubmodule_2.shift ξ w))‖ ^ 2 ≤ max C1 1 * Real.exp (K1 + hLogInProof_27) := by
    intro w hw
    have hPointwiseSubmoduleEqHmaps : pointwiseSubmodule_2.shift ξ w ∈ ball ξ R := hmaps w (by linarith)
    obtain ⟨hIntermediateFieldEqBy, hpy⟩ := hs.2.2 _ hPointwiseSubmoduleEqHmaps
    have hform : U.natDegreeIdentity a (σ i (pointwiseSubmodule_2.shift ξ w)) = w - cc := by
      simp only [SpaceMvPolynomialIsCoveringMapOnData.natDegreeIdentity, hpy, pointwiseSubmodule_2.shiftEqAdd_2, pointwiseSubmodule_2.shiftEqSucc, hcc]
      ring
    have hDz := hMem_2 _ hPointwiseSubmoduleEqHmaps
    have hFMemDep : R / 8 ≤ ‖U.natDegreeIdentity a (σ i (pointwiseSubmodule_2.shift ξ w))‖ := by rw [hform]; exact hρ w hw
    have houseInProof_11 : U.α (σ i (pointwiseSubmodule_2.shift ξ w)) ≤ Real.log 3 + Real.log t := by
      have h3 := pointwiseSubmodule_2.detIdentityBound_26 ξ w (by linarith)
      rw [← Real.log_mul (by norm_num) (by linarith)]
      show Real.log (1 + detIdentity (U.p (σ i (pointwiseSubmodule_2.shift ξ w)))) ≤ _
      rw [hpy, ht]
      exact Real.log_le_log
        (by linarith [pointwiseSubmodule_2.detIdentityNonneg (pointwiseSubmodule_2.shift ξ w)]) h3
    have hContDiffAtIdentity_3 := hA _ hIntermediateFieldEqBy
    simp only at hContDiffAtIdentity_3
    rw [hpy, ← hK0] at hContDiffAtIdentity_3
    have hboundInProof := hcomapImpl _ hIntermediateFieldEqBy
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, norm_mul, norm_pow,
      hpy] at hboundInProof
    set SizedSubringUnivDescPochhammerClass := ‖MvPolynomial.eval (pointwiseSubmodule_2.shift ξ w) U.Δ‖ with mvPolynomialEval_52
    set F := ‖U.natDegreeIdentity a (σ i (pointwiseSubmodule_2.shift ξ w))‖ with hArgIdentity
    set G := ‖g (σ i (pointwiseSubmodule_2.shift ξ w))‖ with hGdef
    set pointwiseSubmoduleShift := U.α (σ i (pointwiseSubmodule_2.shift ξ w)) with pointwiseSubmoduleShift_2
    set isFractionRingLiftAlgHom := φ (σ i (pointwiseSubmodule_2.shift ξ w)) with pointwiseSubmoduleShift_3
    have hl1Impl : Real.log (δ / 2) ≤ Real.log SizedSubringUnivDescPochhammerClass := Real.log_le_log (by positivity) hDz
    have hl2Impl : Real.log (δ / 2) = Real.log δ - Real.log 2 := Real.log_div hValuationEqZeroLtIff.ne' two_ne_zero
    have realInProof_36 : Real.log (R / 8) = Real.log δ - Real.log 16 - Real.log K - N * Real.log t := by
      have : R / 8 = δ / (16 * K * t ^ N) := by rw [hR]; field_simp; ring
      rw [this, Real.log_div hValuationEqZeroLtIff.ne' (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) hCoefficientNormEqMulPos.ne', Real.log_pow]
      ring
    have hp1 : (A : ℝ) * (K0 * pointwiseSubmoduleShift) ≤ A * (K0 * (Real.log 3 + Real.log t)) := by gcongr
    have hp2 : (c : ℝ) * pointwiseSubmoduleShift ≤ c * (Real.log 3 + Real.log t) := by gcongr
    have hp3 : (A : ℝ) * Real.log (δ / 2) ≤ A * Real.log SizedSubringUnivDescPochhammerClass := by gcongr
    have key : isFractionRingLiftAlgHom + c * pointwiseSubmoduleShift ≤ K1 + hLogInProof_27 + (2 * E * Real.log (δ / 2) + 2 * Real.log (R / 8)) := by
      rw [hK1, hLogExpIdentity, hM, hLr, realInProof_36]
      rw [hl2Impl] at hp3 ⊢
      nlinarith
    have e1 : Real.exp (2 * E * Real.log (δ / 2) + 2 * Real.log (R / 8)) =
        (δ / 2) ^ (2 * E) * (R / 8) ^ 2 := by
      rw [Real.exp_add,
        show (2 : ℝ) * E * Real.log (δ / 2) = ((2 * E : ℕ) : ℝ) * Real.log (δ / 2) by
        push_cast; ring, Real.exp_nat_mul, Real.exp_log (by positivity),
        show (2 : ℝ) * Real.log (R / 8) = ((2 : ℕ) : ℝ) * Real.log (R / 8) by norm_num,
        Real.exp_nat_mul, Real.exp_log (by positivity)]
    have e2 : (δ / 2) ^ (2 * E) * (R / 8) ^ 2 ≤ SizedSubringUnivDescPochhammerClass ^ (2 * E) * F ^ 2 := by gcongr
    have e3Impl : C1 * Real.exp (isFractionRingLiftAlgHom + c * pointwiseSubmoduleShift) ≤
        max C1 1 * Real.exp (K1 + hLogInProof_27 + (2 * E * Real.log (δ / 2) + 2 * Real.log (R / 8))) :=
      mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 key) (Real.exp_pos _).le
        (lt_max_of_lt_right one_pos).le
    rw [Real.exp_add (K1 + hLogInProof_27), e1] at e3Impl
    have hP : 0 < SizedSubringUnivDescPochhammerClass ^ (2 * E) * F ^ 2 := by
      have : 0 < F := by linarith
      have : 0 < SizedSubringUnivDescPochhammerClass := by linarith
      positivity
    refine le_of_mul_le_mul_right ?_ hP
    calc G ^ 2 * (SizedSubringUnivDescPochhammerClass ^ (2 * E) * F ^ 2) = (SizedSubringUnivDescPochhammerClass ^ E * (F * G)) ^ 2 := by ring
      _ ≤ C1 * Real.exp (isFractionRingLiftAlgHom + c * pointwiseSubmoduleShift) := hboundInProof
      _ ≤ _ := e3Impl
      _ ≤ max C1 1 * Real.exp (K1 + hLogInProof_27) * (SizedSubringUnivDescPochhammerClass ^ (2 * E) * F ^ 2) := by
        rw [mul_assoc]; gcongr
  have kInProof : ρ ≠ 0 := hDominantModulusEqLtOfLeOfNe.ne'
  have hm := Complex.norm_le_of_forall_mem_frontier_norm_le
    (f := fun w => g (σ i (pointwiseSubmodule_2.shift ξ w)))
    (U := ball (0 : ℂ) ρ) isBounded_ball
    (DifferentiableOn.diffContOnCl (hdiff.mono (by
      rw [closure_ball _ kInProof]; exact closedBall_subset_ball hRStrictBound)))
    (C := Real.sqrt (max C1 1 * Real.exp (K1 + hLogInProof_27))) (fun z hz => by
      rw [frontier_ball _ kInProof, mem_sphere_zero_iff_norm] at hz
      exact (Real.le_sqrt (norm_nonneg _) hBd.le).2 (hSphereMembership_2 z hz))
    (subset_closure (mem_ball_self hDominantModulusEqLtOfLeOfNe))
  simp only [pointwiseSubmodule_2.shiftIdentity_25, hi] at hm
  have hfin := pow_le_pow_left₀ (norm_nonneg _) hm 2
  rw [Real.sq_sqrt hBd.le] at hfin
  have hχ : (M • U.α + (-Lr / 2) • pointwiseSubmodule_2.logArithmetic U) x = hLogInProof_27 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pointwiseSubmodule_2.logArithmeticEqLog, hLogExpIdentity, ht, hδ,
      hξ]
    unfold SpaceMvPolynomialIsCoveringMapOnData.α
    ring
  rw [hχ, mul_assoc, ← Real.exp_add]
  exact hfin

end Arithmetic.MilnorWood.CountImpl
