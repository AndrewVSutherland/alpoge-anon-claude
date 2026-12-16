import P.ArithmeticHyperbolicity.LogGeneralType.ConeConditionPtsConditionCondition

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic.Hyperbolic.Log.ContDiffAtProdNormSqTheory

open Arithmetic.Hyperbolic Arithmetic.Hyperbolic.Log

variable {N n : ℕ}

private lemma fderivIdentity_133 {f g h : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z)
    (hh : ContDiffAt ℝ 2 h z) (a b : ℝ) (v : ℂ) :
    fderivInProof (fun t => a * f t - b * g t + h t) z v = a * fderivInProof f z v - b * fderivInProof g z v + fderivInProof h z v := by
  have hd : ∀ᶠ t in 𝓝 z, DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ g t ∧ DifferentiableAt ℝ h t := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp), hh.eventually (by simp)] with t h1 h2 h3
    exact ⟨h1.differentiableAt (by norm_num), h2.differentiableAt (by norm_num),
      h3.differentiableAt (by norm_num)⟩
  have heq : fderiv ℝ (fun t => a * f t - b * g t + h t) =ᶠ[𝓝 z]
      fun t => a • fderiv ℝ f t - b • fderiv ℝ g t + fderiv ℝ h t := by
    filter_upwards [hd] with t ⟨h1, h2, h3⟩
    exact (((h1.hasFDerivAt.const_mul a).sub (h2.hasFDerivAt.const_mul b)).add h3.hasFDerivAt).fderiv
  have hF : ∀ {k : ℂ → ℝ}, ContDiffAt ℝ 2 k z → DifferentiableAt ℝ (fderiv ℝ k) z := fun hk =>
    (hk.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold fderivInProof
  have h2 : fderiv ℝ (fun t => a • fderiv ℝ f t - b • fderiv ℝ g t + fderiv ℝ h t) z =
      a • fderiv ℝ (fderiv ℝ f) z - b • fderiv ℝ (fderiv ℝ g) z + fderiv ℝ (fderiv ℝ h) z :=
    ((((hF hf).hasFDerivAt.const_smul a).sub ((hF hg).hasFDerivAt.const_smul b)).add (hF hh).hasFDerivAt).fderiv
  rw [heq.fderiv_eq, h2]
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
  ring

private lemma contDiffAtGt_4 {k : ℕ} {B : ℂ → Fin k → Space N} {z : ℂ} (hB : ContDiffAt ℝ 2 B z) :
    ContDiffAt ℝ 2 (fun t => cardEqT (B t)) z := by
  have hc : ∀ a i, ContDiffAt ℝ 2 (fun t => B t a i) z := fun a i =>
    contDiffAt_pi.1 (contDiffAt_pi.1 hB a) i
  have hs : ∀ a i, ContDiffAt ℝ 2 (fun t => star (B t a i)) z := fun a i =>
    (Complex.conjCLE.contDiff.contDiffAt).comp z (hc a i)
  have hm : ∀ a b, ContDiffAt ℝ 2 (fun t => star (B t a) ⬝ᵥ B t b) z := fun a b => by
    simp only [dotProduct, Pi.star_apply]
    exact ContDiffAt.sum fun i _ => (hs a i).mul (hc b i)
  unfold cardEqT
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul, Matrix.of_apply]
  refine (Complex.reCLM.contDiff.contDiffAt).comp z (ContDiffAt.sum fun σ _ => ?_)
  exact contDiffAt_const.mul (contDiffAt_prod fun i _ => hm _ _)

private lemma arithmeticPos_2 {y : Space N} (hy : y ≠ 0) : 0 < detIdentity y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hi) 2⟩

private lemma contDiffAtGtLog {y : Space N} (hy : y ≠ 0) : ContDiffAt ℝ 2 (fun w => Real.log (detIdentity w)) y := by
  have h : ContDiffAt ℝ 2 (fun w : Space N => detIdentity w) y := by
    unfold detIdentity
    exact ContDiffAt.sum fun i _ => (contDiffAt_pi.1 contDiffAt_id i).norm_sq (𝕜 := ℂ)
  exact h.log (arithmeticPos_2 hy).ne'

private lemma analyticAtGt_5 (C : Pair N n) {X : ℂ → Space N} {c : ℂ → Fin n → Space C.R} {z : ℂ}
    (hX : AnalyticAt ℂ X z) (hc : AnalyticAt ℂ c z) : AnalyticAt ℂ (fun t => C.finrankEqLogHeight (X t) (c t)) z := by
  have singleInProof_50 : ∀ i, AnalyticAt ℂ (fun t => X t i) z := analyticAt_pi_iff.1 hX
  have aevalEqEvalEval : ∀ p : MvPolynomial (Fin N) ℂ, AnalyticAt ℂ (fun t => MvPolynomial.eval (X t) p) z := fun p => by
    simpa [MvPolynomial.coe_aeval_eq_eval] using AnalyticAt.aeval_mvPolynomial (A := ℂ) singleInProof_50 p
  have hci : ∀ j i, AnalyticAt ℂ (fun t => c t j i) z := fun j =>
    analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hc j)
  refine analyticAt_pi_iff.2 fun a => analyticAt_pi_iff.2 fun l => ?_
  induction a using Fin.cases with
  | zero => simpa [Pair.finrankEqLogHeight] using aevalEqEvalEval (C.euler l)
  | succ j =>
    simp only [Pair.finrankEqLogHeight, Fin.cons_succ, sumEqRange]
    convert Finset.analyticAt_sum Finset.univ fun i _ => (hci j i).mul (aevalEqEvalEval (C.value i l)) using 1
    ext t
    simp [Finset.sum_apply]

theorem contDiffAtEqDeriv_2 (hL : SpaceContDiffAtCondition) (fderivInProof_19 : DepLamAllDepData) (C : ConeSpaceToConeEqnData N n) (δ : ℝ) {φ : Space N → ℝ}
    (hφ : ContDiffOnCondition φ) (X : ℂ → Space N) (c : ℂ → Fin n → Space C.R) (z : ℂ) (hX : AnalyticAt ℂ X z)
    (hc : AnalyticAt ℂ c z) (hB : ∀ᶠ t in 𝓝 z, C.BijectiveOfRealCondition (X t) (c t)) :
    ContDiffAt ℝ 2 (fun t => C.logDetIdentity δ φ (X t) (c t)) z ∧
      fderivInProof (fun t => C.logDetIdentity δ φ (X t) (c t)) z 1 = C.natDegreeIdentity δ φ (X z) (deriv X z) := by
  have hB0 := hB.self_of_nhds
  have hValueEqZero_22 : X z ≠ 0 := hB0.1.1
  have hXR : ContDiffAt ℝ 2 X z := (hX.contDiffAt (n := 2)).restrict_scalars ℝ
  have hDetIdentity : ContDiffAt ℝ 2 (fun t => C.finrankEqLogHeight (X t) (c t)) z :=
    ((analyticAtGt_5 C.toPair hX hc).contDiffAt (n := 2)).restrict_scalars ℝ
  have transvectionInProof_6 : 0 < cardEqT (C.finrankEqLogHeight (X z) (c z)) := ((fderivInProof_19 C.P (n + 1)).1 _).2.1.2 hB0.2
  have h1 : ContDiffAt ℝ 2 (fun t => Real.log (cardEqT (C.finrankEqLogHeight (X t) (c t)))) z :=
    (contDiffAtGt_4 hDetIdentity).log transvectionInProof_6.ne'
  have differentiableOnEqExp : ContDiffAt ℝ 2 (fun w => Real.log (detIdentity w)) (X z) := contDiffAtGtLog hValueEqZero_22
  have h2 : ContDiffAt ℝ 2 (fun t => Real.log (detIdentity (X t))) z := differentiableOnEqExp.comp z hXR
  have hφ2 : ContDiffAt ℝ 2 φ (X z) :=
    (hφ.1.contDiffAt (isOpen_compl_singleton.mem_nhds hValueEqZero_22)).of_le (by simp)
  have h3 : ContDiffAt ℝ 2 (fun t => φ (X t)) z := hφ2.comp z hXR
  have hLamIdentity_8 : (fun t => C.logDetIdentity δ φ (X t) (c t)) = fun t =>
      (1 + δ) * Real.log (cardEqT (C.finrankEqLogHeight (X t) (c t))) -
        (((n : ℝ) + 1) * ((C.k : ℝ) + 1) - δ) * Real.log (detIdentity (X t)) + φ (X t) := rfl
  refine ⟨?_, ?_⟩
  · rw [hLamIdentity_8]
    exact ((contDiffAt_const.mul h1).sub (contDiffAt_const.mul h2)).add h3
  · rw [hLamIdentity_8, fderivIdentity_133 h1 h2 h3]
    have e1 := C.fieldIdentityInl.2.2 X c z hX hc hB
    have e2 : fderivInProof (fun t => Real.log (detIdentity (X t))) z 1 = measurableEqCons (X z) (deriv X z) := by
      rw [show (fun t => Real.log (detIdentity (X t))) = (fun w => Real.log (detIdentity w)) ∘ X from rfl,
        hL.2.1 ℂ (Space N) _ X z 1 differentiableOnEqExp hX]
      exact (((fderivInProof_19 N 0).2 (X z) hValueEqZero_22).2 _).1
    have e3Impl : fderivInProof (fun t => φ (X t)) z 1 = fderivInProof φ (X z) (deriv X z) := by
      rw [show (fun t => φ (X t)) = φ ∘ X from rfl, hL.2.1 ℂ (Space N) _ X z 1 hφ2 hX]
      rfl
    rw [e1, e2, e3Impl]
    rfl

end Arithmetic.Hyperbolic.Log.ContDiffAtProdNormSqTheory
