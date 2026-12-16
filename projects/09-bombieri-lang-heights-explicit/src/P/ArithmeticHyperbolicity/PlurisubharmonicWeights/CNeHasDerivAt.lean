import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition

noncomputable section

open Topology

namespace Arithmetic.Hyperbolic.StepProofs.ArithmeticHyperbolicCondition_4.FunAddAnalyticAtFunSumTheory

variable {n : ℕ}

theorem analyticAtGtMvPolynomial (f : MvPolynomial (Fin n) ℂ) (ξ : Space n) :
    AnalyticAt ℂ (fun ξ : Space n => MvPolynomial.eval ξ f) ξ := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.fun_add hq
  | mul_X p i hp =>
    have hi : AnalyticAt ℂ (fun ξ : Space n => ξ i) ξ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt ξ
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.fun_mul hi

theorem analyticAtDerivation (S : Polynomial (MvPolynomial (Fin n) ℂ)) (p : Space n × ℂ) :
    AnalyticAt ℂ (derivationInProof_2 S) p := by
  have h : derivationInProof_2 S = fun p : Space n × ℂ =>
      ∑ i ∈ Finset.range (S.natDegree + 1), MvPolynomial.eval p.1 (S.coeff i) * p.2 ^ i := by
    funext p
    simp [derivationInProof_2, Polynomial.eval₂_eq_sum_range]
  rw [h]
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  exact ((analyticAtGtMvPolynomial (S.coeff i) p.1).comp analyticAt_fst).mul (analyticAt_snd.pow i)

private def spaceInProof_20 : Space (n + 1) →L[ℂ] Space n × ℂ :=
  (ContinuousLinearMap.pi fun i : Fin n => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) i.succ).prod
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) 0)

private theorem spaceEqTail (q : Space (n + 1)) : spaceInProof_20 q = (Fin.tail q, q 0) := rfl

theorem analyticAtGtMvPolynomial_5 (f : MvPolynomial (Fin n) ℂ) (q : Space (n + 1)) :
    AnalyticAt ℂ (fun q : Space (n + 1) => MvPolynomial.eval (Fin.tail q) f) q := by
  have ht : AnalyticAt ℂ (fun q : Space (n + 1) => Fin.tail q) q :=
    (ContinuousLinearMap.pi fun i : Fin n =>
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) i.succ).analyticAt q
  exact (analyticAtGtMvPolynomial f (Fin.tail q)).comp ht

theorem analyticAtGtDerivation (S : Polynomial (MvPolynomial (Fin n) ℂ)) (q : Space (n + 1)) :
    AnalyticAt ℂ (fun q : Space (n + 1) => derivationInProof_2 S (Fin.tail q, q 0)) q := by
  have h := (analyticAtDerivation S (spaceInProof_20 q)).comp (spaceInProof_20.analyticAt q)
  simpa [Function.comp_def, spaceEqTail] using h

theorem contDiffAtDerivation (S : Polynomial (MvPolynomial (Fin n) ℂ)) (p : Space n × ℂ) :
    ContDiffAt ℂ 1 (derivationInProof_2 S) p :=
  (analyticAtDerivation S p).contDiffAt

theorem cNeHasDerivAt (Z : UniformlyEncardCondition n) {ξ : Space n} {t : ℂ} (hΔ : MvPolynomial.eval ξ Z.metricStrictBound ≠ 0)
    (ht : derivationInProof_2 Z.eqn (ξ, t) = 0) : ∃ c : ℂ, c ≠ 0 ∧ HasDerivAt (fun s => derivationInProof_2 Z.eqn (ξ, s)) c t := by
  set p := Z.eqn.map (MvPolynomial.eval ξ) with hp
  have he : ∀ s, derivationInProof_2 Z.eqn (ξ, s) = p.eval s := fun s => by simp [derivationInProof_2, hp, Polynomial.eval_map]
  refine ⟨p.derivative.eval t, ?_, ?_⟩
  · obtain ⟨a, b, hab⟩ := Z.normIdentity_2
    intro h0
    have h1 := congrArg (fun r => Polynomial.eval₂ (MvPolynomial.eval ξ) t r) hab
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h1
    have h2 : Polynomial.eval₂ (MvPolynomial.eval ξ) t Z.eqn = 0 := ht
    have h3 : Polynomial.eval₂ (MvPolynomial.eval ξ) t (Polynomial.derivative Z.eqn) = p.derivative.eval t := by
      rw [hp, Polynomial.derivative_map, Polynomial.eval_map]
    rw [h2, h3, h0] at h1
    exact hΔ (by simpa using h1.symm)
  · have : (fun s => derivationInProof_2 Z.eqn (ξ, s)) = fun s => p.eval s := funext he
    rw [this]
    exact p.hasDerivAt t

end Arithmetic.Hyperbolic.StepProofs.ArithmeticHyperbolicCondition_4.FunAddAnalyticAtFunSumTheory
