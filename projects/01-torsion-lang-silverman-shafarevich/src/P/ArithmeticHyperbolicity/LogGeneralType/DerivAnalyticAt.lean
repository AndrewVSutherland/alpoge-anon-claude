import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder

namespace Arithmetic.Hyperbolic.StepProofs.ConeConditionCondition.DerivFunSmulContDiffAtLogTheory

variable {N k : ℕ}

def inlInProof_3 (B : Fin k → Space N) : Space (Fintype.card (Fin k → Fin N)) :=
  fun m => adjugateEqPerm B ((Fintype.equivFin (Fin k → Fin N)).symm m)

private lemma detIdentityIdentity_31 (B : Fin k → Space N) : detIdentity (inlInProof_3 B) = detIdentity (adjugateEqPerm B) := by
  unfold detIdentity inlInProof_3
  exact Equiv.sum_comp (Fintype.equivFin (Fin k → Fin N)).symm (fun α => ‖adjugateEqPerm B α‖ ^ 2)

private lemma detIdentityIff {ι : Type} [Fintype ι] (v : ι → ℂ) : detIdentity v = 0 ↔ v = 0 := by
  unfold detIdentity
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)]
  constructor
  · intro h
    funext i
    simpa using h i (Finset.mem_univ i)
  · rintro rfl i _
    simp

theorem inlIffLinearIndependent (hG : DepLamAllDepData) (B : Fin k → Space N) : inlInProof_3 B ≠ 0 ↔ LinearIndependent ℂ B := by
  obtain ⟨h1, h2, -⟩ := (hG N k).1 B
  have hk : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hg : 0 ≤ cardEqT B := by
    have : 0 ≤ detIdentity (adjugateEqPerm B) := Finset.sum_nonneg fun _ _ => by positivity
    rw [← h1] at this
    exact (mul_nonneg_iff_of_pos_left hk).mp this
  rw [← h2, Ne, ← detIdentityIff, detIdentityIdentity_31, ← h1, mul_eq_zero]
  constructor
  · intro h
    rcases lt_or_eq_of_le hg with hlt | heq
    · exact hlt
    · exact absurd (Or.inr heq.symm) h
  · rintro h (h0 | h0)
    · exact hk.ne' h0
    · exact h.ne' h0

private lemma analyticAtGt_7 {B : ℂ → Fin k → Space N} {z : ℂ} (hB : AnalyticAt ℂ B z) (α : Fin k → Fin N) :
    AnalyticAt ℂ (fun t => adjugateEqPerm (B t) α) z := by
  have he : ∀ a i, AnalyticAt ℂ (fun t => B t a i) z := fun a i =>
    analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hB a) i
  unfold adjugateEqPerm
  simp only [Matrix.det_apply', Matrix.of_apply]
  refine (Finset.univ.analyticAt_fun_sum fun σ _ => ?_)
  exact analyticAt_const.mul (Finset.univ.analyticAt_fun_prod fun i _ => he _ _)

theorem analyticAtGtInl {B : ℂ → Fin k → Space N} {z : ℂ} (hB : AnalyticAt ℂ B z) :
    AnalyticAt ℂ (fun t => inlInProof_3 (B t)) z :=
  analyticAt_pi_iff.mpr fun _ => analyticAtGt_7 hB _

theorem fderivEqInl (hL : SpaceContDiffAtCondition) (hG : DepLamAllDepData) {B : ℂ → Fin k → Space N} {z : ℂ} (hB : AnalyticAt ℂ B z)
    (hli : LinearIndependent ℂ (B z)) :
    fderivInProof (fun t => Real.log (cardEqT (B t))) z 1 = measurableEqCons (inlInProof_3 (B z)) (deriv (fun t => inlInProof_3 (B t)) z) := by
  set g := fun t => inlInProof_3 (B t) with finitePlaceLog_9
  have hga : AnalyticAt ℂ g z := analyticAtGtInl hB
  have hgzImpl : g z ≠ 0 := (inlIffLinearIndependent hG _).mpr hli
  have logHeightLeFinrank : ∀ᶠ t in 𝓝 z, g t ≠ 0 := hga.continuousAt.eventually_ne hgzImpl
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  have heq : (fun t => Real.log (cardEqT (B t))) =ᶠ[𝓝 z]
      fun t => Real.log (detIdentity (g t)) - Real.log k.factorial := by
    filter_upwards [logHeightLeFinrank] with t ht
    have h1 := ((hG N k).1 (B t)).1
    have hn : detIdentity (g t) ≠ 0 := fun h => ht ((detIdentityIff _).mp h)
    rw [← Real.log_div hn hk, finitePlaceLog_9]
    dsimp only
    rw [detIdentityIdentity_31, ← h1]
    field_simp
  have hsub : fderiv ℝ (fun t => Real.log (detIdentity (g t)) - Real.log k.factorial) =
      fderiv ℝ (fun t => Real.log (detIdentity (g t))) := funext fun x => fderiv_sub_const _
  have hBallMembership_4 : fderivInProof (fun t => Real.log (cardEqT (B t))) z 1 = fderivInProof (fun t => Real.log (detIdentity (g t))) z 1 := by
    unfold fderivInProof
    rw [(heq.fderiv (𝕜 := ℝ)).fderiv_eq, hsub]
  have hContDiffEqContDiffId : ContDiff ℝ 2 (fun w : Space (Fintype.card (Fin k → Fin N)) => detIdentity w) := by
    unfold detIdentity
    exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)
  have hnz : detIdentity (g z) ≠ 0 := fun h => hgzImpl ((detIdentityIff _).mp h)
  have hcd : ContDiffAt ℝ 2 (fun w : Space (Fintype.card (Fin k → Fin N)) => Real.log (detIdentity w)) (g z) :=
    (Real.contDiffAt_log.mpr hnz).comp (g z) hContDiffEqContDiffId.contDiffAt
  rw [hBallMembership_4]
  have hchain := hL.2.1 ℂ (Space (Fintype.card (Fin k → Fin N))) (fun w => Real.log (detIdentity w)) g z 1 hcd hga
  exact hchain.trans ((((hG _ 0).2 (g z) hgzImpl).2 (deriv g z)).1)

private lemma detIdentity_83 {B B' : Fin k → Space N} (h : ∀ a, B' a ∈ Submodule.span ℂ (Set.range B)) :
    ∃ M : Matrix (Fin k) (Fin k) ℂ, ∀ β, adjugateEqPerm B' β = M.det * adjugateEqPerm B β := by
  choose M hM using fun a => (Submodule.mem_span_range_iff_exists_fun ℂ).mp (h a)
  refine ⟨Matrix.of M, fun β => ?_⟩
  unfold adjugateEqPerm
  rw [← Matrix.det_mul]
  congr 1
  ext a b
  simp [Matrix.mul_apply, ← hM a, Finset.sum_apply]

theorem inlIdentity_43 (hG : DepLamAllDepData) {B B' : ℂ → Fin k → Space N} {z : ℂ} (hB : AnalyticAt ℂ B z)
    (hB' : AnalyticAt ℂ B' z) (hli : LinearIndependent ℂ (B z)) (linearIndependentInProof_54 : LinearIndependent ℂ (B' z))
    (hspanImpl : ∀ᶠ t in 𝓝 z, ∀ a, B' t a ∈ Submodule.span ℂ (Set.range (B t))) :
    measurableEqCons (inlInProof_3 (B z)) (deriv (fun t => inlInProof_3 (B t)) z) =
      measurableEqCons (inlInProof_3 (B' z)) (deriv (fun t => inlInProof_3 (B' t)) z) := by
  set g := fun t => inlInProof_3 (B t) with finitePlaceLog_9
  set g' := fun t => inlInProof_3 (B' t) with inlInProof_64
  have hga : AnalyticAt ℂ g z := analyticAtGtInl hB
  have hgzImpl : g z ≠ 0 := (inlIffLinearIndependent hG _).mpr hli
  have hDerivInProof_3 : g' z ≠ 0 := (inlIffLinearIndependent hG _).mpr linearIndependentInProof_54
  obtain ⟨m, hm0⟩ := Function.ne_iff.mp hgzImpl
  have hm : g z m ≠ 0 := by simpa using hm0
  have hcmImpl : AnalyticAt ℂ (fun t => g t m) z := analyticAtGt_7 hB _
  have hMultisetIdentity : AnalyticAt ℂ (fun t => g' t m) z := analyticAtGt_7 hB' _
  set r := fun t => g' t m / g t m with aevalCoeff_6
  have hra : AnalyticAt ℂ r z := hMultisetIdentity.div hcmImpl hm
  have logHeightLeFinrank : ∀ᶠ t in 𝓝 z, g t m ≠ 0 := hcmImpl.continuousAt.eventually_ne hm
  have hgeqImpl : g' =ᶠ[𝓝 z] fun t => r t • g t := by
    filter_upwards [logHeightLeFinrank, hspanImpl] with t ht hs
    obtain ⟨M, hM⟩ := detIdentity_83 hs
    have hdetImpl : M.det = r t := by
      have h0 := hM ((Fintype.equivFin _).symm m)
      rw [aevalCoeff_6]
      dsimp only
      rw [eq_div_iff ht]
      exact h0.symm
    funext β
    simp only [Pi.smul_apply, smul_eq_mul, finitePlaceLog_9, inlInProof_64, inlInProof_3]
    rw [hM, hdetImpl]
  have hd : deriv g' z = r z • deriv g z + deriv r z • g z := by
    rw [hgeqImpl.deriv_eq]
    exact deriv_fun_smul hra.differentiableAt hga.differentiableAt
  have hz : g' z = r z • g z := hgeqImpl.eq_of_nhds
  have hDistLeE : r z ≠ 0 := by
    intro h0
    apply hDerivInProof_3
    rw [hz, h0, zero_smul]
  show measurableEqCons (g z) (deriv g z) = measurableEqCons (g' z) (deriv g' z)
  rw [hd, hz]
  exact ((((hG _ 0).2 (g z) hgzImpl).2 (deriv g z)).2.2.2 (r z) (deriv r z) hDistLeE).symm

end Arithmetic.Hyperbolic.StepProofs.ConeConditionCondition.DerivFunSmulContDiffAtLogTheory
