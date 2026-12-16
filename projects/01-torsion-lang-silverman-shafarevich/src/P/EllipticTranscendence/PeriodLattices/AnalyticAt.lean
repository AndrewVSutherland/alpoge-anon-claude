import Mathlib
import P.EllipticTranscendence.PeriodLattices.BinaryPolynomial

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.P

open Filter Topology

noncomputable section

namespace ExistsEventuallyEqPowSmulNonzeroTheory

def analyticAtInProof_5 (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) : idealMvPowerSeries := ⟨((g : ℂ → ℂ) : EvalEvalCondition), g, hg, rfl⟩

theorem germCoeEqEq (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) : instMulIdentityCard (analyticAtInProof_5 g hg) =ᶠ[𝓝 0] g :=
  Germ.coe_eq.mp (fIdentity_10 (analyticAtInProof_5 g hg))

theorem analyticAtIdentity_7 (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) : ev (analyticAtInProof_5 g hg) = g 0 := rfl

theorem germValueRingHomEq (f : idealMvPowerSeries) : ev f = instMulIdentityCard f 0 := by
  show Germ.valueRingHom (f : EvalEvalCondition) = instMulIdentityCard f 0
  rw [← fIdentity_10 f]
  rfl

theorem idealBound_2 (f : idealMvPowerSeries) : ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ instMulIdentityCard f =ᶠ[𝓝 0] g ∧ g 0 = ev f := by
  obtain ⟨g, hg, h⟩ := analyticAtIdentity_2 f
  exact ⟨g, hg, h, by rw [germValueRingHomEq]; exact h.eq_of_nhds.symm⟩

theorem fEqZero_26 (f : idealMvPowerSeries) (h : instMulIdentityCard f =ᶠ[𝓝 0] 0) : f = 0 := by
  apply Subtype.ext
  rw [← fIdentity_10 f]
  exact Germ.coe_eq.mpr h

theorem valueEqZero_739 (f : idealMvPowerSeries) (hf : f ≠ 0) (g : ℂ → ℂ) (hg : instMulIdentityCard f =ᶠ[𝓝 0] g) :
    ¬ ∀ᶠ z in 𝓝 (0 : ℂ), g z = 0 := by
  intro hz
  apply hf
  apply fEqZero_26
  filter_upwards [hg, hz] with s a b
  rw [Pi.zero_apply, a, b]

theorem powIdentity_143 (e : ℕ+) (y : idealMvPowerSeries) : instMulIdentityCard (hasDerivAtEqEta e y) =ᶠ[𝓝 0] fun s => instMulIdentityCard y (s ^ (e : ℕ)) := by
  apply Germ.coe_eq.mp
  rw [fIdentity_10]
  show toFunCompTendsto e (y : EvalEvalCondition) = _
  rw [← fIdentity_10 y]
  rfl

theorem tendstoGtPow (N : ℕ) (hN : N ≠ 0) : Tendsto (fun s : ℂ => s ^ N) (𝓝 0) (𝓝 0) := by
  have h : Tendsto (fun s : ℂ => s ^ N) (𝓝 0) (𝓝 ((0 : ℂ) ^ N)) := (continuous_pow N).tendsto 0
  rwa [zero_pow hN] at h

theorem analyticAtGtPow_4 (w : ℂ → ℂ) (hw : AnalyticAt ℂ w 0) (k : ℕ) (hk : k ≠ 0) :
    AnalyticAt ℂ (fun s => w (s ^ k)) 0 :=
  hw.comp_of_eq (analyticAt_id.pow k) (by simp [hk])

theorem sIdentity_4 (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) (h0 : g 0 ≠ 0) (k : ℕ) (hk : k ≠ 0) :
    ∃ w : ℂ → ℂ, AnalyticAt ℂ w 0 ∧ w 0 ≠ 0 ∧ ∀ s, w s ^ k = g s := by
  have key : ∀ s, (g 0 ^ ((k : ℂ)⁻¹) * (g s / g 0) ^ ((k : ℂ)⁻¹)) ^ k = g s := by
    intro s
    rw [mul_pow, Complex.cpow_nat_inv_pow _ hk, Complex.cpow_nat_inv_pow _ hk]
    field_simp
  refine ⟨fun s => g 0 ^ ((k : ℂ)⁻¹) * (g s / g 0) ^ ((k : ℂ)⁻¹), ?_, ?_, key⟩
  · apply analyticAt_const.mul
    apply AnalyticAt.cpow (hg.div analyticAt_const h0) analyticAt_const
    show g 0 / g 0 ∈ Complex.slitPlane
    rw [div_self h0]
    exact Complex.one_mem_slitPlane
  · intro hz
    apply h0
    rw [← key 0]
    simp only at hz
    rw [hz, zero_pow hk]

theorem analyticAtEqPow_2 (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) (h0 : g 0 = 0) (k : ℕ)
    (hk : k ≠ 0) :
    ∃ y : ℂ → ℂ, AnalyticAt ℂ y 0 ∧ y 0 = 0 ∧ ∀ᶠ s in 𝓝 0, y s ^ k = g (s ^ k) := by
  have hT := tendstoGtPow k hk
  by_cases hz : ∀ᶠ z in 𝓝 (0 : ℂ), g z = 0
  · refine ⟨fun _ => 0, analyticAt_const, rfl, ?_⟩
    filter_upwards [hT.eventually hz] with s hs
    rw [hs, zero_pow hk]
  · obtain ⟨j, w, hw, hw0, hEvalEqZero⟩ := hg.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hz
    have hj : j ≠ 0 := by
      rintro rfl
      have h1 := hEvalEqZero.self_of_nhds
      rw [h0, sub_zero, pow_zero, one_smul] at h1
      exact hw0 h1.symm
    obtain ⟨r, hr, -, hrk⟩ := sIdentity_4 _ (analyticAtGtPow_4 w hw k hk)
      (by simpa [zero_pow hk] using hw0) k hk
    refine ⟨fun s => s ^ j * r s, (analyticAt_id.pow j).mul hr, by simp [hj], ?_⟩
    filter_upwards [hT.eventually hEvalEqZero] with s hs
    rw [hs, mul_pow, hrk s]
    simp only [sub_zero, smul_eq_mul]
    ring

theorem analyticAtEqDeriv_3 (h : ℂ → ℂ) (hh : AnalyticAt ℂ h 0) (h0 : h 0 = 0)
    (hNeInProof : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), h z = 0) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ H 0 = 0 ∧ deriv H 0 ≠ 0 ∧
      ∀ᶠ s in 𝓝 0, h s = H s ^ n := by
  obtain ⟨n, u, hu, hu0, logHeightInProof_13⟩ := hh.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hNeInProof
  have hn : n ≠ 0 := by
    rintro rfl
    have h1 := logHeightInProof_13.self_of_nhds
    rw [h0, sub_zero, pow_zero, one_smul] at h1
    exact hu0 h1.symm
  obtain ⟨v, hvImpl, hv0Impl, submoduleZMod_125⟩ := sIdentity_4 u hu hu0 n hn
  refine ⟨n, hn, fun s => s * v s, analyticAt_id.mul hvImpl, by simp, ?_, ?_⟩
  · have hd : HasDerivAt (fun s => s * v s) (1 * v 0 + 0 * deriv v 0) 0 :=
      (hasDerivAt_id' (0 : ℂ)).mul hvImpl.differentiableAt.hasDerivAt
    rw [hd.deriv]
    simpa using hv0Impl
  · filter_upwards [logHeightInProof_13] with s hs
    rw [hs, mul_pow, submoduleZMod_125 s]
    simp only [sub_zero, smul_eq_mul]

theorem matrixEqMul_5 (H : ℂ → ℂ) (hH : AnalyticAt ℂ H 0) (h0 : H 0 = 0) (hd : deriv H 0 ≠ 0) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ G 0 = 0 ∧ ∀ᶠ s in 𝓝 0, H (G s) = s := by
  have hA := hH.analyticAt_localInverse hd
  have hI : hH.hasStrictDerivAt.localInverse H (deriv H 0) 0 hd (H 0) = 0 :=
    HasStrictFDerivAt.localInverse_apply_image ..
  have hR := hH.hasStrictDerivAt.eventually_right_inverse hd
  rw [h0] at hA hI hR
  exact ⟨_, hA, hI, hR⟩

theorem analyticAtEqPow (h g : ℂ → ℂ) (hh : AnalyticAt ℂ h 0) (hg : AnalyticAt ℂ g 0) (h0 : h 0 = 0)
    (g0Impl : g 0 = 0) (hNeInProof : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), h z = 0) :
    ∃ m : ℕ+, ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ 0 ∧ ψ 0 = 0 ∧
      ∀ᶠ s in 𝓝 0, h (ψ s) = g (s ^ (m : ℕ)) := by
  obtain ⟨n, hn, H, hH, hH0, differentiableOnBall_4, logDiscr_6⟩ := analyticAtEqDeriv_3 h hh h0 hNeInProof
  obtain ⟨G, hG, hG0Impl, hHG⟩ := matrixEqMul_5 H hH hH0 differentiableOnBall_4
  obtain ⟨y, hy, hy0, hynImpl⟩ := analyticAtEqPow_2 g hg g0Impl n hn
  have polynomialEval_19 : AnalyticAt ℂ (fun s => G (y s)) 0 := hG.comp_of_eq hy hy0
  have hAnalyticAt_3 : G (y 0) = 0 := by rw [hy0, hG0Impl]
  refine ⟨⟨n, Nat.pos_of_ne_zero hn⟩, fun s => G (y s), polynomialEval_19, hAnalyticAt_3, ?_⟩
  have hyT : Tendsto y (𝓝 0) (𝓝 0) := by
    have h1 := hy.continuousAt.tendsto
    rwa [hy0] at h1
  have hGT : Tendsto (fun s => G (y s)) (𝓝 0) (𝓝 0) := by
    have h1 := polynomialEval_19.continuousAt.tendsto
    rwa [hAnalyticAt_3] at h1
  filter_upwards [hGT.eventually logDiscr_6, hyT.eventually hHG, hynImpl] with s h1 h2 h3
  show h (G (y s)) = g (s ^ n)
  rw [h1, h2, h3]

end ExistsEventuallyEqPowSmulNonzeroTheory

theorem hhIdealBound : GermCondition_9 := by
  intro h y hNeInProof logHeightLeFinrank analyticAtInProof_81
  obtain ⟨h', hh', hfh, listHeightLog⟩ := ExistsEventuallyEqPowSmulNonzeroTheory.idealBound_2 h
  obtain ⟨y', hy', hfy, hy0⟩ := ExistsEventuallyEqPowSmulNonzeroTheory.idealBound_2 y
  obtain ⟨m, ψ, hψ, finsuppSingle_54, hcomp⟩ := ExistsEventuallyEqPowSmulNonzeroTheory.analyticAtEqPow h' y' hh' hy' (listHeightLog.trans logHeightLeFinrank)
    (hy0.trans analyticAtInProof_81) (ExistsEventuallyEqPowSmulNonzeroTheory.valueEqZero_739 h hNeInProof h' hfh)
  refine ⟨m, ExistsEventuallyEqPowSmulNonzeroTheory.analyticAtInProof_5 ψ hψ, (ExistsEventuallyEqPowSmulNonzeroTheory.analyticAtIdentity_7 ψ hψ).trans finsuppSingle_54, ?_⟩
  have hUnionIdentity_2 := ExistsEventuallyEqPowSmulNonzeroTheory.germCoeEqEq ψ hψ
  have hT : Tendsto (instMulIdentityCard (ExistsEventuallyEqPowSmulNonzeroTheory.analyticAtInProof_5 ψ hψ)) (𝓝 0) (𝓝 0) := by
    have h1 := Tendsto.congr' hUnionIdentity_2.symm hψ.continuousAt.tendsto
    rwa [finsuppSingle_54] at h1
  filter_upwards [hT.eventually hfh, hUnionIdentity_2, hcomp, ExistsEventuallyEqPowSmulNonzeroTheory.powIdentity_143 m y,
    (ExistsEventuallyEqPowSmulNonzeroTheory.tendstoGtPow (m : ℕ) (PNat.ne_zero m)).eventually hfy] with s a b c d e
  rw [a, b, c, d, e]

end

end JInvariantUnlikelyIntersections.P
