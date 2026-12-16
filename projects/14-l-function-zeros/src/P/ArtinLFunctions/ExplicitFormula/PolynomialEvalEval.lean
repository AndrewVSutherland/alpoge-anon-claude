module

public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.DiscreteSubset

@[expose] public section

namespace ArtinLSeries.MemSphereIffNormDiffContOnClTheory

open Filter Topology

namespace NcardDiffSingletonOfMemFiniteSdiffTheory

def polynomialEvalEval (c : ℂ) (h : ℂ → ℂ) : Set ℂ := {z | ‖z - c‖ ≤ 7 / 4 ∧ h z = 0}

theorem isCompactMetric {h : ℂ → ℂ} {c : ℂ} (hh : Differentiable ℂ h) (hc : h c ≠ 0) :
    (polynomialEvalEval c h).Finite := by
  have hK : IsCompact (Metric.closedBall c (7 / 4)) := isCompact_closedBall c _
  have hU : AnalyticOnNhd ℂ h (Metric.closedBall c (7 / 4)) := fun z _ => hh.analyticAt z
  have hconn : IsConnected (Metric.closedBall c (7 / 4 : ℝ)) :=
    (convex_closedBall c _).isConnected (Metric.nonempty_closedBall.mpr (by norm_num))
  have hs := hU.preimage_zero_mem_codiscreteWithin hc
    (Metric.mem_closedBall_self (by norm_num)) hconn
  refine (hK.finite_sdiff_of_mem_codiscreteWithin hs).subset ?_
  rintro z ⟨hz, hz0Impl⟩
  refine ⟨?_, by simp [hz0Impl]⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact hz

theorem analyticOrderAtNeTop {h : ℂ → ℂ} (hh : Differentiable ℂ h) (w : ℂ) (hw : h w ≠ 0)
    (z : ℂ) : analyticOrderAt h z ≠ ⊤ := by
  intro htop
  have h0 : h =ᶠ[𝓝 z] 0 := analyticOrderAt_eq_top.mp htop
  have hU : AnalyticOnNhd ℂ h Set.univ := fun x _ => hh.analyticAt x
  exact hw (hU.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ z) h0 (Set.mem_univ w))

theorem powIdentity_475 {h : ℂ → ℂ} {c ρ : ℂ} (hh : Differentiable ℂ h) (hc : h c ≠ 0) :
    ∃ (m : ℕ) (g : ℂ → ℂ), Differentiable ℂ g ∧ g ρ ≠ 0 ∧
      (∀ z, z ≠ ρ → (g z = 0 ↔ h z = 0)) ∧ ∀ z, h z = (z - ρ) ^ m * g z := by
  set m := analyticOrderNatAt h ρ
  obtain ⟨g₀, hg₀, hDifferentiable, hfg⟩ :=
    (hh.analyticAt ρ).analyticOrderAt_ne_top.mp (analyticOrderAtNeTop hh c hc ρ)
  classical
  let g : ℂ → ℂ := fun z => if z = ρ then g₀ ρ else h z / (z - ρ) ^ m
  have hPowIdentity_221 : ∀ z, z ≠ ρ → g z = h z / (z - ρ) ^ m := fun z hz => by simp [g, hz]
  have hpowImpl : ∀ z, z ≠ ρ → (z - ρ) ^ m ≠ 0 := fun z hz => pow_ne_zero _ (sub_ne_zero.mpr hz)
  refine ⟨m, g, fun z => ?_, by simp [g, hDifferentiable], fun z hz => ?_, fun z => ?_⟩
  · by_cases hz : z = ρ
    · subst hz
      have heq : g =ᶠ[𝓝 z] g₀ := by
        filter_upwards [hfg] with w hw
        by_cases hwz : w = z
        · subst hwz
          simp [g]
        · rw [hPowIdentity_221 w hwz, hw, smul_eq_mul, mul_div_cancel_left₀ _ (hpowImpl w hwz)]
      exact hg₀.differentiableAt.congr_of_eventuallyEq heq
    · have heq : g =ᶠ[𝓝 z] fun w => h w / (w - ρ) ^ m := by
        filter_upwards [eventually_ne_nhds hz] with w hw
        exact hPowIdentity_221 w hw
      exact ((hh z).div ((differentiableAt_id.sub_const ρ).pow m)
        (hpowImpl z hz)).congr_of_eventuallyEq heq
  · rw [hPowIdentity_221 z hz, div_eq_zero_iff]
    exact ⟨fun h' => h'.resolve_right (hpowImpl z hz), Or.inl⟩
  · by_cases hz : z = ρ
    · subst hz
      have h0 := hfg.self_of_nhds
      simp only [smul_eq_mul] at h0
      rw [h0, show g z = g₀ z by simp [g]]
    · rw [hPowIdentity_221 z hz, mul_div_cancel₀ _ (hpowImpl z hz)]

theorem prodDistinct_8 (k : ℕ) : ∀ (h : ℂ → ℂ) (c : ℂ), Differentiable ℂ h → h c ≠ 0 →
    (polynomialEvalEval c h).ncard = k →
    ∃ (n : ℕ) (ρ : Fin n → ℂ) (g : ℂ → ℂ), (∀ i, ‖ρ i - c‖ ≤ 7 / 4) ∧ Differentiable ℂ g ∧
      (∀ z, ‖z - c‖ ≤ 7 / 4 → g z ≠ 0) ∧ ∀ z, h z = (∏ i, (z - ρ i)) * g z := by
  induction k with
  | zero =>
    intro h c hh hc hk
    have hempty : polynomialEvalEval c h = ∅ :=
      (Set.ncard_eq_zero (isCompactMetric hh hc)).mp hk
    refine ⟨0, Fin.elim0, h, fun i => i.elim0, hh, fun z hz h0 => ?_, fun z => by simp⟩
    have hmem : z ∈ polynomialEvalEval c h := ⟨hz, h0⟩
    rw [hempty] at hmem
    exact hmem
  | succ k ih =>
    intro h c hh hc hk
    have hfin := isCompactMetric hh hc
    obtain ⟨ρ, hρ⟩ := Set.nonempty_of_ncard_ne_zero (by rw [hk]; exact Nat.succ_ne_zero k)
    have continuousInProof_99 : ρ ≠ c := fun continuousInProof_99 => hc (continuousInProof_99 ▸ hρ.2)
    obtain ⟨m, g, hg, hNatAbsEqBy, hgzImpl, hMulEqOne_3⟩ := powIdentity_475 (ρ := ρ) hh hc
    have hgcImpl : g c ≠ 0 := fun h0 => hc ((hgzImpl c continuousInProof_99.symm).mp h0)
    have hsetImpl : polynomialEvalEval c g = polynomialEvalEval c h \ {ρ} := by
      ext z
      by_cases hz : z = ρ
      · subst hz
        simp [polynomialEvalEval, hNatAbsEqBy]
      · simp [polynomialEvalEval, hz, hgzImpl z hz]
    have hKLeG : (polynomialEvalEval c g).ncard = k := by
      have := hfin.to_subtype
      rw [hsetImpl, Set.ncard_diff_singleton_of_mem hρ, hk]
      rfl
    obtain ⟨n, mvPolynomialInProof_19, g', hLogEqS, hg', hMvPolynomialHg, hgg'⟩ := ih g c hg hgcImpl hKLeG
    refine ⟨m + n, Fin.append (fun _ : Fin m => ρ) mvPolynomialInProof_19, g', ?_, hg', hMvPolynomialHg, fun z => ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_)
      · simpa [Fin.append_left] using hρ.1
      · simpa [Fin.append_right] using hLogEqS i
    · rw [hMulEqOne_3 z, hgg' z, Fin.prod_univ_add]
      simp only [Fin.append_left, Fin.append_right, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      ring

end NcardDiffSingletonOfMemFiniteSdiffTheory

theorem aevalAevalEqEvalEval (f : ℂ → ℂ) (c : ℂ) (hf : Differentiable ℂ f) (hc : f c ≠ 0) :
    ∃ (n : ℕ) (ρ : Fin n → ℂ) (g : ℂ → ℂ), (∀ i, ‖ρ i - c‖ ≤ 7 / 4) ∧ Differentiable ℂ g ∧
      (∀ z, ‖z - c‖ ≤ 7 / 4 → g z ≠ 0) ∧ ∀ z, f z = (∏ i, (z - ρ i)) * g z :=
  NcardDiffSingletonOfMemFiniteSdiffTheory.prodDistinct_8 _ f c hf hc rfl

end ArtinLSeries.MemSphereIffNormDiffContOnClTheory
