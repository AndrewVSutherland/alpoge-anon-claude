import P.MilnorWoodMethod.LaurentPlaneModels.ContinuousOnGtUniv
import P.MilnorWoodMethod.LaurentPlaneModels.NormStrictBound

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PointedCurveAlgebra
open GenusImpl

variable {B : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ} {φ f : B} {b : Fin k → B} {u : ComputableIrreducibleCondition k d} {x : ℂ × ℂ → B →ₐ[ℂ] ℂ}

theorem CommGroupTopologicalSpaceOpenData.ballIdentity_3 (H : CommGroupTopologicalSpaceOpenData φ f b u x) {β : ℂ} {p p' : B →ₐ[ℂ] ℂ} (hp : p ∈ pts φ β) (hp' : p' ∈ pts φ β)
    (hNeInProof : p ≠ p') (h : Fin k → B) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ w w' : B →ₐ[ℂ] ℂ, w' φ = w φ ∧
      (w φ, w f) ∈ u.aevalEqAlgebraMap (ball β r \ {β}) ∧ (w' φ, w' f) ∈ u.aevalEqAlgebraMap (ball β r \ {β}) ∧
      (w' φ, w' f) ∉ connectedComponentIn (u.aevalEqAlgebraMap (ball β r \ {β})) (w φ, w f) ∧
      ∀ a, ‖w (h a) - p (h a)‖ < ε ∧ ‖w' (h a) - p' (h a)‖ < ε := by
  obtain ⟨y, hy, hy'⟩ := existsInductionOnEmpty ((H.finite β).subset (sdiff_subset (t := {p}))) (x := p) (by simp)
  have hδ : 0 < min ε (1 / 2) := lt_min hε one_half_pos
  have hlt : ∀ c : ℂ, ‖c - 1‖ < 1 / 2 → 1 / 2 < ‖c‖ := fun c hc => by
    have := norm_sub_norm_le (1 : ℂ) c
    rw [norm_one, norm_sub_rev] at this
    linarith
  let g : Option (Fin k) → B := fun o => o.elim y h
  obtain ⟨r₀, hr₀, hr⟩ := Metric.eventually_nhds_iff_ball.1
    ((H.basis.ptsStrictBound β (fun _ : Unit => y) one_half_pos).and
      ((H.basis.normStrictBound_6 H.pos (H.finite β) hp g hδ).and
        (H.basis.normStrictBound_6 H.pos (H.finite β) hp' g hδ)))
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r ⟨h₀, h₁⟩
  obtain ⟨T, hs, hT, hT'⟩ := ((H.cofinite.filter_mono (nhdsNE_le_cofinite β)).and
    ((eventually_nhdsWithin_of_eventually_nhds (eventually_mem_set.2 (ball_mem_nhds β h₀))).and
      eventually_mem_nhdsWithin)).exists
  obtain ⟨-, h₂, h₃⟩ := hr T (ball_subset_ball h₁.le hT)
  obtain ⟨w, rfl, hw⟩ := h₂ (H.ptsEqCard hs)
  obtain ⟨w', e, hw'⟩ := h₃ (H.ptsEqCard hs)
  have e : w' φ = w φ := e
  obtain ⟨hz, ez⟩ := H.univEqW_2 hs
  obtain ⟨hz', hBp⟩ := H.univEqW_2 (w := w') (e ▸ hs)
  have hm : (w φ, w f) ∈ u.aevalEqAlgebraMap (ball β r \ {β}) := ⟨⟨hT, hT'⟩, hz.2⟩
  refine ⟨w, w', e, hm, ⟨e ▸ ⟨hT, hT'⟩, hz'.2⟩, fun hc => ?_,
    fun a => ⟨(hw (some a)).trans_le (min_le_left _ _), (hw' (some a)).trans_le (min_le_left _ _)⟩⟩
  have hsub : connectedComponentIn (u.aevalEqAlgebraMap (ball β r \ {β})) (w φ, w f) ⊆ u.aevalEqAlgebraMap univ := fun z hz =>
    ⟨mem_univ _, (connectedComponentIn_subset _ _ hz).2⟩
  have h₄ : ‖w y - p y‖ < 1 / 2 := (hw none).trans_le (min_le_right _ _)
  have h₅ : ‖w' y - p' y‖ < 1 / 2 := (hw' none).trans_le (min_le_right _ _)
  rw [hy] at h₄
  rw [hy' p' ⟨hp', hNeInProof.symm⟩, sub_zero] at h₅
  obtain ⟨z, hz, ez⟩ := isPreconnected_connectedComponentIn.intermediate_value hc (mem_connectedComponentIn hm)
    ((H.continuousOnGtUniv y).norm.mono hsub) (show (1 / 2 : ℝ) ∈ _ from ⟨by simpa only [hBp] using h₅.le,
      by simpa only [ez] using (hlt _ h₄).le⟩)
  have ez : ‖x z y‖ = 1 / 2 := ez
  obtain ⟨q, hq, hq'⟩ := (hr z.1 (ball_subset_ball h₁.le (connectedComponentIn_subset _ _ hz).1.1)).1 (x z)
    (H.point z (hsub hz)).1
  have h₆ := hq' ()
  rcases eq_or_ne q p with rfl | hqp
  · exact (hlt _ (hy ▸ h₆)).ne' ez
  · rw [hy' q ⟨hq, hqp⟩, sub_zero] at h₆
    exact h₆.ne ez

end Arithmetic.MilnorWood.PointedCurveAlgebra
