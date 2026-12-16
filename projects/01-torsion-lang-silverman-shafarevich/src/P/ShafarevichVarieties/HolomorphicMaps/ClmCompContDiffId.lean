import P.ShafarevichVarieties.HarmonicForms.ContDiffAtPull

set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped ContDiff
namespace ProjectiveVarieties.Hodge.submoduleMatrix_9
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : NormedAddCommGroupNormedSpaceCond n V)
theorem contDiffInProof_15 : ContDiff ℝ ∞ (normLeSingle : (E n →L[ℝ] E n) → _) :=
  (contDiff_id.add (contDiff_const.clm_comp (contDiff_id.clm_comp contDiff_const))).const_smul (1 / 2 : ℝ)
theorem term (ζ : E n →L[ℝ] ℂ) (a : V →L[ℂ] V) : ContDiff ℝ ∞ fun X : E n →L[ℝ] E n => G.e (ζ ∘L normLeSingle X) * a :=
  ((G.e.contDiff.mul (contDiff_const (c := a))).restrict_scalars ℝ).comp (contDiff_const.clm_comp contDiffInProof_15)
theorem contDiffInProof_3 : ContDiff ℝ ∞ G.flipCondition := ContDiff.sum fun _ _ => term G _ _
theorem contDiffInProof_10 : ContDiff ℝ ∞ G.flipCondition_2 := (ContDiff.sum fun _ _ => term G _ _).neg
theorem contDiffInProof_6 : ContDiff ℝ ∞ G.lieLeNorm :=
  (G.i.contDiff.sub ((G.i.contDiff.comp (contDiff_id.const_smul Complex.I)).const_smul Complex.I)).const_smul (1 / 2 : ℂ)
theorem fderivIdentity_3 {W : E n → E n} {y : E n} (h : ContDiffAt ℝ ∞ W y) : ContDiffAt ℝ ∞ (fderiv ℝ W) y := h.fderiv_right (by simp)
theorem unfoldFderivEqEq_2 {X Y : E n →L[ℝ] E n} (h : normLeSingle X = normLeSingle Y) : G.flipCondition X = G.flipCondition Y ∧ G.flipCondition_2 X = G.flipCondition_2 Y := by
  unfold NormedAddCommGroupNormedSpaceCond.flipCondition NormedAddCommGroupNormedSpaceCond.flipCondition_2
  rw [h]
  exact ⟨rfl, rfl⟩
theorem unfoldFderivEqEq {f f' : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] f') : G.linearEquivOfLinearMap f y = G.linearEquivOfLinearMap f' y := by
  unfold NormedAddCommGroupNormedSpaceCond.linearEquivOfLinearMap isPullbackSpec
  rw [h.fderiv_eq]
end ProjectiveVarieties.Hodge.submoduleMatrix_9
