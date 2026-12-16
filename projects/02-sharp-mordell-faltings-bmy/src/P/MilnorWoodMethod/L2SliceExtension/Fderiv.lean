import P.MilnorWoodMethod.L2SliceExtension.DensityProject

noncomputable section

namespace Arithmetic.MilnorWood.L2Extension

open Hyperbolic (SpaceContDiffAtCondition SpaceIsOpenCondition SpaceContDiffCondition SpaceIsOpenCondition_2)

section
open Hyperbolic
open scoped ContDiff

theorem contDiffDetIdentity (m : ℕ) {k : WithTop ℕ∞} : ContDiff ℝ k (detIdentity : Space m → ℝ) := by
  have h : (detIdentity : Space m → ℝ) = fun z => ∑ i, ‖z i‖ ^ 2 := rfl
  rw [h]
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

theorem detIdentityNonneg_10 {m : ℕ} (w : Space m) : 0 ≤ detIdentity w :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem derivEqAdd_3 (δ : ℝ) :
    deriv (fun t : ℝ => Real.log (δ + t)) = fun t => (δ + t)⁻¹ := by
  funext t
  rw [deriv_comp_const_add Real.log δ t, Real.deriv_log]

theorem derivEqPow_3 (δ t : ℝ) (h : δ + t ≠ 0) :
    deriv (deriv (fun t : ℝ => Real.log (δ + t))) t = -((δ + t) ^ 2)⁻¹ := by
  rw [derivEqAdd_3]
  have h2 : HasDerivAt (fun s : ℝ => (δ + s)⁻¹) (-1 / (δ + t) ^ 2) t :=
    ((hasDerivAt_id' t).const_add δ).inv h
  rw [h2.deriv]
  ring

theorem starLeDetIdentity_3 {m : ℕ} (w u : Space m) :
    ‖star w ⬝ᵥ u‖ ^ 2 ≤ detIdentity w * detIdentity u := by
  have h1 : ‖star w ⬝ᵥ u‖ ≤ ∑ i, ‖w i‖ * ‖u i‖ := by
    unfold dotProduct
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp
  calc ‖star w ⬝ᵥ u‖ ^ 2 ≤ (∑ i, ‖w i‖ * ‖u i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ i, ‖w i‖ ^ 2) * ∑ i, ‖u i‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem contDiffAtEqDetIdentity (hL : SpaceContDiffAtCondition) {n m : ℕ} (δ : ℝ) (hδ : 0 < δ) (g : Space n → Space m)
    (y : Space n) (hg : AnalyticAt ℂ g y) :
    ContDiffAt ℝ ∞ (fun z => Real.log (δ + detIdentity (g z))) y ∧ ∀ v,
      fderivInProof (fun z => Real.log (δ + detIdentity (g z))) y v =
        detIdentity (fderiv ℂ g y v) / (δ + detIdentity (g y)) -
          ‖star (g y) ⬝ᵥ fderiv ℂ g y v‖ ^ 2 / (δ + detIdentity (g y)) ^ 2 := by
  have hpos : ∀ w : Space m, δ + detIdentity w ≠ 0 := fun w => by
    have := detIdentityNonneg_10 w
    exact ne_of_gt (by linarith)
  have hCLeHi : ∀ (k : WithTop ℕ∞) (s : ℝ), δ + s ≠ 0 →
      ContDiffAt ℝ k (fun t : ℝ => Real.log (δ + t)) s := fun k s hs =>
    (contDiffAt_const.add contDiffAt_id).log hs
  have hF : ∀ (k : WithTop ℕ∞) (w : Space m),
      ContDiffAt ℝ k (fun w : Space m => Real.log (δ + detIdentity w)) w := fun k w =>
    (contDiffAt_const.add (contDiffDetIdentity m).contDiffAt).log (hpos w)
  have hcomp : (fun z => Real.log (δ + detIdentity (g z))) =
      (fun w : Space m => Real.log (δ + detIdentity w)) ∘ g := rfl
  constructor
  · have hMulBound_24 : ContDiffAt ℝ ∞ g y := hg.contDiffAt.restrict_scalars ℝ
    exact (hF ∞ (g y)).comp y hMulBound_24
  · intro v
    rw [hcomp, hL.2.1 (Space n) (Space m) _ g y v (hF 2 (g y)) hg]
    have h3 := hL.2.2.1 (Space m) (fun t : ℝ => Real.log (δ + t)) detIdentity (g y) (fderiv ℂ g y v)
      ((contDiffDetIdentity m).contDiffAt) (hCLeHi 2 _ (hpos (g y)))
    have h4 := hL.2.2.2 m (g y) (fderiv ℂ g y v)
    have h5 : (fun w : Space m => Real.log (δ + detIdentity w)) =
        (fun t : ℝ => Real.log (δ + t)) ∘ detIdentity := rfl
    rw [h5, h3, derivEqPow_3 δ _ (hpos (g y)), derivEqAdd_3, h4.1, h4.2]
    ring

theorem contDiffAtLeFderiv (hL : SpaceContDiffAtCondition) {n : ℕ} (δ : ℝ) (hδ : 0 < δ) {ι : Type} [Fintype ι]
    (G : Space n → ι → ℂ) (y : Space n) (hG : ∀ i, AnalyticAt ℂ (fun z => G z i) y) :
    ContDiffAt ℝ ∞ (fun z => Real.log (δ + detIdentity (G z))) y ∧
      ∀ v, 0 ≤ fderivInProof (fun z => Real.log (δ + detIdentity (G z))) y v := by
  set e := Fintype.equivFin ι
  set g : Space n → Space (Fintype.card ι) := fun z k => G z (e.symm k) with hgdef
  have hg : AnalyticAt ℂ g y := AnalyticAt.pi fun k => hG (e.symm k)
  have hsum : (fun z => Real.log (δ + detIdentity (G z))) = fun z => Real.log (δ + detIdentity (g z)) := by
    funext z
    congr 2
    exact Fintype.sum_equiv e _ _ fun i => by simp [hgdef]
  rw [hsum]
  obtain ⟨h1, h2⟩ := contDiffAtEqDetIdentity hL δ hδ g y hg
  refine ⟨h1, fun v => ?_⟩
  rw [h2 v]
  have hN := detIdentityNonneg_10 (g y)
  have hU := detIdentityNonneg_10 (fderiv ℂ g y v)
  have hcs := starLeDetIdentity_3 (g y) (fderiv ℂ g y v)
  have hD : 0 < δ + detIdentity (g y) := by linarith
  rw [sub_nonneg, div_le_div_iff₀ (by positivity) hD]
  have hs : ‖star (g y) ⬝ᵥ fderiv ℂ g y v‖ ^ 2 ≤ (δ + detIdentity (g y)) * detIdentity (fderiv ℂ g y v) := by
    nlinarith
  calc ‖star (g y) ⬝ᵥ fderiv ℂ g y v‖ ^ 2 * (δ + detIdentity (g y))
      ≤ (δ + detIdentity (g y)) * detIdentity (fderiv ℂ g y v) * (δ + detIdentity (g y)) :=
        mul_le_mul_of_nonneg_right hs hD.le
    _ = detIdentity (fderiv ℂ g y v) * (δ + detIdentity (g y)) ^ 2 := by ring

theorem contDiffAtEqFderiv_3 (hL : SpaceContDiffAtCondition) {n : ℕ} (δ : ℝ) (hδ : 0 < δ) (l : Space n → ℂ)
    (y : Space n) (hl : AnalyticAt ℂ l y) :
    ContDiffAt ℝ ∞ (fun z => Real.log (δ + ‖l z‖ ^ 2)) y ∧ ∀ v,
      fderivInProof (fun z => Real.log (δ + ‖l z‖ ^ 2)) y v =
        δ * ‖fderiv ℂ l y v‖ ^ 2 / (δ + ‖l y‖ ^ 2) ^ 2 := by
  set g : Space n → Space 1 := fun z _ => l z with hgdef
  have hg : AnalyticAt ℂ g y := AnalyticAt.pi fun _ => hl
  have hn : ∀ z, detIdentity (g z) = ‖l z‖ ^ 2 := fun z => by simp [detIdentity, hgdef]
  have hsum : (fun z => Real.log (δ + ‖l z‖ ^ 2)) = fun z => Real.log (δ + detIdentity (g z)) := by
    funext z
    rw [hn]
  have hd : fderiv ℂ g y = ContinuousLinearMap.pi fun _ => fderiv ℂ l y :=
    fderiv_pi fun _ => hl.differentiableAt
  rw [hsum]
  obtain ⟨h1, h2⟩ := contDiffAtEqDetIdentity hL δ hδ g y hg
  refine ⟨h1, fun v => ?_⟩
  rw [h2 v, hn, hd]
  have hD : 0 < δ + ‖l y‖ ^ 2 := by positivity
  simp only [detIdentity, dotProduct, Fin.sum_univ_one, ContinuousLinearMap.pi_apply, Pi.star_apply,
    hgdef, norm_mul, norm_star, mul_pow]
  field_simp
  ring

end

theorem fderivInProof_8 : ArithmeticCondition_505 := by
  intro K n y δ hδ
  exact ⟨fun ι _ G hG => contDiffAtLeFderiv K.fderivInProof δ hδ G y hG,
    fun l hl => contDiffAtEqFderiv_3 K.fderivInProof δ hδ l y hl⟩

end Arithmetic.MilnorWood.L2Extension
