module
public import P.SerreUniformityBounds.WeierstrassPFunction.FoundationsLemmas

@[expose] public section

namespace Corollaries

open PowerSeries Complex Filter Topology

open UpperHalfPlane hiding I
open scoped Manifold

private noncomputable def eisensteinSeriesOfComplex (z : ℂ) : ℂ := EisensteinSeries.E2 (ofComplex z)

private noncomputable def modularFormOfComplex (z : ℂ) : ℂ := ModularForm.E₄ (ofComplex z)

private noncomputable def modularFormOfComplex_2 (z : ℂ) : ℂ := ModularForm.E₆ (ofComplex z)

private lemma hasDerivAtOfComplex {F : ℍ → ℂ} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) {z : ℂ}
    (hz : 0 < z.im) :
    HasDerivAt (F ∘ ofComplex)
      (2 * Real.pi * I * Derivative.normalizedDerivOfComplex F (ofComplex z)) z := by
  have hd : DifferentiableAt ℂ (F ∘ ofComplex) z :=
    ((UpperHalfPlane.mdifferentiable_iff.mp hF) z hz).differentiableAt
      (isOpen_upperHalfPlaneSet.mem_nhds hz)
  convert hd.hasDerivAt using 1
  have h2 : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  simp only [Derivative.normalizedDerivOfComplex, ofComplex_apply_of_im_pos hz]
  field_simp

private lemma hasDerivAtInProof_17 {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt eisensteinSeriesOfComplex (2 * Real.pi * I * ((eisensteinSeriesOfComplex z ^ 2 - modularFormOfComplex z) / 12)) z := by
  have h := hasDerivAtOfComplex E2_mdifferentiable hz
  rw [Derivative.normalizedDerivOfComplex_E₂] at h
  have h' : HasDerivAt eisensteinSeriesOfComplex _ z := h
  refine h'.congr_deriv ?_
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.pow_apply, smul_eq_mul, eisensteinSeriesOfComplex, modularFormOfComplex]
  ring

private lemma hasDerivAtInProof_15 {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt modularFormOfComplex (2 * Real.pi * I * ((eisensteinSeriesOfComplex z * modularFormOfComplex z - modularFormOfComplex_2 z) / 3)) z := by
  have h := hasDerivAtOfComplex (F := ModularForm.E₄) ModularForm.E₄.holo' hz
  rw [Derivative.normalizedDerivOfComplex_E₄] at h
  have h' : HasDerivAt modularFormOfComplex _ z := h
  refine h'.congr_deriv ?_
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul, eisensteinSeriesOfComplex, modularFormOfComplex, modularFormOfComplex_2]
  ring

private lemma hasDerivAtInProof_16 {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt modularFormOfComplex_2 (2 * Real.pi * I * ((eisensteinSeriesOfComplex z * modularFormOfComplex_2 z - modularFormOfComplex z ^ 2) / 2)) z := by
  have h := hasDerivAtOfComplex (F := ModularForm.E₆) ModularForm.E₆.holo' hz
  rw [Derivative.normalizedDerivOfComplex_E₆] at h
  have h' : HasDerivAt modularFormOfComplex_2 _ z := h
  refine h'.congr_deriv ?_
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.pow_apply, Pi.mul_apply, smul_eq_mul, eisensteinSeriesOfComplex, modularFormOfComplex,
    modularFormOfComplex_2]
  ring

private lemma powNeZero_23 {z : ℂ} : modularFormOfComplex z ^ 3 - modularFormOfComplex_2 z ^ 2 ≠ 0 := by
  have h := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq (ofComplex z)
  have h0 := ModularForm.discriminant_ne_zero (ofComplex z)
  intro h1
  apply h0
  rw [h]
  simp only [modularFormOfComplex, modularFormOfComplex_2] at h1
  rw [h1, zero_div]



private noncomputable def corollariesInProof_401 (z : ℂ) : ℂ :=
  -1728 * (2 * Real.pi * I) * modularFormOfComplex z ^ 2 * modularFormOfComplex_2 z / (modularFormOfComplex z ^ 3 - modularFormOfComplex_2 z ^ 2)

private noncomputable def corollariesInProof_522 (z : ℂ) : ℂ :=
  -288 * (2 * Real.pi * I) ^ 2 * modularFormOfComplex z *
      (eisensteinSeriesOfComplex z * modularFormOfComplex z * modularFormOfComplex_2 z - 3 * modularFormOfComplex z ^ 3 - 4 * modularFormOfComplex_2 z ^ 2) /
    (modularFormOfComplex z ^ 3 - modularFormOfComplex_2 z ^ 2)

private noncomputable def corollariesInProof_532 (z : ℂ) : ℂ :=
  -24 * (2 * Real.pi * I) ^ 3 *
      (3 * eisensteinSeriesOfComplex z ^ 2 * modularFormOfComplex z ^ 2 * modularFormOfComplex_2 z - 18 * eisensteinSeriesOfComplex z * modularFormOfComplex z ^ 4 -
        24 * eisensteinSeriesOfComplex z * modularFormOfComplex z * modularFormOfComplex_2 z ^ 2 + 95 * modularFormOfComplex z ^ 3 * modularFormOfComplex_2 z +
        16 * modularFormOfComplex_2 z ^ 3) /
    (modularFormOfComplex z ^ 3 - modularFormOfComplex_2 z ^ 2)

private lemma powIdentity_804 :
    modularFormUpperHalfPlane = fun z ↦ 1728 * modularFormOfComplex z ^ 3 / (modularFormOfComplex z ^ 3 - modularFormOfComplex_2 z ^ 2) := rfl

private lemma hasDerivAtInProof_4 {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt modularFormUpperHalfPlane (corollariesInProof_401 z) z := by
  have h4 := hasDerivAtInProof_15 hz
  have h6Impl := hasDerivAtInProof_16 hz
  have hF := powNeZero_23 (z := z)
  rw [powIdentity_804]
  refine (((h4.pow 3).const_mul 1728).div ((h4.pow 3).sub (h6Impl.pow 2)) hF).congr_deriv ?_
  simp only [corollariesInProof_401, Pi.pow_apply, Pi.sub_apply]
  field_simp
  ring

private lemma hasDerivAtInProof_14 {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt corollariesInProof_401 (corollariesInProof_522 z) z := by
  have h4 := hasDerivAtInProof_15 hz
  have h6Impl := hasDerivAtInProof_16 hz
  have hF := powNeZero_23 (z := z)
  have e : corollariesInProof_401 = fun x ↦
      (-1728 * (2 * Real.pi * I)) * modularFormOfComplex x ^ 2 * modularFormOfComplex_2 x / (modularFormOfComplex x ^ 3 - modularFormOfComplex_2 x ^ 2) := by
    funext x; simp only [corollariesInProof_401]
  rw [e]
  refine ((((h4.pow 2).const_mul (-1728 * (2 * Real.pi * I))).mul h6Impl).div
    ((h4.pow 3).sub (h6Impl.pow 2)) hF).congr_deriv ?_
  simp only [corollariesInProof_522, Pi.pow_apply, Pi.sub_apply, Pi.mul_apply]
  field_simp
  ring

private lemma hasDerivAtInProof_7 {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt corollariesInProof_522 (corollariesInProof_532 z) z := by
  have h2 := hasDerivAtInProof_17 hz
  have h4 := hasDerivAtInProof_15 hz
  have h6Impl := hasDerivAtInProof_16 hz
  have hF := powNeZero_23 (z := z)
  have e : corollariesInProof_522 = fun x ↦
      (-288 * (2 * Real.pi * I) ^ 2) * modularFormOfComplex x *
        (eisensteinSeriesOfComplex x * modularFormOfComplex x * modularFormOfComplex_2 x - 3 * modularFormOfComplex x ^ 3 - 4 * modularFormOfComplex_2 x ^ 2) /
      (modularFormOfComplex x ^ 3 - modularFormOfComplex_2 x ^ 2) := by
    funext x; simp only [corollariesInProof_522]
  rw [e]
  refine (((h4.const_mul (-288 * (2 * Real.pi * I) ^ 2)).mul
    ((((h2.mul h4).mul h6Impl).sub ((h4.pow 3).const_mul 3)).sub ((h6Impl.pow 2).const_mul 4))).div
    ((h4.pow 3).sub (h6Impl.pow 2)) hF).congr_deriv ?_
  simp only [corollariesInProof_532, Pi.pow_apply, Pi.sub_apply, Pi.mul_apply]
  field_simp
  ring

private lemma derivIdentity_22 {z : ℂ} (hz : 0 < z.im) :
    deriv modularFormUpperHalfPlane =ᶠ[𝓝 z] corollariesInProof_401 :=
  Filter.eventually_of_mem (isOpen_upperHalfPlaneSet.mem_nhds hz) fun _ hw ↦
    (hasDerivAtInProof_4 hw).deriv

private lemma derivIdentity_14 {z : ℂ} (hz : 0 < z.im) :
    deriv (deriv modularFormUpperHalfPlane) =ᶠ[𝓝 z] corollariesInProof_522 :=
  Filter.eventually_of_mem (isOpen_upperHalfPlaneSet.mem_nhds hz) fun _ hw ↦ by
    rw [(derivIdentity_22 hw).deriv_eq]
    exact (hasDerivAtInProof_14 hw).deriv

theorem analyticAtInProof_26 {z : ℂ} (hz : 0 < z.im) : AnalyticAt ℂ modularFormUpperHalfPlane z := by
  have hd : DifferentiableOn ℂ modularFormUpperHalfPlane upperHalfPlaneSet := fun w hw ↦
    (hasDerivAtInProof_4 hw).differentiableAt.differentiableWithinAt
  exact hd.analyticAt (isOpen_upperHalfPlaneSet.mem_nhds hz)

theorem derivEqZero_6 {z : ℂ} (hz : 0 < z.im) :
    (2 * deriv modularFormUpperHalfPlane z * deriv (deriv (deriv modularFormUpperHalfPlane)) z -
        3 * deriv (deriv modularFormUpperHalfPlane) z ^ 2) *
        (modularFormUpperHalfPlane z ^ 2 * (modularFormUpperHalfPlane z - 1728) ^ 2) +
      deriv modularFormUpperHalfPlane z ^ 4 *
        (modularFormUpperHalfPlane z ^ 2 - 1968 * modularFormUpperHalfPlane z + 2654208) = 0 := by
  rw [(derivIdentity_14 hz).deriv_eq,
    (derivIdentity_14 hz).eq_of_nhds,
    (derivIdentity_22 hz).eq_of_nhds, (hasDerivAtInProof_7 hz).deriv]
  have hF := powNeZero_23 (z := z)
  simp only [powIdentity_804, corollariesInProof_401, corollariesInProof_522, corollariesInProof_532]
  generalize eisensteinSeriesOfComplex z = X at hF ⊢
  generalize modularFormOfComplex z = Y at hF ⊢
  generalize modularFormOfComplex_2 z = W at hF ⊢
  field_simp
  ring

end Corollaries
