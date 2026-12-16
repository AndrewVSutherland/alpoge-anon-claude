module
public import P.SerreUniformityBounds.WeilRepresentationForms.CorollariesCondition

@[expose] public section

namespace Corollaries
namespace ExistsVariableChangeOfJEqNodeTheory_2
open IsDedekindDomain NumberField WeierstrassCurve Module
open scoped Classical

variable {F : Type} [Field F] [NumberField F]

private lemma addIdentity_243 {K : Type} [Field K] {v : AbsoluteValue K ℝ} (hvImpl : IsNonarchimedean v)
    {a b : K} (h : v b < v a) : v (a + b) = v a := by
  apply le_antisymm
  · exact (hvImpl a b).trans (max_le le_rfl h.le)
  · by_contra! h'
    have : v a ≤ max (v (a + b)) (v (-b)) := by simpa using hvImpl (a + b) (-b)
    rw [AbsoluteValue.map_neg] at this
    exact absurd this (not_le.mpr (max_lt h' h))

private lemma oneBound_235 {K : Type} [Field K] {v : AbsoluteValue K ℝ} (hvImpl : IsNonarchimedean v)
    (n : ℕ) : v n ≤ 1 :=
  hvImpl.apply_natCast_le_one (by simp) (by simp)

section Node

variable {K : Type} [Field K]

private noncomputable def weierstrassCurve_8 (j : K) : WeierstrassCurve K :=
  ⟨1, 0, 0, -36 / (j - 1728), -1 / (j - 1728)⟩

private lemma weierstrassCurveEqOne (j : K) : (weierstrassCurve_8 j).b₂ = 1 := by
  simp [weierstrassCurve_8, WeierstrassCurve.b₂]

private lemma weierstrassCurveEqSub_4 (j : K) : (weierstrassCurve_8 j).b₄ = -72 / (j - 1728) := by
  simp [weierstrassCurve_8, WeierstrassCurve.b₄]; ring

private lemma weierstrassCurveEqSub_3 (j : K) : (weierstrassCurve_8 j).b₆ = -4 / (j - 1728) := by
  simp [weierstrassCurve_8, WeierstrassCurve.b₆]; ring

private lemma weierstrassCurveEqPow_4 (j : K) (hD : j - 1728 ≠ 0) :
    (weierstrassCurve_8 j).b₈ = -(j - 1728 + 1296) / (j - 1728) ^ 2 := by
  simp [weierstrassCurve_8, WeierstrassCurve.b₈]; field_simp; ring

private lemma weierstrassCurveEqSub (j : K) (hD : j - 1728 ≠ 0) : (weierstrassCurve_8 j).c₄ = j / (j - 1728) := by
  simp [weierstrassCurve_8, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; field_simp; ring

private lemma weierstrassCurveEqSub_2 (j : K) (hD : j - 1728 ≠ 0) : (weierstrassCurve_8 j).c₆ = -j / (j - 1728) := by
  simp [weierstrassCurve_8, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆]; field_simp; ring

private lemma weierstrassCurveEqPow_3 (j : K) (hD : j - 1728 ≠ 0) : (weierstrassCurve_8 j).Δ = j ^ 2 / (j - 1728) ^ 3 := by
  simp [weierstrassCurve_8, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]; field_simp; ring

private lemma weierstrassCurveEqJ (j : K) (hj : j ≠ 0) (hD : j - 1728 ≠ 0) : (weierstrassCurve_8 j).c₄ ^ 3 / (weierstrassCurve_8 j).Δ = j := by
  rw [weierstrassCurveEqSub j hD, weierstrassCurveEqPow_3 j hD]; field_simp

private lemma powIdentity_422 (u a b : K) (hu : u ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    u⁻¹ ^ 4 * a * b / (u⁻¹ ^ 6 * b * a) = u ^ 2 := by
  field_simp

private lemma powEqR [CharZero K] (u b r : K) (hu : u ≠ 0) :
    (u ^ 2 * (u⁻¹ ^ 2 * (b + 12 * r)) - b) / 12 = r := by
  field_simp; ring

end Node

private lemma baseChangeEqAlgebraMap_2 (W : WeierstrassCurve F) [(W.baseChange (AlgebraicClosure F)).IsElliptic] :
    (W.baseChange (AlgebraicClosure F)).j = algebraMap F _ (W.c₄ ^ 3 / W.Δ) := by
  simp only [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ',
    WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, WeierstrassCurve.map_c₄, map_div₀, map_pow]
  ring

theorem flatLeCard (hVC : WeierstrassCurveVariableChange) (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (hvImpl : IsNonarchimedean v) (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0)
    (hj : 1 < v (algebraMap F (AlgebraicClosure F) (jInv W))) :
    ∃ (submoduleInProof_24 : WeierstrassCurve F) (primrecGtUnpair r : F), submoduleInProof_24.Δ ≠ 0 ∧ primrecGtUnpair ≠ 0 ∧
      CorollariesCondition_8 v (submoduleInProof_24.baseChange (AlgebraicClosure F)) ∧
      v (algebraMap F (AlgebraicClosure F) submoduleInProof_24.Δ) * v (algebraMap F (AlgebraicClosure F) (jInv W)) = 1 ∧
      ∃ e : AlgebraMapCarrier submoduleInProof_24 ≃+ AlgebraMapCarrier W, ∀ P, P ≠ 0 →
        (e P).xRep 0 = algebraMap F _ primrecGtUnpair * P.xRep 0 + algebraMap F _ r := by
  set K := AlgebraicClosure F
  set j := jInv W with hJInvEqPow
  set φ := algebraMap F K with hφ
  set x := v (φ j) with hx
  have hx0 : 0 < x := by linarith
  have hj0 : j ≠ 0 := by intro h; rw [hx, h, map_zero, map_zero] at hj; linarith
  have finsuppSingle_53 : ∀ n : ℕ, v (φ n) < x := fun n => by
    rw [map_natCast]; exact (oneBound_235 hvImpl n).trans_lt hj
  have hD : v (φ (j - 1728)) = x := by
    rw [map_sub, sub_eq_add_neg]
    refine addIdentity_243 hvImpl ?_
    rw [AbsoluteValue.map_neg]; simpa using finsuppSingle_53 1728
  have hD0 : j - 1728 ≠ 0 := by intro h; rw [h, map_zero, map_zero] at hD; linarith
  have hD' : v (φ (j - 1728 + 1296)) = x := by
    rw [map_add, ← hD]
    refine addIdentity_243 hvImpl ?_
    rw [hD]; simpa using finsuppSingle_53 1296
  set submoduleInProof_24 := weierstrassCurve_8 j with hPolynomialGtAlgebraMap
  have hValueNonneg_26 : submoduleInProof_24.Δ ≠ 0 := by rw [hPolynomialGtAlgebraMap, weierstrassCurveEqPow_3 j hD0]; exact div_ne_zero (pow_ne_zero _ hj0) (pow_ne_zero _ hD0)
  have hPowIdentity_15 : v (φ submoduleInProof_24.b₈) = x⁻¹ := by
    rw [hPolynomialGtAlgebraMap, weierstrassCurveEqPow_4 j hD0, map_div₀, map_neg, map_pow, map_div₀, AbsoluteValue.map_neg,
      map_pow, hD', hD]; field_simp
  have realInProof_35 : v (φ submoduleInProof_24.b₄) ≤ x⁻¹ := by
    rw [hPolynomialGtAlgebraMap, weierstrassCurveEqSub_4 j, map_div₀, map_div₀, hD, div_eq_mul_inv]
    have : v (φ (-72)) ≤ 1 := by
      rw [map_neg, AbsoluteValue.map_neg, hφ, map_ofNat]; simpa using oneBound_235 hvImpl 72
    nlinarith [inv_pos.mpr hx0]
  have hVAddEqB : v (φ submoduleInProof_24.b₆) ≤ x⁻¹ := by
    rw [hPolynomialGtAlgebraMap, weierstrassCurveEqSub_3 j, map_div₀, map_div₀, hD, div_eq_mul_inv]
    have : v (φ (-4)) ≤ 1 := by
      rw [map_neg, AbsoluteValue.map_neg, hφ, map_ofNat]; simpa using oneBound_235 hvImpl 4
    nlinarith [inv_pos.mpr hx0]
  have elimNode : CorollariesCondition_8 v (submoduleInProof_24.baseChange K) := by
    simp only [CorollariesCondition_8, WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
      WeierstrassCurve.map_b₆, WeierstrassCurve.map_b₈]
    refine ⟨by rw [hPolynomialGtAlgebraMap, weierstrassCurveEqOne, map_one, AbsoluteValue.map_one], by rw [hPowIdentity_15]; exact realInProof_35,
      by rw [hPowIdentity_15]; exact hVAddEqB, by rw [hPowIdentity_15]; exact inv_lt_one_of_one_lt₀ hj, ?_⟩
    intro h; rw [h, AbsoluteValue.map_zero] at hPowIdentity_15; exact (inv_pos.mpr hx0).ne' hPowIdentity_15.symm
  have hValuationEqWithZero : v (φ submoduleInProof_24.Δ) * x = 1 := by
    rw [hPolynomialGtAlgebraMap, weierstrassCurveEqPow_3 j hD0, map_div₀, map_pow, map_pow, map_div₀, map_pow,
      map_pow, hD]; field_simp; rfl
  set E := W.baseChange K with hE
  set E' := submoduleInProof_24.baseChange K with hEImpl
  have hIsEllipticIdentity : E.IsElliptic := ⟨by
    rw [hE, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero φ).mpr hΔ)⟩
  have hIsEllipticIdentity_2 : E'.IsElliptic := ⟨by
    rw [hEImpl, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero φ).mpr hValueNonneg_26)⟩
  have hjj : E.j = E'.j := by
    rw [@baseChangeEqAlgebraMap_2 F _ _ W hIsEllipticIdentity, @baseChangeEqAlgebraMap_2 F _ _ submoduleInProof_24 hIsEllipticIdentity_2, hPolynomialGtAlgebraMap, weierstrassCurveEqJ j hj0 hD0]; rfl
  obtain ⟨C, hC⟩ := WeierstrassCurve.exists_variableChange_of_j_eq E E' hjj
  have hc4Impl : φ submoduleInProof_24.c₄ = (C.u⁻¹ : Kˣ) ^ 4 * φ W.c₄ := by
    have := congrArg WeierstrassCurve.c₄ hC
    rw [WeierstrassCurve.variableChange_c₄] at this
    simpa [hE, hEImpl, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄] using this.symm
  have hc6Impl : φ submoduleInProof_24.c₆ = (C.u⁻¹ : Kˣ) ^ 6 * φ W.c₆ := by
    have := congrArg WeierstrassCurve.c₆ hC
    rw [WeierstrassCurve.variableChange_c₆] at this
    simpa [hE, hEImpl, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₆] using this.symm
  have hb2 : φ submoduleInProof_24.b₂ = (C.u⁻¹ : Kˣ) ^ 2 * (φ W.b₂ + 12 * C.r) := by
    have := congrArg WeierstrassCurve.b₂ hC
    rw [WeierstrassCurve.variableChange_b₂] at this
    simpa [hE, hEImpl, WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂] using this.symm
  have hMulIdentity_81 : W.c₄ ≠ 0 := by
    intro h; apply hj0; rw [hJInvEqPow, jInv, h]; simp
  have hSubmoduleDistinct_8 : submoduleInProof_24.c₆ ≠ 0 := by
    rw [hPolynomialGtAlgebraMap, weierstrassCurveEqSub_2 j hD0]; exact div_ne_zero (neg_ne_zero.mpr hj0) hD0
  have hu0 : (C.u : K) ≠ 0 := C.u.ne_zero
  set primrecGtUnpair := submoduleInProof_24.c₄ * W.c₆ / (submoduleInProof_24.c₆ * W.c₄) with hu2
  have hMulIdentity_117 : φ W.c₆ ≠ 0 := by
    intro h; apply (map_ne_zero φ).mpr hSubmoduleDistinct_8; rw [hc6Impl, h, mul_zero]
  have hPowIdentity_373 : φ primrecGtUnpair = (C.u : K) ^ 2 := by
    rw [hu2, map_div₀, map_mul, map_mul, hc4Impl, hc6Impl]
    have : φ W.c₄ ≠ 0 := (map_ne_zero φ).mpr hMulIdentity_81
    simp only [Units.val_inv_eq_inv_val]
    exact powIdentity_422 _ _ _ hu0 this hMulIdentity_117
  set r := (primrecGtUnpair * submoduleInProof_24.b₂ - W.b₂) / 12 with hr
  have huvInProof : φ r = C.r := by
    rw [hr, map_div₀, map_sub, map_mul, hPowIdentity_373, hb2]
    simp only [Units.val_inv_eq_inv_val]
    rw [map_ofNat]
    exact powEqR _ _ _ hu0
  have hWeierstrassCurve : primrecGtUnpair ≠ 0 := by
    intro h; apply pow_ne_zero 2 hu0; rw [← hPowIdentity_373, h, map_zero]
  refine ⟨submoduleInProof_24, primrecGtUnpair, r, hValueNonneg_26, hWeierstrassCurve, elimNode, by rw [hx] at hValuationEqWithZero; exact hValuationEqWithZero, ?_⟩
  have h := hVC K E C
  rw [hC] at h
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun P hP => ?_⟩
  rw [he P hP, hPowIdentity_373, huvInProof]

end ExistsVariableChangeOfJEqNodeTheory_2
end Corollaries
