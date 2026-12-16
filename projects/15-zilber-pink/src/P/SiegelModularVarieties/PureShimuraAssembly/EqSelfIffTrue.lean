import Mathlib
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.HImageDisjointAckConditionCondition

set_option autoImplicit false

namespace PureShimura.AlgebraicCoordinates

open Matrix

section
variable {e r : ℕ}

def eqSelfIffTrue (j : Fin r) (m : Fin e → Fin r → ℂ) : Fin e → ℂ := fun i => m i j

noncomputable def eqSelfIffTrue_2 (z : (Fin e → ℂ) → Fin r → ℂ) (j : Fin r) (m : Fin e → Fin r → ℂ) : Fin e → Fin r → ℂ :=
  fun i k => if k = j then
    -(∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (eqSelfIffTrue j m) k') / z (eqSelfIffTrue j m) j
    else m i k

theorem matrixEqSum_33 (c : Fin e → Fin r → ℂ) (w : Fin r → ℂ) (i : Fin e) :
    (Matrix.of c *ᵥ w) i = ∑ k, c i k * w k := by
  simp [Matrix.mulVec, dotProduct]

theorem sumIdentity_855 (a w : Fin r → ℂ) (j : Fin r) :
    ∑ k', (if k' = j then (0:ℂ) else 1) * a k' * w k' = ∑ k', a k' * w k' - a j * w j := by
  have h : ∀ k', (if k' = j then (0:ℂ) else 1) * a k' * w k' =
      a k' * w k' - (if k' = j then a j * w j else 0) := by
    intro k'; by_cases hk : k' = j
    · subst hk; simp
    · simp [hk]
  rw [Finset.sum_congr rfl (fun k' _ => h k'), Finset.sum_sub_distrib]
  simp

theorem vIdentity_57 (j : Fin r) (c : Fin e → Fin r → ℂ) (v : Fin e → ℂ) :
    eqSelfIffTrue j (fun i k => if k = j then v i else c i k) = v := by
  funext i; simp [eqSelfIffTrue]

theorem cIdentity_50 (z : (Fin e → ℂ) → Fin r → ℂ) (j : Fin r) (c : Fin e → Fin r → ℂ) (v : Fin e → ℂ)
    (hzjImpl : z v j ≠ 0) (hcz : Matrix.of c *ᵥ z v = 0) :
    eqSelfIffTrue_2 z j (fun i k => if k = j then v i else c i k) = c := by
  funext i k
  simp only [eqSelfIffTrue_2, vIdentity_57]
  by_cases hk : k = j
  · subst hk
    simp only [eq_self_iff_true, if_true]
    have h1 := congrFun hcz i
    rw [matrixEqSum_33, Pi.zero_apply] at h1
    have h2 : ∑ k', (if k' = k then (0:ℂ) else 1) * (if k' = k then v i else c i k') * z v k' =
        ∑ k', (if k' = k then (0:ℂ) else 1) * c i k' * z v k' := by
      apply Finset.sum_congr rfl; intro k' _; by_cases h : k' = k <;> simp [h]
    rw [h2, sumIdentity_855 (c i) (z v) k, h1, zero_sub, neg_neg, mul_div_assoc, div_self hzjImpl, mul_one]
  · simp [hk]

theorem addEqSum_21 (z : (Fin e → ℂ) → Fin r → ℂ) (j : Fin r) (m : Fin e → Fin r → ℂ) (ξ : Fin e → ℂ) (t : ℂ) :
    eqSelfIffTrue_2 z j (m + t • fun i k => if k = j then ξ i else 0) =
      fun i k => if k = j then -(∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (eqSelfIffTrue j m + t • ξ) k') /
        z (eqSelfIffTrue j m + t • ξ) j else m i k := by
  have hcol : eqSelfIffTrue j (m + t • fun i k => if k = j then ξ i else 0) = eqSelfIffTrue j m + t • ξ := by
    funext i; simp [eqSelfIffTrue]
  funext i k
  simp only [eqSelfIffTrue_2, hcol]
  by_cases hk : k = j
  · simp only [hk, eq_self_iff_true, if_true]
    congr 2
    apply Finset.sum_congr rfl; intro k' _
    by_cases h : k' = j <;> simp [h]
  · simp [hk]

theorem differentiableAtInProof_18 (z : (Fin e → ℂ) → Fin r → ℂ) (Ω : Set (Fin e → ℂ)) (mvPowerSeriesPderiv : IsOpen Ω)
    (hz : DifferentiableOn ℂ z Ω) (j : Fin r) (m : Fin e → Fin r → ℂ) (hvImpl : eqSelfIffTrue j m ∈ Ω)
    (hzjImpl : z (eqSelfIffTrue j m) j ≠ 0) : DifferentiableAt ℂ (eqSelfIffTrue_2 z j) m := by
  have hcol : DifferentiableAt ℂ (eqSelfIffTrue (e := e) j) m := by
    unfold eqSelfIffTrue; fun_prop
  have hzcImpl : DifferentiableAt ℂ (fun m => z (eqSelfIffTrue j m)) m :=
    (hz.differentiableAt (mvPowerSeriesPderiv.mem_nhds hvImpl)).comp m hcol
  have hzkImpl : ∀ k', DifferentiableAt ℂ (fun m => z (eqSelfIffTrue j m) k') m :=
    fun k' => differentiableAt_pi.mp hzcImpl k'
  rw [differentiableAt_pi]; intro i; rw [differentiableAt_pi]; intro k
  by_cases hk : k = j
  · simp only [eqSelfIffTrue_2, hk, eq_self_iff_true, if_true, div_eq_mul_inv]
    have hs : DifferentiableAt ℂ (fun m : Fin e → Fin r → ℂ =>
        ∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (eqSelfIffTrue j m) k') m :=
      DifferentiableAt.fun_sum fun k' _ => ((differentiableAt_const _).mul (by fun_prop)).mul (hzkImpl k')
    exact hs.neg.mul ((hzkImpl j).inv hzjImpl)
  · simp only [eqSelfIffTrue_2, hk, if_false]
    fun_prop

theorem hasDerivAtGtAdd_5 (z : (Fin e → ℂ) → Fin r → ℂ) (Ω : Set (Fin e → ℂ)) (mvPowerSeriesPderiv : IsOpen Ω)
    (hz : DifferentiableOn ℂ z Ω) (j : Fin r) (m : Fin e → Fin r → ℂ) (ξ : Fin e → ℂ)
    (hvImpl : eqSelfIffTrue j m ∈ Ω) (hzjImpl : z (eqSelfIffTrue j m) j ≠ 0)
    (hkerImpl : Matrix.of (eqSelfIffTrue_2 z j m) *ᵥ fderiv ℂ z (eqSelfIffTrue j m) ξ = 0) :
    HasDerivAt (fun t : ℂ => eqSelfIffTrue_2 z j (m + t • fun i k => if k = j then ξ i else 0)) 0 0 := by
  have distMvPolynomial : HasFDerivAt z (fderiv ℂ z (eqSelfIffTrue j m)) (eqSelfIffTrue j m) :=
    (hz.differentiableAt (mvPowerSeriesPderiv.mem_nhds hvImpl)).hasFDerivAt
  have hLogBound_36 : HasDerivAt (fun t : ℂ => eqSelfIffTrue j m + t • ξ) ξ 0 := by
    simpa using ((hasDerivAt_id (0:ℂ)).smul_const ξ).const_add (eqSelfIffTrue j m)
  have hZImpl : HasDerivAt (fun t : ℂ => z (eqSelfIffTrue j m + t • ξ)) (fderiv ℂ z (eqSelfIffTrue j m) ξ) 0 :=
    distMvPolynomial.comp_hasDerivAt_of_eq 0 hLogBound_36 (by simp)
  have hPowEqPowAdd : ∀ k', HasDerivAt (fun t : ℂ => z (eqSelfIffTrue j m + t • ξ) k') (fderiv ℂ z (eqSelfIffTrue j m) ξ k') 0 :=
    fun k' => hasDerivAt_pi.mp hZImpl k'
  rw [funext (addEqSum_21 z j m ξ)]
  rw [hasDerivAt_pi]; intro i; rw [hasDerivAt_pi]; intro k
  by_cases hk : k = j
  · simp only [hk, eq_self_iff_true, if_true, Pi.zero_apply]
    have hN : HasDerivAt (fun t : ℂ => ∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (eqSelfIffTrue j m + t • ξ) k')
        (∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * fderiv ℂ z (eqSelfIffTrue j m) ξ k') 0 :=
      HasDerivAt.fun_sum (fun k' _ => (hPowEqPowAdd k').const_mul _)
    have hz0Impl : z (eqSelfIffTrue j m + (0:ℂ) • ξ) j ≠ 0 := by simpa using hzjImpl
    have hq := HasDerivAt.div
      (c := fun t : ℂ => -∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (eqSelfIffTrue j m + t • ξ) k')
      (d := fun t : ℂ => z (eqSelfIffTrue j m + t • ξ) j) hN.neg (hPowEqPowAdd j) hz0Impl
    beta_reduce at hq
    refine hq.congr_deriv ?_
    simp only [zero_smul, add_zero]
    have h1 := congrFun hkerImpl i
    rw [matrixEqSum_33, Pi.zero_apply] at h1
    have h2 : ∀ k', eqSelfIffTrue_2 z j m i k' * fderiv ℂ z (eqSelfIffTrue j m) ξ k' =
        (if k' = j then (0:ℂ) else 1) * m i k' * fderiv ℂ z (eqSelfIffTrue j m) ξ k' +
        (if k' = j then -(∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (eqSelfIffTrue j m) k') /
          z (eqSelfIffTrue j m) j * fderiv ℂ z (eqSelfIffTrue j m) ξ j else 0) := by
      intro k'; by_cases h : k' = j
      · subst h; simp [eqSelfIffTrue_2]
      · simp [eqSelfIffTrue_2, h]
    rw [Finset.sum_congr rfl (fun k' _ => h2 k'), Finset.sum_add_distrib] at h1
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
    rw [div_eq_zero_iff]; left
    have e1 : -(∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (eqSelfIffTrue j m) k') / z (eqSelfIffTrue j m) j *
        fderiv ℂ z (eqSelfIffTrue j m) ξ j * z (eqSelfIffTrue j m) j =
        -(∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (eqSelfIffTrue j m) k') * fderiv ℂ z (eqSelfIffTrue j m) ξ j := by
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hzjImpl]
    linear_combination (-z (eqSelfIffTrue j m) j) * h1 + e1
  · simp only [hk, if_false, Pi.zero_apply]
    exact hasDerivAt_const _ _

theorem fderivEqZero_35 (z : (Fin e → ℂ) → Fin r → ℂ) (Ω : Set (Fin e → ℂ)) (mvPowerSeriesPderiv : IsOpen Ω)
    (hz : DifferentiableOn ℂ z Ω) (j : Fin r) (m : Fin e → Fin r → ℂ) (ξ : Fin e → ℂ)
    (hvImpl : eqSelfIffTrue j m ∈ Ω) (hzjImpl : z (eqSelfIffTrue j m) j ≠ 0)
    (hkerImpl : Matrix.of (eqSelfIffTrue_2 z j m) *ᵥ fderiv ℂ z (eqSelfIffTrue j m) ξ = 0) :
    fderiv ℂ (eqSelfIffTrue_2 z j) m (fun i k => if k = j then ξ i else 0) = 0 := by
  have hl : HasDerivAt (fun t : ℂ => m + t • fun i k => if k = j then ξ i else 0)
      (fun i k => if k = j then ξ i else 0) 0 := by
    simpa using ((hasDerivAt_id (0:ℂ)).smul_const (fun i k => if k = j then ξ i else (0:ℂ))).const_add m
  have h1 : HasDerivAt (fun t : ℂ => eqSelfIffTrue_2 z j (m + t • fun i k => if k = j then ξ i else 0))
      (fderiv ℂ (eqSelfIffTrue_2 z j) m (fun i k => if k = j then ξ i else 0)) 0 :=
    (differentiableAtInProof_18 z Ω mvPowerSeriesPderiv hz j m hvImpl hzjImpl).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  exact h1.unique (hasDerivAtGtAdd_5 z Ω mvPowerSeriesPderiv hz j m ξ hvImpl hzjImpl hkerImpl)

end

theorem matrixFderiv_4 : IsOpenDifferentiableOnCondition_4 := by
  intro e r Ω z mvPowerSeriesPderiv hz
  let S : Fin r → Set (Fin e → Fin r → ℂ) := fun j => {m | eqSelfIffTrue j m ∈ Ω ∧ z (eqSelfIffTrue j m) j ≠ 0 ∧
    ∃ ξ : Fin e → ℂ, ξ ≠ 0 ∧ Matrix.of (eqSelfIffTrue_2 z j m) *ᵥ fderiv ℂ z (eqSelfIffTrue j m) ξ = 0}
  have mvPolynomialInProof_1019 : ∀ j, (MeasureTheory.Measure.addHaar : MeasureTheory.Measure (Fin e → Fin r → ℂ))
      (eqSelfIffTrue_2 z j '' S j) = 0 := by
    intro j
    refine MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero _
      (f' := fun m => (fderiv ℂ (eqSelfIffTrue_2 z j) m).restrictScalars ℝ) (fun m hm => ?_) (fun m hm => ?_)
    · exact ((differentiableAtInProof_18 z Ω mvPowerSeriesPderiv hz j m hm.1 hm.2.1).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
    · obtain ⟨hvImpl, hzjImpl, ξ, hξ, hkerImpl⟩ := hm
      show LinearMap.det ((fderiv ℂ (eqSelfIffTrue_2 z j) m).restrictScalars ℝ :
        (Fin e → Fin r → ℂ) →ₗ[ℝ] (Fin e → Fin r → ℂ)) = 0
      rw [LinearMap.det_eq_zero_iff_ker_ne_bot, Submodule.ne_bot_iff]
      refine ⟨fun i k => if k = j then ξ i else 0, ?_, ?_⟩
      · rw [LinearMap.mem_ker]
        exact fderivEqZero_35 z Ω mvPowerSeriesPderiv hz j m ξ hvImpl hzjImpl hkerImpl
      · intro h0; apply hξ; funext i
        have := congrFun (congrFun h0 i) j
        simpa using this
  have hB : (MeasureTheory.Measure.addHaar : MeasureTheory.Measure (Fin e → Fin r → ℂ))
      (⋃ j, eqSelfIffTrue_2 z j '' S j) = 0 := MeasureTheory.measure_iUnion_null mvPolynomialInProof_1019
  have hD : Dense (⋃ j, eqSelfIffTrue_2 z j '' S j)ᶜ :=
    interior_eq_empty_iff_dense_compl.mp (MeasureTheory.Measure.interior_eq_empty_of_null hB)
  refine hD.mono ?_
  intro c hc v hvImpl hzvImpl hcz ξ hξ
  by_contra hNeInProof
  obtain ⟨j, hj⟩ : ∃ j, z v j ≠ 0 := by
    by_contra h; push_neg at h; exact hzvImpl (funext h)
  refine hc (Set.mem_iUnion.mpr ⟨j, fun i k => if k = j then v i else c i k, ⟨?_, ?_, ξ, hNeInProof, ?_⟩,
    cIdentity_50 z j c v hj hcz⟩)
  · rw [vIdentity_57]; exact hvImpl
  · rw [vIdentity_57]; exact hj
  · rw [cIdentity_50 z j c v hj hcz, vIdentity_57]; exact hξ

end PureShimura.AlgebraicCoordinates
