import P.EffectiveAbelianVarieties.ThetaValueHeights.ExplicitInequalities
import P.EffectiveAbelianVarieties.ThetaValueHeights.HomComp
import P.EffectiveAbelianVarieties.AnalyticCones.YEqZero
import P.EffectiveAbelianVarieties.ThetaValueHeights.ConeNeInl
import P.EffectiveAbelianVarieties.ThetaValueHeights.AlgebraMapEqZero

namespace ExplicitAbelianVarieties.ThetaHeights

open ThetaCharacteristics.K Matrix Height Module

open private formEqNull from P.EffectiveAbelianVarieties.TraceHeightBounds.DenseEven

namespace DepMatrixCondition

theorem logHeightIdentity_39 {L ι : Type} [Field L] [NumberField L] [Finite ι] {i : L →+* ℂ} {x w : ι → L}
    {v : ι → ℂ} {c : ℂ} {n : ℕ} (c₀ : c ≠ 0) (n₀ : n ≠ 0) (hx : IdealSpanCondition i x v)
    (hw : IdealSpanCondition i w fun l => c * v l ^ n) : logHeight w = n * logHeight x := by
  obtain ⟨κ, infinitePlaceInProof, rfl⟩ := hx
  obtain ⟨μ, μ₀, e⟩ := hw
  have hl : ∀ l, i (w l) = μ⁻¹ * c * κ ^ n * i (x l) ^ n := fun l => by
    have := congrFun e l
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul] at this
    have h2 : μ * i (w l) = c * (κ ^ n * i (x l) ^ n) := by rw [← this]; ring
    rw [mul_assoc, mul_assoc, ← h2, inv_mul_cancel_left₀ μ₀]
  by_cases hx : x = 0
  · have : w = 0 := funext fun l => i.injective (by rw [hl, hx]; simp [zero_pow n₀])
    rw [this, hx]
    simp
  obtain ⟨t, ht⟩ := Function.ne_iff.1 hx
  set ν := w t / x t ^ n
  have hν : i ν = μ⁻¹ * c * κ ^ n := by
    rw [map_div₀, map_pow, hl, mul_div_assoc, div_self (pow_ne_zero _ ((map_ne_zero i).2 ht)), mul_one]
  have measureInProof_22 : ν ≠ 0 := fun h => by
    rw [h, map_zero] at hν
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero μ₀) c₀) (pow_ne_zero _ infinitePlaceInProof) hν.symm
  have : w = ν • x ^ n := funext fun l => i.injective (by
    rw [Pi.smul_apply, smul_eq_mul, map_mul, hν, Pi.pow_apply, map_pow, hl])
  rw [this, logHeight_smul_eq_logHeight _ measureInProof_22, logHeight_pow]

theorem infinitePlaceInProof_39 {L ι ι' : Type} [Field L] {i : L →+* ℂ} {w : ι → L} {v : ι → ℂ} (h : IdealSpanCondition i w v)
    (f : ι' → ι) : IdealSpanCondition i (w ∘ f) (v ∘ f) := by
  obtain ⟨κ, infinitePlaceInProof, rfl⟩ := h
  exact ⟨κ, infinitePlaceInProof, rfl⟩

end DepMatrixCondition

open DepMatrixCondition in
theorem existsFieldFunctionField : SubmoduleSpanCondition_11 → DepMatrixCondition := by
  intro _ g k Γ X r s ι κ _ _ F G hΓ hF hG ne
  classical
  obtain ⟨L, _, _, i, β, hβ, rep⟩ := algebraMapEqZero_2 X hΓ hF hG ne
  have rs₀ : r * s ≠ 0 := mul_ne_zero hF.ne_zero hG.ne_zero
  have hEvenIdentity : Even (r * s) := hF.even.mul_right s
  let P : ι ⊕ κ → V (Fin g) → ℂ := Sum.elim (fun l a => F l a ^ s ^ 2) fun j a => β * G j a ^ r ^ 2
  have hP : ∀ p, ExplicitAbelianVarieties.WittVectorMvPolynomialCondition k X.Ω ((r * s) ^ 2) (P p) := by
    rintro (l | j)
    · refine memAddSubgroupInProof X ?_
      have := latticeInProof_5 (hF.form l) (s ^ 2)
      rw [show s ^ 2 * r ^ 2 = (r * s) ^ 2 by ring] at this
      exact this
    · refine memAddSubgroupInProof X ?_
      have := mulGt_65 (latticeInProof_5 (hG.form j) (r ^ 2)) β
      rw [show r ^ 2 * s ^ 2 = (r * s) ^ 2 by ring] at this
      exact this
  obtain ⟨φ, cone, hφ⟩ := coneNeInl X.pNeEval hEvenIdentity rs₀ X.ne_zero hP
  obtain ⟨R, hR⟩ := X.pNeEval.algebraMapEqAeval
  let M : Matrix ι (ι ⊕ κ) L := Matrix.of fun l p => if p = .inl l then 1 else 0
  have hM : ∀ {A : Type} [Field A] (f : L →+* A) (z : ι ⊕ κ → A) l, (M.map f *ᵥ z) l = z (.inl l) := by
    intro A _ f z l
    simp [M, Matrix.mulVec, dotProduct, apply_ite f]
  let S : Set (ι ⊕ κ → L) := {w | ∃ a, X.ArithmeticAbelianHeightsCondition_2 a ∧ IdealSpanCondition i w fun p => P p a}
  obtain ⟨C, hC⟩ := formEqNull i M S fun y hy zero => by
    refine yEqZero_21 cone (fun u _ => ?_) (fun Q hQ => hy Q fun z ⟨a, _, κ', infinitePlaceInProof, hz⟩ t => ?_)
      fun l => by simpa [hM] using congrFun zero l
    · obtain ⟨a, rfl⟩ := R.surjective u
      obtain ⟨l, hl⟩ := ne a
      obtain ⟨e, -, he⟩ := hφ a
      refine ⟨l, fun h => hl (pow_eq_zero_iff (pow_ne_zero 2 hG.ne_zero) |>.1 ?_)⟩
      have := he (.inl l)
      rw [← hR, h, mul_zero] at this
      simpa [P] using this
    · obtain ⟨e, e₀, he⟩ := hφ a
      have : t • (i ∘ z) = (t * κ'⁻¹ * e) • fun p => φ (mapsToIdentity X.Ω a) (.inl p) := by
        funext p
        have h1 := congrFun hz p
        have h2 := he p
        simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul] at h1 ⊢
        have h3 : i (z p) = κ'⁻¹ * (e * φ (mapsToIdentity X.Ω a) (.inl p)) := by
          rw [← h2, h1, inv_mul_cancel_left₀ infinitePlaceInProof]
        rw [h3]
        ring
      rw [this, ← hR]
      exact hQ _ trivial _
  refine ⟨L, inferInstance, inferInstance, i, C, fun a ha => ?_⟩
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨w, hw⟩⟩ := rep a ha
  have hw' : IdealSpanCondition i w fun p => P p a := by
    convert hw using 2 with p
    rcases p with l | j <;> rfl
  have key := hC w ⟨a, ha, hw'⟩
  have inl : M *ᵥ w = w ∘ Sum.inl := funext fun l => by simpa using hM (RingHom.id L) w l
  have hl : logHeight (w ∘ Sum.inl) = ((s ^ 2 : ℕ) : ℝ) * logHeight x :=
    logHeightIdentity_39 one_ne_zero (pow_ne_zero 2 hG.ne_zero) hx
      (by simpa [Function.comp_def] using infinitePlaceInProof_39 hw Sum.inl)
  have le := logHeight_comp_le Sum.inr w
  have nn := logHeight_nonneg w
  rw [inl, hl] at key
  push_cast at key
  refine ⟨x, y, hx, hy, ?_⟩
  rcases hβ with β₀ | zero
  · have hr : logHeight (w ∘ Sum.inr) = ((r ^ 2 : ℕ) : ℝ) * logHeight y :=
      logHeightIdentity_39 β₀ (pow_ne_zero 2 hF.ne_zero) hy
        (by simpa [Function.comp_def] using infinitePlaceInProof_39 hw Sum.inr)
    push_cast at hr
    linarith
  · have : y = 0 := by
      obtain ⟨κ', infinitePlaceInProof, e⟩ := hy
      funext j
      refine i.injective ?_
      have := congrFun e j
      simp only [zero j a, Pi.smul_apply, Function.comp_apply, smul_eq_mul, zero_eq_mul] at this
      rw [this.resolve_left infinitePlaceInProof, Pi.zero_apply, map_zero]
    rw [this, logHeight_zero, mul_zero]
    linarith

end ExplicitAbelianVarieties.ThetaHeights
