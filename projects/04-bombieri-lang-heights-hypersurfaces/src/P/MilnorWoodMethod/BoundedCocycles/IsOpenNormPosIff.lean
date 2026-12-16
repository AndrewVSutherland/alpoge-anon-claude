import P.MilnorWoodMethod.BoundedCocycles.BirationalData

noncomputable section

open Complex Filter Topology

namespace Arithmetic.MilnorWood.Order

variable {ι : Type}

private theorem sumLeNorm_6 (x y : lp (fun _ : ι => ℂ) 2) (s : Finset ι) :
    ∑ i ∈ s, ‖x i‖ * ‖y i‖ ≤ ‖x‖ * ‖y‖ := by
  have hx := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) x s
  have hy := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) y s
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hx hy
  calc ∑ i ∈ s, ‖x i‖ * ‖y i‖ ≤ √(∑ i ∈ s, ‖x i‖ ^ 2) * √(∑ i ∈ s, ‖y i‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt s _ _
    _ ≤ √(‖x‖ ^ 2) * √(‖y‖ ^ 2) := by gcongr
    _ = ‖x‖ * ‖y‖ := by rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]

private theorem memGtStarRingEnd (x y : lp (fun _ : ι => ℂ) 2) :
    Memℓp (fun i => (starRingEnd ℂ (x i) * y i).re) 1 := by
  have hs : Summable fun i => ‖x i‖ * ‖y i‖ :=
    summable_of_sum_le (fun i => by positivity) (sumLeNorm_6 x y)
  refine (memℓp_gen_iff (by norm_num)).2 ?_
  refine hs.of_nonneg_of_le (fun i => by positivity) fun i => ?_
  simpa using Complex.abs_re_le_norm (starRingEnd ℂ (x i) * y i)

private def linearMapMkContinuous_2 :
    lp (fun _ : ι => ℂ) 2 →L[ℝ] lp (fun _ : ι => ℂ) 2 →L[ℝ] lp (fun _ : ι => ℝ) 1 :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun x y => ⟨_, memGtStarRingEnd x y⟩)
      (fun x₁ x₂ y => lp.ext <| funext fun i => by simp [add_mul]; rfl)
      (fun c x y => lp.ext <| funext fun i => by simp [mul_assoc])
      (fun x y₁ y₂ => lp.ext <| funext fun i => by simp [mul_add]; rfl)
      (fun c x y => lp.ext <| funext fun i => by simp [mul_left_comm]))
    1 fun x y => by
      refine lp.norm_le_of_forall_sum_le (p := 1) (by norm_num) (by positivity) fun s => ?_
      simp only [ENNReal.toReal_one, Real.rpow_one, one_mul]
      refine (Finset.sum_le_sum fun i _ => ?_).trans (sumLeNorm_6 x y s)
      simpa using Complex.abs_re_le_norm (starRingEnd ℂ (x i) * y i)

private theorem starRingEndIdentity_17 (x y : lp (fun _ : ι => ℂ) 2) (i : ι) :
    linearMapMkContinuous_2 x y i = (starRingEnd ℂ (x i) * y i).re := rfl

private def arithmeticOrder_11 (Φ : ℂ → lp (fun _ : ι => ℂ) 2) (w : ℂ) : lp (fun _ : ι => ℝ) 1 :=
  (‖Φ w‖ ^ 2)⁻¹ • linearMapMkContinuous_2 (Φ w) (Φ w)

private theorem normIdentity_96 (Φ : ℂ → lp (fun _ : ι => ℂ) 2) (w : ℂ) (i : ι) :
    arithmeticOrder_11 Φ w i = ‖Φ w i‖ ^ 2 * (‖Φ w‖ ^ 2)⁻¹ := by
  rw [arithmeticOrder_11, lp.coeFn_smul, Pi.smul_apply, starRingEndIdentity_17, Complex.conj_mul', smul_eq_mul,
    mul_comm]
  norm_cast

private theorem fderivEqStarRingEnd_5 (Φ : ℂ → lp (fun _ : ι => ℂ) 2) {t : ℂ}
    {D : lp (fun _ : ι => ℂ) 2} (hΦ : HasDerivAt Φ D t) (h0 : Φ t ≠ 0) (v : ℂ) (i : ι) :
    fderiv ℝ (arithmeticOrder_11 Φ) t v i = 2 / ‖Φ t‖ ^ 2 *
      (v * (starRingEnd ℂ (Φ t i) * (D i - inner ℂ (Φ t) D / (‖Φ t‖ ^ 2 : ℝ) * Φ t i))).re := by
  have latticeInProof_18 : HasFDerivAt Φ ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) D).restrictScalars ℝ) t :=
    hΦ.hasFDerivAt.restrictScalars ℝ
  have hF := latticeInProof_18.norm_sq
  have hBall : ‖Φ t‖ ^ 2 ≠ 0 := by positivity
  have hinv := (hasDerivAt_inv hBall).comp_hasFDerivAt t hF
  have hP : HasFDerivAt (arithmeticOrder_11 Φ) _ t :=
    hinv.smul ((linearMapMkContinuous_2.hasFDerivAt.comp t latticeInProof_18).clm_apply latticeInProof_18)
  have hi := (lp.evalCLM ℝ (E := fun _ : ι => ℝ) (p := 1) i).hasFDerivAt.comp t hP
  have hAevalEqChart : HasDerivAt (fun w => Φ w i) (D i) t :=
    (lp.evalCLM ℂ (E := fun _ : ι => ℂ) (p := 2) i).hasFDerivAt.comp_hasDerivAt t hΦ
  have hq := (hAevalEqChart.hasFDerivAt.restrictScalars ℝ).norm_sq.mul hinv
  have hfunImpl : (⇑(lp.evalCLM ℝ (E := fun _ : ι => ℝ) (p := 1) i) ∘ arithmeticOrder_11 Φ) =
      fun w => ‖Φ w i‖ ^ 2 * (‖Φ w‖ ^ 2)⁻¹ := funext fun w => normIdentity_96 Φ w i
  rw [hfunImpl] at hi
  have key := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) (hi.unique hq)
  change (lp.evalCLM ℝ (E := fun _ : ι => ℝ) (p := 1) i) (fderiv ℝ (arithmeticOrder_11 Φ) t v) = _
  rw [hP.fderiv]
  refine key.trans ?_
  have hinImpl : inner ℝ (Φ t) (v • D) = (v * inner ℂ (Φ t) D).re := by
    rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      ← inner_smul_right]
    exact (re_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two (𝕜 := ℂ) _ _).symm
  set F := ‖Φ t‖ ^ 2 with hArgIdentity
  simp
  rw [hinImpl, ← hArgIdentity]
  generalize inner ℂ (Φ t) D = μ
  simp [Complex.mul_re, Complex.sq_norm, Complex.normSq_apply]
  field_simp
  ring

private theorem fderivLeL (Φ : ℂ → lp (fun _ : ι => ℂ) 2) {t : ℂ}
    {D : lp (fun _ : ι => ℂ) 2} (hΦ : HasDerivAt Φ D t) (h0 : Φ t ≠ 0) {L : ℝ}
    (hL : L * ‖Φ t‖ ^ 2 = 4 * ‖D - (inner ℂ (Φ t) D / (‖Φ t‖ ^ 2 : ℝ)) • Φ t‖ ^ 2)
    (A : Finset ι) :
    (∑ i ∈ A, ‖(⟨fderiv ℝ (arithmeticOrder_11 Φ) t 1 i, fderiv ℝ (arithmeticOrder_11 Φ) t I i⟩ : ℂ)‖) ^ 2 ≤ L := by
  have hF : 0 < ‖Φ t‖ := norm_pos_iff.2 h0
  have hgi : ∀ i, (D - (inner ℂ (Φ t) D / (‖Φ t‖ ^ 2 : ℝ)) • Φ t) i =
      D i - inner ℂ (Φ t) D / (‖Φ t‖ ^ 2 : ℝ) * Φ t i := fun i => rfl
  set g := D - (inner ℂ (Φ t) D / (‖Φ t‖ ^ 2 : ℝ)) • Φ t with hg
  have htermImpl : ∀ i, ‖(⟨fderiv ℝ (arithmeticOrder_11 Φ) t 1 i, fderiv ℝ (arithmeticOrder_11 Φ) t I i⟩ : ℂ)‖ =
      2 / ‖Φ t‖ ^ 2 * (‖Φ t i‖ * ‖g i‖) := by
    intro i
    rw [fderivEqStarRingEnd_5 Φ hΦ h0, fderivEqStarRingEnd_5 Φ hΦ h0, ← hgi]
    have hc : ‖starRingEnd ℂ (Φ t i) * g i‖ = ‖Φ t i‖ * ‖g i‖ := by
      rw [norm_mul, Complex.norm_conj]
    rw [← hc]
    generalize starRingEnd ℂ (Φ t i) * g i = c
    have hs : (0 : ℝ) ≤ 2 / ‖Φ t‖ ^ 2 := by positivity
    generalize 2 / ‖Φ t‖ ^ 2 = s at hs ⊢
    have hscImpl : (⟨s * (1 * c).re, s * (I * c).re⟩ : ℂ) = (s : ℂ) * starRingEnd ℂ c := by
      apply Complex.ext <;> simp
    rw [hscImpl, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hs]
  have hsum : ∑ i ∈ A, ‖(⟨fderiv ℝ (arithmeticOrder_11 Φ) t 1 i, fderiv ℝ (arithmeticOrder_11 Φ) t I i⟩ : ℂ)‖ ≤
      2 / ‖Φ t‖ ^ 2 * (‖Φ t‖ * ‖g‖) := by
    rw [Finset.sum_congr rfl fun i _ => htermImpl i, ← Finset.mul_sum]
    gcongr
    exact sumLeNorm_6 _ _ A
  have hnn : 0 ≤ ∑ i ∈ A, ‖(⟨fderiv ℝ (arithmeticOrder_11 Φ) t 1 i, fderiv ℝ (arithmeticOrder_11 Φ) t I i⟩ : ℂ)‖ :=
    Finset.sum_nonneg fun i _ => norm_nonneg _
  calc _ ≤ (2 / ‖Φ t‖ ^ 2 * (‖Φ t‖ * ‖g‖)) ^ 2 := pow_le_pow_left₀ hnn hsum 2
    _ = 4 * ‖g‖ ^ 2 / ‖Φ t‖ ^ 2 := by field_simp; ring
    _ = L := by rw [← hL]; field_simp

theorem isOpenNormPosIff : ArithmeticOrderCondition_9 := by
  intro hSqImpl hLog ι O f hf hz
  obtain ⟨Φ, hNatDegreeLeG, hΦ⟩ := hSqImpl ι O f hf
  have hO : IsOpen O := hf.1
  have hNeInProof : ∀ t ∈ O, Φ t ≠ 0 := by
    intro t ht h
    obtain ⟨i, hi⟩ := hz t ht
    exact hi (by rw [← (hΦ t ht).1 i, h]; rfl)
  have hpos : ∀ t ∈ O, ‖Φ t‖ ^ 2 ≠ 0 := fun t ht => by
    have := norm_pos_iff.2 (hNeInProof t ht)
    positivity
  have hsq : ∀ t ∈ O, arithmeticOrder_5 f t = ‖Φ t‖ ^ 2 := fun t ht => (hΦ t ht).2.symm
  have coeffInProof_58 : ContDiffOn ℝ 2 Φ O := (hNatDegreeLeG.contDiffOn hO).restrict_scalars ℝ
  have hFc : ContDiffOn ℝ 2 (fun w => ‖Φ w‖ ^ 2) O := (contDiff_norm_sq ℝ).comp_contDiffOn coeffInProof_58
  have differentiableOnEqExp : ContDiffOn ℝ 2 (fun t => Real.log (arithmeticOrder_5 f t)) O :=
    (hFc.log hpos).congr fun t ht => by simp only [hsq t ht]
  refine ⟨differentiableOnEqExp, arithmeticOrder_11 Φ, ?_, fun t ht => ⟨fun i => ?_, ?_, fun A => ?_⟩⟩
  · exact (hFc.inv hpos).smul ((linearMapMkContinuous_2.contDiff.comp_contDiffOn coeffInProof_58).clm_apply coeffInProof_58)
  · rw [normIdentity_96, arithmeticOrder, hsq t ht, (hΦ t ht).1 i, div_eq_mul_inv]
  · have hs := lp.hasSum_norm (p := 2) (by norm_num) (Φ t)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hs
    have hs' := hs.div_const (‖Φ t‖ ^ 2)
    rw [div_self (hpos t ht)] at hs'
    convert hs' using 1
    funext i
    rw [arithmeticOrder, hsq t ht, (hΦ t ht).1 i]
  · have logHeightLeFinrank : (fun w => Real.log (arithmeticOrder_5 f w)) =ᶠ[𝓝 t] fun w => Real.log (‖Φ w‖ ^ 2) :=
      Filter.eventually_of_mem (hO.mem_nhds ht) fun w hw => by simp only [hsq w hw]
    have fderivInProof_20 : relativeInequalityAtDet (fun w => Real.log (arithmeticOrder_5 f w)) t = relativeInequalityAtDet (fun w => Real.log (‖Φ w‖ ^ 2)) t := by
      simp only [relativeInequalityAtDet, logHeightLeFinrank.fderiv.fderiv_eq]
    rw [fderivInProof_20]
    exact fderivLeL Φ
      (hNatDegreeLeG.differentiableAt (hO.mem_nhds ht)).hasDerivAt (hNeInProof t ht)
      (hLog _ Φ t (hNatDegreeLeG.analyticAt (hO.mem_nhds ht)) (hNeInProof t ht)).2 A

end Arithmetic.MilnorWood.Order
