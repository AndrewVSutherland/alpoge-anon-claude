import P.SiegelModularVarieties.LieNormalizers.ElimAddAddForm
import P.SiegelModularVarieties.LieNormalizers.UnitAddTorusMFourier
import P.SiegelSubdomainBounds.SiegelReductionTheory.CoefficientNorm2
set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.ThetaGaloisAction
open Matrix Complex Filter Topology
variable {g : ℕ}

def term (τ : Pt g) (y : idealMvPowerSeries_2 g → ℂ) (n : Fin g → ℤ) : ℂ :=
  ex ((zeroLocusGt n - y ∘ .inr) ⬝ᵥ τ *ᵥ (zeroLocusGt n - y ∘ .inr) / 2 + (zeroLocusGt n - y ∘ .inr) ⬝ᵥ (y ∘ .inl) + (y ∘ .inr) ⬝ᵥ (y ∘ .inl) / 2)
def intermediateFieldInProof_2 (τ : Pt g) (y : idealMvPowerSeries_2 g → ℂ) : ℂ := ∑' n, term τ y n
def aevalIdentity_3 (m : idealMvPowerSeries_2 g → ℤ) : ℂ := ex (zeroLocusGt (m ∘ .inl) ⬝ᵥ zeroLocusGt (m ∘ .inr) / 2)
def inrIdentityIntermediateField (τ : Pt g) (z : Fin g → ℂ) (n : Fin g → ℤ) : ℂ := ex (zeroLocusGt n ⬝ᵥ τ *ᵥ zeroLocusGt n / 2 + zeroLocusGt n ⬝ᵥ z)
theorem inrIdentity_2 (τ : Pt g) (y : idealMvPowerSeries_2 g → ℚ) : polynomialMvPolynomial τ y = intermediateFieldInProof_2 τ fun i => (y i : ℂ) := by
  unfold polynomialMvPolynomial intermediateFieldInProof_2 term
  congr 1; ext n; congr 1
  simp [dotProduct, mulVec, matrixMatrixEq, sub_eq_add_neg, neg_div]
theorem subringIdentityEqInl (x y : idealMvPowerSeries_2 g → ℂ) : subringIdentity (J (Fin g) ℤ) x y = -((x ∘ .inl) ⬝ᵥ (y ∘ .inr)) + (x ∘ .inr) ⬝ᵥ (y ∘ .inl) := by
  simp [subringIdentity, J, dotProduct, mulVec, matrixIdentity_70, one_apply]
theorem jTransposeJSquared : SubfieldWittVectorCondition (J (Fin g) ℤ) := ⟨J_transpose _ _, J_squared _ _⟩
theorem matrixIdentity_122 : matrixInProof_6 (J (Fin g) ℤ) = J (Fin g) ℝ := by
  ext (i | i) (j | j) <;> simp [J, matrixIdentity_214, one_apply]
theorem dotProductIsSymmEq {κ : Type} [Fintype κ] (a b : κ → ℤ) : zeroLocusGt a ⬝ᵥ zeroLocusGt b = (a ⬝ᵥ b : ℤ) := by simp [dotProduct, matrixMatrixEq]
theorem dotProductMulVecMulVecTransposeEq_5 {τ : Pt g} (h : τ.IsSymm) (a b : Fin g → ℂ) : a ⬝ᵥ τ *ᵥ b = b ⬝ᵥ τ *ᵥ a := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h.eq, dotProduct_comm]
theorem intermediateFieldEqAevalIdentity (τ : Pt g) (m : idealMvPowerSeries_2 g → ℤ) (y : idealMvPowerSeries_2 g → ℂ) :
    intermediateFieldInProof_2 τ (y + zeroLocusGt m) = aevalIdentity_3 m * ex (subringIdentity (J (Fin g) ℤ) (zeroLocusGt m) y / 2) * intermediateFieldInProof_2 τ y := by
  rw [intermediateFieldInProof_2, intermediateFieldInProof_2, ← tsum_mul_left, ← (Equiv.addRight (m ∘ .inr)).tsum_eq]
  congr 1; ext n
  have e1 : (y + zeroLocusGt m) ∘ .inl = y ∘ .inl + zeroLocusGt (m ∘ .inl) := rfl
  have e2 : (y + zeroLocusGt m) ∘ .inr = y ∘ .inr + zeroLocusGt (m ∘ .inr) := rfl
  have e3Impl : (zeroLocusGt m) ∘ .inl = zeroLocusGt (m ∘ .inl) := rfl
  have e4 : (zeroLocusGt m) ∘ .inr = zeroLocusGt (m ∘ .inr) := rfl
  simp only [term, aevalIdentity_3, ← addEqMul, Equiv.coe_addRight, e1, e2, e3Impl, e4, map_add, add_sub_add_right_eq_sub, subringIdentityEqInl]
  refine mulOneMulRightCancelEq (n ⬝ᵥ (m ∘ .inl)) ?_
  rw [← dotProductIsSymmEq]
  simp only [dotProduct_add, add_dotProduct, sub_dotProduct, dotProduct_comm (zeroLocusGt (m ∘ .inl))]
  ring
theorem submoduleMatrixIntermediateField {τ : Pt g} (h : τ.IsSymm) (w : Fin g → ℂ) : submoduleMatrix_2 (J (Fin g) ℤ) (intermediateFieldInProof_2 τ) (Sum.elim (τ *ᵥ w) w) := by
  intro y
  rw [intermediateFieldInProof_2, intermediateFieldInProof_2, ← tsum_mul_left]
  congr 1; ext n
  have e1 : (y + Sum.elim (τ *ᵥ w) w) ∘ .inl = y ∘ .inl + τ *ᵥ w := rfl
  have e2 : (y + Sum.elim (τ *ᵥ w) w) ∘ .inr = y ∘ .inr + w := rfl
  simp only [term, ← addEqMul, e1, e2, subringIdentityEqInl, Sum.elim_comp_inl, Sum.elim_comp_inr, ← sub_sub]
  generalize zeroLocusGt n - y ∘ .inr = u
  congr 1
  simp only [dotProduct_add, add_dotProduct, sub_dotProduct, dotProduct_sub, mulVec_sub, dotProduct_comm (τ *ᵥ w),
    dotProductMulVecMulVecTransposeEq_5 h w u]
  ring
theorem inlEqMonomial {τ : Pt g} (h : τ.IsSymm) (y : idealMvPowerSeries_2 g → ℂ) (n : Fin g → ℤ) : term τ y n =
    ex (((y ∘ .inr) ⬝ᵥ τ *ᵥ (y ∘ .inr) - (y ∘ .inr) ⬝ᵥ (y ∘ .inl)) / 2) * inrIdentityIntermediateField τ (y ∘ .inl - τ *ᵥ (y ∘ .inr)) n := by
  simp only [term, inrIdentityIntermediateField, ← addEqMul]
  congr 1
  simp only [sub_dotProduct, dotProduct_sub, mulVec_sub, dotProductMulVecMulVecTransposeEq_5 h (y ∘ .inr) (zeroLocusGt n)]
  ring
theorem prodGt_38 {f : ℤ → ℝ} (h0 : ∀ n, 0 ≤ f n) (hf : Summable f) : Summable fun n : Fin g → ℤ => ∏ i, f (n i) := by
  refine summable_of_sum_le (c := ∏ _i : Fin g, ∑' n, f n) (fun n => Finset.prod_nonneg fun i _ => h0 _) fun s => ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Fintype.piFinset fun i => s.image (· i))
    (fun n hn => Fintype.mem_piFinset.2 fun i => Finset.mem_image_of_mem _ hn)
    fun n _ _ => Finset.prod_nonneg fun i _ => h0 _).trans ?_
  rw [← Finset.prod_univ_sum _ fun _ n => f n]
  gcongr <;> first
    | exact hf.sum_le_tsum _ fun n _ => h0 n
    | exact fun i _ => Finset.sum_nonneg fun n _ => h0 n
    | exact Finset.sum_nonneg fun n _ => h0 n
theorem sumBound_22 {Y : Matrix (Fin g) (Fin g) ℝ} (h : Y.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Fin g → ℝ, c * ∑ i, x i ^ 2 ≤ x ⬝ᵥ Y *ᵥ x := by
  obtain ⟨c, hc, H⟩ := (isCompact_sphere (0 : Fin g → ℝ) 1).exists_forall_le' (f := fun x => x ⬝ᵥ Y *ᵥ x) (a := 0)
    (by unfold mulVec dotProduct; fun_prop) fun x hx => by
      simpa using h.dotProduct_mulVec_pos (x := x) (by rintro rfl; simp at hx)
  refine ⟨c / (g + 1), by positivity, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hn := norm_pos_iff.2 hx
  have h1 := H (‖x‖⁻¹ • x) (by simp [norm_smul, hn.ne'])
  simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at h1
  have h2 : ∑ i, x i ^ 2 ≤ g * ‖x‖ ^ 2 := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun i => x i ^ 2) (‖x‖ ^ 2) fun i _ =>
      sq_le_sq' (neg_le_of_abs_le (norm_le_pi_norm x i)) (le_of_abs_le (norm_le_pi_norm x i))
    simpa using this
  rw [← mul_assoc, ← mul_inv, le_inv_mul_iff₀ (by positivity)] at h1
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h2 hc.le, mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) g),
    mul_pos (mul_pos hn hn) hc]
def logHeightBound (c R : ℝ) (n : Fin g → ℤ) : ℝ := ∏ i, Real.exp (-Real.pi * (c * (n i) ^ 2 - 2 * R * |n i|))
theorem summableInProof_23 {c : ℝ} (hc : 0 < c) (R : ℝ) : Summable (logHeightBound (g := g) c R) :=
  prodGt_38 (f := fun n => Real.exp (-Real.pi * (c * n ^ 2 - 2 * R * |n|))) (fun _ => (Real.exp_pos _).le)
    (by simpa using summable_pow_mul_jacobiTheta₂_term_bound R hc 0)
theorem normBoundInProof_258 {τ : Pt g} {c R : ℝ} (hc : ∀ x : Fin g → ℝ, c * ∑ i, x i ^ 2 ≤ x ⬝ᵥ τ.map im *ᵥ x) {z : Fin g → ℂ}
    (hz : ‖z‖ ≤ R) (n : Fin g → ℤ) : ‖inrIdentityIntermediateField τ z n‖ ≤ logHeightBound c R n := by
  rw [inrIdentityIntermediateField, expIdentity_10, logHeightBound, ← Real.exp_sum, Real.exp_le_exp, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 : (zeroLocusGt n ⬝ᵥ τ *ᵥ zeroLocusGt n / 2 + zeroLocusGt n ⬝ᵥ z).im =
      ((fun i => (n i : ℝ)) ⬝ᵥ τ.map im *ᵥ fun i => (n i : ℝ)) / 2 + ∑ i, n i * (z i).im := by
    simp [dotProduct, mulVec, matrixMatrixEq]
  have h2 : -∑ i, 2 * R * ((|n i| : ℤ) : ℝ) ≤ 2 * ∑ i, n i * (z i).im := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have a := ((abs_im_le_norm (z i)).trans (norm_le_pi_norm z i)).trans hz
    have b := neg_abs_le (n i * (z i).im)
    rw [abs_mul] at b
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left a (abs_nonneg (n i : ℝ))]
  rw [h1]
  nlinarith [hc fun i => (n i : ℝ), Real.pi_pos]
theorem summableGtNorm_4 {τ : Pt g} (h : τ ∈ pNeEval g) (z : Fin g → ℂ) : Summable fun n => ‖inrIdentityIntermediateField τ z n‖ := by
  obtain ⟨c, hc, H⟩ := sumBound_22 h.2
  exact (summableInProof_23 hc ‖z‖).of_nonneg_of_le (fun _ => norm_nonneg _) (normBoundInProof_258 H le_rfl)
theorem summableGtTerm {τ : Pt g} (h : τ ∈ pNeEval g) (y : idealMvPowerSeries_2 g → ℂ) : Summable fun n => ‖term τ y n‖ := by
  simp only [inlEqMonomial h.1, norm_mul]; exact (summableGtNorm_4 h _).mul_left _
theorem continuousFunProp {κ : Type} [Fintype κ] {f : (κ → ℂ) → ℂ} (h : Differentiable ℂ f) : ContinuousDifferentiableCondition f :=
  ⟨h.continuous, fun p q => h.comp (by fun_prop)⟩
theorem sumGt_81 {τ : Pt g} (h : τ ∈ pNeEval g) : ContinuousDifferentiableCondition fun z => ∑' n, inrIdentityIntermediateField τ z n := by
  obtain ⟨c, hc, H⟩ := sumBound_22 h.2
  have ht : ∀ n, ContinuousDifferentiableCondition fun z => inrIdentityIntermediateField τ z n := fun n => continuousFunProp (by unfold inrIdentityIntermediateField dotProduct; fun_prop)
  refine ⟨continuous_iff_continuousAt.2 fun z => ?_, fun p q ζ => ?_⟩
  · exact (continuousOn_tsum (s := Metric.ball 0 (‖z‖ + 1)) (fun n => (ht n).1.continuousOn) (summableInProof_23 hc _)
      fun n x hx => normBoundInProof_258 H (mem_ball_zero_iff.1 hx).le n).continuousAt
      (Metric.isOpen_ball.mem_nhds (by simp))
  · refine (differentiableOn_tsum_of_summable_norm (U := Metric.ball 0 (‖ζ‖ + 1))
      (summableInProof_23 hc (‖p‖ + (‖ζ‖ + 1) * ‖q‖)) (fun n => ((ht n).2 p q).differentiableOn) Metric.isOpen_ball
      fun n x hx => normBoundInProof_258 H ((norm_add_le _ _).trans ?_) n).differentiableAt
      (Metric.isOpen_ball.mem_nhds (by simp))
    rw [norm_smul]; gcongr; exact (mem_ball_zero_iff.1 hx).le
theorem intermediateFieldInProof_46 {τ : Pt g} (h : τ ∈ pNeEval g) : ContinuousDifferentiableCondition (intermediateFieldInProof_2 τ) := by
  unfold intermediateFieldInProof_2
  simp only [inlEqMonomial h.1, tsum_mul_left]
  refine (continuousFunProp (by unfold mulVec dotProduct Function.comp; fun_prop)).mul ?_
  have := (sumGt_81 h).comp (LinearMap.funLeft ℂ ℂ (Sum.inl : _ → idealMvPowerSeries_2 g) - τ.mulVecLin ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inr) 0
  simp only [add_zero] at this; exact this
theorem intermediateFieldNeZero_7 {τ : Pt g} (h : τ ∈ pNeEval g) : intermediateFieldInProof_2 τ ≠ 0 := by
  intro h0
  have := hasSumIdentity_2 (summableGtNorm_4 h 0) id (fun t => by
    refine Eq.trans ?_ (congrFun h0 (Sum.elim (fderivEqZero t) 0))
    simp [intermediateFieldInProof_2, term, inrIdentityIntermediateField, addEqMul]) 0
  have h2 := this.unique (hasSum_single (0 : Fin g → ℤ) fun b hb => by simp [hb.symm])
  simp [inrIdentityIntermediateField, oneIdentity] at h2
theorem matrixIffElim (l1 : coefficientNormImpl) {τ : Pt g} (h : τ ∈ pNeEval g) (v : idealMvPowerSeries_2 g → ℂ) :
    matrixInProof_12 (ofRealIdentity τ) *ᵥ v = I • v ↔ ∃ w, v = Sum.elim (τ *ᵥ w) w := by
  have h1 : ∀ w, matrixInProof_12 (ofRealIdentity τ) *ᵥ Sum.elim (τ *ᵥ w) w = I • Sum.elim (τ *ᵥ w) w := fun w => by
    have := congrArg (· *ᵥ w) ((((l1 g).1 τ h).2.2.2.2 _).2 rfl)
    simp only [← mulVec_mulVec, smul_mulVec, fromRows_mulVec, one_mulVec] at this
    exact this
  refine ⟨fun hvImpl => ⟨v ∘ .inr, ?_⟩, by rintro ⟨w, rfl⟩; exact h1 w⟩
  set z := v ∘ .inl - τ *ᵥ (v ∘ .inr) with hz
  have e : v - Sum.elim (τ *ᵥ (v ∘ .inr)) (v ∘ .inr) = Sum.elim z 0 := by ext (i | i) <;> simp [hz]
  have h2 : matrixInProof_12 (ofRealIdentity τ) *ᵥ Sum.elim z 0 = I • Sum.elim z 0 := by rw [← e, mulVec_sub, hvImpl, h1, smul_sub]
  have h3 : matrixInProof_12 (τ.map im)⁻¹ *ᵥ z = 0 := by
    ext i; simpa [ofRealIdentity, mulVec, dotProduct, matrixIdentity_199] using congrFun h2 (.inr i)
  have h4 : z = 0 := by
    have := congrArg (matrixInProof_12 (τ.map im) *ᵥ ·) h3
    simpa [← map_mul, mul_nonsing_inv _ h.2.det_pos.ne'.isUnit] using this
  rw [← sub_eq_zero, e, h4]; simp
theorem subgroupGtArithmeticAction (l1 : coefficientNormImpl) {τ : Pt g} (h : τ ∈ pNeEval g) : BaseRedAlgebraMapOnFunData (J (Fin g) ℤ) aevalIdentity_3 (ofRealIdentity τ) (intermediateFieldInProof_2 τ) := by
  have hH : intermediateFieldInProof_2 τ ∈ submoduleInProof_44 (J (Fin g) ℤ) (ofRealIdentity τ) := ⟨intermediateFieldInProof_46 h, fun v hvImpl => by
    obtain ⟨w, rfl⟩ := (matrixIffElim l1 h v).1 hvImpl; exact submoduleMatrixIntermediateField h.1 w⟩
  have hL : ∀ m, L (J (Fin g) ℤ) (zeroLocusGt m) (intermediateFieldInProof_2 τ) = aevalIdentity_3 m • intermediateFieldInProof_2 τ := fun m => subringIdentityIff.2 (intermediateFieldEqAevalIdentity τ m)
  have A : ∀ f ∈ submoduleInProof_44 (J (Fin g) ℤ) (ofRealIdentity τ), (∀ m, L (J (Fin g) ℤ) (zeroLocusGt m) f = aevalIdentity_3 m • f) →
      ContinuousDifferentiableCondition (fun z => f (Sum.elim z 0)) ∧ PderivGtCondition (fun z => f (Sum.elim z 0)) ∧
        (affineHeightLeAdd (fun z => f (Sum.elim z 0)) 0 = 0 → f = 0) := fun f hf hl => by
    have hx := fun w => hf.2 _ ((matrixIffElim l1 h _).2 ⟨w, rfl⟩)
    have a1 : ContinuousDifferentiableCondition (fun z => f (Sum.elim z 0)) := by
      convert hf.1.comp (fromRows (1 : Pt g) (0 : Pt g)).mulVecLin 0 using 3
      ext (i | i) <;> simp
    have a2 : PderivGtCondition (fun z => f (Sum.elim z 0)) := fun z m => by
      have := subringIdentityIff.1 (hl (Sum.elim m 0)) (Sum.elim z 0)
      have e : zeroLocusGt (Sum.elim m 0 : idealMvPowerSeries_2 g → ℤ) = Sum.elim (zeroLocusGt m) 0 := by ext (i | i) <;> simp [matrixMatrixEq]
      rw [e, subringIdentityEqInl] at this
      simpa [← Sum.elim_add_add, aevalIdentity_3, oneIdentity] using this
    refine ⟨a1, a2, fun h0 => funext fun y => ?_⟩
    have a3 := valueEqZero_593 a1 a2 (fun n => ⟨ex (zeroLocusGt n ⬝ᵥ τ *ᵥ zeroLocusGt n / 2), τ *ᵥ (-zeroLocusGt n), fun z => by
      have b1Impl := subringIdentityIff.1 (hl (Sum.elim 0 n)) (Sum.elim z 0)
      have e : zeroLocusGt (Sum.elim 0 n : idealMvPowerSeries_2 g → ℤ) = Sum.elim (0 : Fin g → ℂ) (zeroLocusGt n) := by ext (i | i) <;> simp [matrixMatrixEq]
      have b2Impl := hx (-zeroLocusGt n) (Sum.elim z (zeroLocusGt n))
      rw [e, subringIdentityEqInl] at b1Impl
      rw [subringIdentityEqInl] at b2Impl
      simp only [← Sum.elim_add_add, aevalIdentity_3, Sum.elim_comp_inl, Sum.elim_comp_inr, add_zero, zero_add, map_zero,
        zero_dotProduct, zero_div, oneIdentity, neg_zero, one_mul, add_neg_cancel] at b1Impl b2Impl
      rw [add_comm, b2Impl, b1Impl, ← mul_assoc, ← mul_assoc, ← addEqMul, ← addEqMul]
      congr 2
      simp only [mulVec_neg, neg_dotProduct, dotProduct_comm (τ *ᵥ zeroLocusGt n)]
      ring⟩) h0
    have := hx (y ∘ .inr) (Sum.elim (y ∘ .inl - τ *ᵥ (y ∘ .inr)) 0)
    rw [a3, mul_zero, ← Sum.elim_add_add] at this
    simpa using this
  refine ⟨jTransposeJSquared, ((l1 g).1 τ h).1, by rw [matrixIdentity_122]; exact ((l1 g).1 τ h).2.1, fun m => ?_, hH, hL, intermediateFieldNeZero_7 h,
    fun f hf hl => ?_⟩
  · rw [aevalIdentity_3, ← addEqMul, add_halves, dotProductIsSymmEq, mulEqPow]
  · obtain ⟨a1, a2, a3⟩ := A _ hH hL
    obtain ⟨b1Impl, b2Impl, -⟩ := A f hf hl
    have h0 := fun h' => intermediateFieldNeZero_7 h (a3 h')
    set c := affineHeightLeAdd (fun z => f (Sum.elim z 0)) 0 / affineHeightLeAdd (fun z => intermediateFieldInProof_2 τ (Sum.elim z 0)) 0 with hc
    refine ⟨c, sub_eq_zero.1 ((A _ (sub_mem hf (Submodule.smul_mem _ c hH)) fun m => ?_).2.2 ?_)⟩
    · rw [map_sub, map_smul, hl, hL, smul_sub, smul_comm]
    · have := MeasureTheory.integral_sub (integrableInProof_11 b1Impl.1 b2Impl 0) ((integrableInProof_11 a1.1 a2 0).const_mul c)
      rw [MeasureTheory.integral_const_mul] at this
      refine this.trans ?_
      change affineHeightLeAdd _ 0 - c * affineHeightLeAdd _ 0 = 0
      rw [hc, div_mul_cancel₀ _ h0, sub_self]

end SiegelModularVarieties.ThetaGaloisAction
