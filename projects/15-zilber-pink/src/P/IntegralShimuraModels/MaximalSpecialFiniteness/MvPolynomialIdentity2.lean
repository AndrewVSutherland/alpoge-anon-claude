import P.IntegralShimuraModels.AutomorphicGradedModel.DynamicalSetting
import P.PureShimuraVarieties.LieLattices.BallX
import P.PureShimuraVarieties.ShimuraDatumOperations.Coord

set_option autoImplicit false
noncomputable section
namespace PureShimura.HeckeFrobenius.hInlGt
open Matrix Complex Filter Topology PureShimura.L
variable {D D₁ : Dt} {c z : MatrixMvPolynomialCondition D.n ℝ} {w : ℂ → MatrixMvPolynomialCondition D.n ℝ}

theorem differentiableAtGt_3 {F} (h : D.OpensDifferentiableAtToMulData F) (m : ∀ t ∈ Metric.ball (0 : ℂ) 1, w t ∈ D.X) (d : DifferentiableAt ℂ (fun t => D.co D.y₀ (w t)) 0) :
    DifferentiableAt ℂ (fun t => F (w t)) 0 :=
  let ⟨_, p, q⟩ := h
  have o := Metric.mem_ball_self (x := (0 : ℂ)) one_pos
  (((p _ ⟨_, m 0 o, rfl⟩).comp 0 (d.differentiableWithinAt (s := Metric.ball 0 1)) fun t u => Set.mem_image_of_mem _ (m t u)).congr
    (fun t u => q _ (m t u))
    (q _ (m 0 o))).differentiableAt (Metric.ball_mem_nhds 0 one_pos)
theorem differentiableOnGtBall (a : D.MetricBallCondition w) : DifferentiableAt ℂ (fun t => D.co D.y₀ (w t)) 0 :=
  (differentiableOn_pi.2 a.1).differentiableAt (Metric.ball_mem_nhds 0 one_pos)
variable (ch : N.EqvSymCondition)
include ch
theorem differentiableAtEqToP (auImpl : N.SubfieldCountableCondition) (rangeLeStar : N.NumberFieldSubmoduleCondition) (a : D.MetricBallCondition w) : DifferentiableAt ℂ (fun t => D.co (w 0) (w t)) 0 := by
  have m0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have h := a.2.1 0 (Metric.mem_ball_self one_pos)
  have k := ((ch D).1 _ m0).2
  have u : ∀ x ∈ D.X, N.IsUnitCondition D (D.e2 (D.co D.y₀ x)) := fun x b => (auImpl D).1 _ (((auImpl D).2.2 _ m0).2.1 _ (k x b).1)
  obtain ⟨Φ, analyticAtGtPolynomial, -, ev⟩ := rangeLeStar D _ h _ h
  have i := mul_nonsing_inv _ (u _ h).1
  have i' := MvPolynomialIsHomogeneousCondition.fderivIdentity (u _ h).2 i
  generalize (D.e2 (D.co D.y₀ (w 0)))⁻¹ = B at i i'
  have d : DifferentiableAt ℂ (fun t i j => (D.e2 (D.co D.y₀ (w t)) * B) i j) 0 := differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j => by
    have := differentiableAt_pi.1 (differentiableOnGtBall a)
    simp only [Dt.e2, ad, sq, mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    fun_prop
  refine (DifferentiableAt.comp 0 (Eq.mpr (congrArg (DifferentiableAt ℂ Φ) i) analyticAtGtPolynomial.differentiableAt) d).congr_of_eventuallyEq ?_
  filter_upwards [d.continuousAt.tendsto.eventually (Eq.mpr (congrArg (Filter.Eventually _ <| 𝓝 ·) i) (ev _ self_mem_nhdsWithin)),
    Metric.ball_mem_nhds (0 : ℂ) one_pos] with t e b
  have g : N.IsUnitCondition D (D.e2 (D.co D.y₀ (w t)) * B) := ⟨det_mul _ B ▸ (u _ (a.2.1 t b)).1.mul (isUnit_det_of_left_inverse i), MvPolynomialIsHomogeneousCondition.mul (u _ (a.2.1 t b)).2 i'⟩
  obtain ⟨y, -, e1, e2⟩ := e g
  rw [(((auImpl D).2.2 _ h).2.2.2 _ y g e1).1 (w t) (((((auImpl D).2.2 _ m0).2.2.2 _ _ (u _ h) (k _ h).2.1).2.1 _ _ g).2 (by
    rw [mul_assoc, mul_eq_one_comm.1 i, mul_one]; exact (k _ (a.2.1 t b)).2.1))]
  exact e2
theorem matrixIdentity_1053 {α : Matrix (Fin D.n) (Fin D₁.n) ℚ} (l : Top.KInProof D₁ D α z) {x y : MatrixMvPolynomialCondition D₁.n ℝ} (hx : x ∈ D₁.X) (hy : y ∈ D₁.X) :
    D.co (matrixInProof_4 α *ᵥ x + z) (matrixInProof_4 α *ᵥ y + z) = (matrixInProof_4 α).map ofReal *ᵥ D₁.co x y := by
  have r : ∀ y, ad D.L ℝ (matrixInProof_4 α *ᵥ y) * matrixInProof_4 α = matrixInProof_4 α * ad D₁.L ℝ y := fun y => by
    have : ∀ i, ad D.L ℝ (matrixInProof_4 α *ᵥ Pi.single i 1) * matrixInProof_4 α = matrixInProof_4 α * ad D₁.L ℝ (Pi.single i 1) := fun i => by
      rw [show Pi.single i (1 : ℝ) = isAdicCompleteIdeal (Pi.single i 1) from funext fun j => by simp [isAdicCompleteIdeal, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)],
        matrixIdentity_8, matrixIdentity_12, matrixIdentity_12, ← mulIdentity_4, ← mulIdentity_4, l.lie]
    rw [pi_eq_sum_univ' y]
    simp only [mulVec_sum, mulVec_smul, sumIdentity_2, matrixMapSmulEq, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, this]
  have a : ∀ y, D.ofRealIdentity_2 (matrixInProof_4 α *ᵥ y + z) * (matrixInProof_4 α).map ofReal = (matrixInProof_4 α).map ofReal * D₁.ofRealIdentity_2 y := fun y => by
    rw [Dt.ofRealIdentity_2, Dt.ofRealIdentity_2, comapIdentityEqOfRealHom, comapIdentityEqOfRealHom]
    refine (Matrix.map_mul (f := ofRealHom)).symm.trans ((congrArg (Matrix.map · ofReal) ?_).trans (Matrix.map_mul (f := ofRealHom)))
    rw [addIdentity_2, Matrix.add_mul, r, l.cenImpl.1, add_zero]
  have b : D.ofRealIdentity_2 (matrixInProof_4 α *ᵥ y + z) *ᵥ comapIdentity z = 0 := by
    rw [Dt.ofRealIdentity_2, comapIdentityEqOfRealHom, ← comapIdentityEqOfReal, addIdentity_2, add_mulVec, valueEqZero_5, mulVecDotProductEq, mulVec_mulVec, l.cenImpl.1]
    exact funext fun i => by simp [comapIdentity]
  have s : comapIdentity (matrixInProof_4 α *ᵥ x + z) = (matrixInProof_4 α).map ofReal *ᵥ comapIdentity x + comapIdentity z := comapIdentityEqOfReal (matrixInProof_4 α) x ▸ funext fun i => ofReal_add _ _
  have d := (((ch D).1 _ (l.mem x hx)).2 _ (l.mem y hy)).2.2.1.isUnit
  have d₁ := (((ch D₁).1 _ hx).2 _ hy).2.2.1.isUnit
  generalize (matrixInProof_4 α).map ofReal = G at a s
  have p : ∀ y, D.pm (matrixInProof_4 α *ᵥ y + z) * G = G * D₁.pm y := fun y => by
    simp only [Dt.pm, sq, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, a]
    rw [← Matrix.mul_assoc, a, Matrix.mul_assoc]
  have q : ∀ y, (1 - D.pm (matrixInProof_4 α *ᵥ y + z)) * G = G * (1 - D₁.pm y) := fun y => by
    rw [Matrix.mul_sub, Matrix.sub_mul, p, Matrix.mul_one, Matrix.one_mul]
  rw [Dt.co, Dt.co, s, mulVec_add, show D.pm (matrixInProof_4 α *ᵥ y + z) *ᵥ comapIdentity z = 0 by simp [Dt.pm, sq, smul_mulVec, sub_mulVec, ← mulVec_mulVec, b], add_zero,
    mulVec_smul]
  simp only [mulVec_mulVec, p]
  have e : (D.pm (matrixInProof_4 α *ᵥ y + z) * D.pm (matrixInProof_4 α *ᵥ x + z) + (1 - D.pm (matrixInProof_4 α *ᵥ y + z)) * (1 - D.pm (matrixInProof_4 α *ᵥ x + z))) * G =
      G * (D₁.pm y * D₁.pm x + (1 - D₁.pm y) * (1 - D₁.pm x)) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc, p, q, ← Matrix.mul_assoc, ← Matrix.mul_assoc, p, q, Matrix.mul_assoc,
      Matrix.mul_assoc]
  rw [← nonsing_inv_mul_cancel_left _ (G * (_ * _)) d, ← Matrix.mul_assoc _ G (_ * _), e, Matrix.mul_assoc G, mul_nonsing_inv_cancel_left _ _ d₁]
variable {𝔱 U : CoeffConstantZeroCondition D.n} {differentiableAtInProof_34 : CoeffConstantZeroCondition D₁.n} {φ : Matrix (Fin D.n) (Fin D₁.n) ℤ}
omit ch in
theorem matrixEqCast_5 : matrixInProof_4 (φ.map Int.cast) = φ.map Int.cast := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem differentiableAtGt_5 (auImpl : N.SubfieldCountableCondition) (rangeLeStar : N.NumberFieldSubmoduleCondition) (l : IntermediateFieldSubmoduleMatrixData c 𝔱 U D₁ differentiableAtInProof_34 φ z) (a : D.MetricBallCondition w) (finsuppStrictBound : w 0 = c) (m : ∀ t ∈ Metric.ball (0 : ℂ) 1, w t ∈ D.submoduleSubmodule U c) :
    ∃ w₁ : ℂ → MatrixMvPolynomialCondition D₁.n ℝ, w₁ 0 = D₁.y₀ ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, w₁ t ∈ D₁.X ∧ φ.map Int.cast *ᵥ w₁ t + z = w t) ∧
      ∀ F, D₁.OpensDifferentiableAtToMulData F → DifferentiableAt ℂ (fun t => F (w₁ t)) 0 := by
  rw [l.pt.2] at m
  choose! w₁ m1 prodEqMul using m
  obtain ⟨ψ, e⟩ : ∃ ψ : Matrix (Fin D₁.n) (Fin D.n) ℝ, ψ * φ.map (Int.cast : ℤ → ℝ) = 1 := by
    have : (φᵀ * φ).det ≠ 0 := fun t => by
      obtain ⟨v, a, b⟩ := exists_mulVec_eq_zero_iff.2 t
      exact a (l.natDegreeEqQ.2.1 ((dotProduct_self_eq_zero.1 (by rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, b, zero_dotProduct])).trans
        (mulVec_zero φ).symm))
    refine ⟨((φᵀ * φ).map (Int.castRingHom ℝ))⁻¹ * φᵀ.map (Int.castRingHom ℝ), ?_⟩
    rw [Matrix.mul_assoc]
    exact (congrArg _ Matrix.map_mul.symm).trans (nonsing_inv_mul _ ((Int.castRingHom ℝ).map_det (φᵀ * φ) ▸ (Int.cast_ne_zero.2 this).isUnit))
  refine ⟨w₁, ?_, fun t b => ⟨m1 t b, prodEqMul t b⟩, fun F h => differentiableAtGt_3 h m1 ?_⟩
  · simpa only [mulVec_mulVec, e, one_mulVec] using congrArg (ψ *ᵥ ·) (add_right_cancel ((prodEqMul 0 (Metric.mem_ball_self one_pos)).trans (finsuppStrictBound.trans l.pt.1)))
  refine (((ψ.map ofReal).mulVecLin.toContinuousLinearMap.differentiableAt).comp 0 (differentiableAtEqToP ch auImpl rangeLeStar a)).congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with t b
  show _ = ψ.map ofReal *ᵥ D.co (w 0) (w t)
  rw [finsuppStrictBound, l.pt.1, ← prodEqMul t b, ← matrixEqCast_5, matrixIdentity_1053 ch l.natDegreeEqQ.1 (mem_connectedComponentIn D₁.mem) (m1 t b), mulVec_mulVec, matrixEqCast_5]
  exact ((congrArg (· *ᵥ _) ((Matrix.map_mul (f := ofRealHom)).symm.trans ((congrArg (Matrix.map · ofReal) e).trans
    (Matrix.map_one _ ofReal_zero ofReal_one)))).trans (one_mulVec _)).symm
omit ch in
theorem mvPolynomialIdentity_115 (l : IntermediateFieldSubmoduleMatrixData c 𝔱 U D₁ differentiableAtInProof_34 φ z) {α : FlipCondition D.n ℚ} (h : ∀ a ∈ D.cenImpl U, α *ᵥ a = a) : matrixInProof_4 α *ᵥ z = z := by
  refine (submoduleIff (W := (matrixInProof_4 α).mulVecLin.eqLocus .id)).2 (fun a b => (matrixIdentity_8 α a).trans (congrArg isAdicCompleteIdeal (h a b))) (toRMemSubmodule.2 fun ψ => cenIff.2 fun x b => ?_)
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
  choose x' e using hd
  replace e : zeroLocusGt x' = (d.1 : ℚ) • x := funext fun i => (e i).trans (zsmul_eq_mul _ _)
  obtain ⟨x₁, rfl⟩ := (l.natDegreeEqQ.2.2 x').1 (e ▸ U.smul_mem _ b)
  refine (smul_eq_zero_iff_right (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero d.2) : (d.1 : ℚ) ≠ 0)).1 ?_
  rw [← smul_mulVec, ← matrixMapSmulEq, ← e, mulVecDotProductEq, ← matrixIdentityMapNegEq, show zeroLocusGt (φ *ᵥ x₁) = φ.map Int.cast *ᵥ zeroLocusGt x₁ from funext ((Int.castRingHom ℚ).map_mulVec φ x₁),
    ← matrixIdentity_8, mulVec_mulVec, l.natDegreeEqQ.1.cenImpl.1, zero_mulVec]
  exact funext fun i => by simp

end PureShimura.HeckeFrobenius.hInlGt
