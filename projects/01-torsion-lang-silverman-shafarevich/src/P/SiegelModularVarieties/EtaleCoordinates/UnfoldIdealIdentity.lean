import Mathlib
import P.SiegelModularVarieties.EtaleCoordinates.ConstantZero2
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace SiegelModularVarieties.SequenceOfBlowupsCondition

private lemma adjugateEqDet_3 {n : Type} [Fintype n] [DecidableEq n] (X Y b : Matrix n n ℂ)
    (hX : X.det ≠ 0) (hY : Y.det ≠ 0) :
    X * Y.adjugate * b * Y * X.adjugate - (X.det * Y.det) • b =
      (X.det * Y.det) • (X * Y⁻¹ * b * (Y * X⁻¹) - b) := by
  have hOneStrictBound_4 : X.adjugate = X.det • X⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv, mul_inv_cancel₀ hX, one_smul]
  have hLamIdentity : Y.adjugate = Y.det • Y⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv, mul_inv_cancel₀ hY, one_smul]
  rw [hOneStrictBound_4, hLamIdentity, smul_sub]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]

private lemma mulIdentity_736 {n : Type} [Fintype n] [DecidableEq n] (k : ℂ) (hk : k ≠ 0)
    (P Q b : Matrix n n ℂ) (hPQ : P * Q = 1) :
    (k • P) * b * (k • P)⁻¹ = P * b * Q := by
  have hinv : (k • P)⁻¹ = k⁻¹ • Q := Matrix.inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hk, one_smul, hPQ])
  rw [hinv]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  rw [inv_mul_cancel₀ hk, one_smul]

private lemma matrixIdentity_566 {n : Type} [Fintype n] [DecidableEq n]
    (ℓ : Matrix n n ℂ →ₗ[ℂ] ℂ) (M : Matrix n n ℂ) :
    ℓ M = ∑ i, ∑ j, M i j * ℓ (Matrix.single i j 1) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show Matrix.single i j (M i j) = M i j • Matrix.single i j (1 : ℂ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul]

private lemma castMatrixEqOne_6 {g : ℕ} (γ : submoduleAddSubmonoid g) : castMatrix ℂ γ * castMatrix ℂ γ⁻¹ = 1 := by
  have h1 : (γ : matrixSymplecticGroup g ℤ) * ((γ⁻¹ : submoduleAddSubmonoid g) : matrixSymplecticGroup g ℤ) = 1 := congrArg Subtype.val (mul_inv_cancel γ)
  simp only [castMatrix]
  rw [show (Int.cast : ℤ → ℂ) = ⇑(Int.castRingHom ℂ) from rfl, ← Matrix.map_mul, h1,
    Matrix.map_one _ (map_zero _) (map_one _)]

theorem unfoldIdealIdentity : SubmoduleSubmonoidMatrixCondition_6 := by
  unfold SubmoduleSubmonoidMatrixCondition_6 LieCastCondition NotInPrimeSubalgebraCondition
  intro extInProof frameInProof_28 g m d _ _ U v1 C h S Γ 𝔥 s idealIdentity finsuppStrictBound hcov hpre hΓ mvPowerSeriesPderiv hs hgm h0 logHeightLeFinrank γ hγ V b hV hb
  rw [← Submodule.Quotient.mk_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  let ℓ : matrixSymplecticGroup g ℂ →ₗ[ℂ] ℂ := φ.comp V.mkQ
  have hℓ : ∀ x ∈ V, ℓ x = 0 := fun x hx => by
    simp [ℓ, (Submodule.Quotient.mk_eq_zero V).mpr hx]
  change ℓ (castMatrixMatrix ℂ γ b - b) = 0
  let matrixInProof_7 : inrIdentitySubmodule g d (nonUnitalSubalgebra g × nonUnitalSubalgebra g) → matrixSymplecticGroup g ℂ := fun p => Matrix.of fun i j => p.2.2 (i, j)
  let PrimrecConstCondition : inrIdentitySubmodule g d (nonUnitalSubalgebra g × nonUnitalSubalgebra g) → matrixSymplecticGroup g ℂ := fun p =>
    matrixInProof_7 p * (C.subgroupInProof_15 p.2.1).adjugate * b * C.subgroupInProof_15 p.2.1 * (matrixInProof_7 p).adjugate -
      ((matrixInProof_7 p).det * (C.subgroupInProof_15 p.2.1).det) • b
  let F : inrIdentitySubmodule g d (nonUnitalSubalgebra g × nonUnitalSubalgebra g) → ℂ := fun p => ℓ (PrimrecConstCondition p)
  have hAnalyticOnNhdIdentity : ∀ p ∈ S, AnalyticAt ℝ F p := by
    intro p hp
    refine AnalyticAt.restrictScalars (𝕜' := ℂ) ?_
    obtain ⟨hmul, -, hdetImpl⟩ := extInProof ℂ (inrIdentitySubmodule g d (nonUnitalSubalgebra g × nonUnitalSubalgebra g)) {p}
    have hE : AnalyticOnNhdMatrixCondition ℂ matrixInProof_7 {p} := fun i j q _ => by
      exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : nonUnitalSubalgebra g × nonUnitalSubalgebra g => ℂ) (i, j)).comp
        ((ContinuousLinearMap.snd ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _))).analyticAt q
    have hG : AnalyticOnNhdMatrixCondition ℂ (fun q : inrIdentitySubmodule g d (nonUnitalSubalgebra g × nonUnitalSubalgebra g) => C.subgroupInProof_15 q.2.1) {p} := by
      intro i j q hq
      rw [Set.mem_singleton_iff] at hq
      subst hq
      have hpr : AnalyticAt ℂ (fun r : inrIdentitySubmodule g d (nonUnitalSubalgebra g × nonUnitalSubalgebra g) => r.2.1) q :=
        ((ContinuousLinearMap.fst ℂ (submoduleInProof_9 g) (nonUnitalSubalgebra g × nonUnitalSubalgebra g → ℂ)).comp
          (ContinuousLinearMap.snd ℂ (d → ℂ) (ZModTailDistSigData g (nonUnitalSubalgebra g × nonUnitalSubalgebra g)))).analyticAt q
      exact AnalyticAt.comp (x := q) (f := fun r : inrIdentitySubmodule g d (nonUnitalSubalgebra g × nonUnitalSubalgebra g) => r.2.1)
        (C.subgroupInProof_30 i j q.2.1 (mvPowerSeriesPderiv q hp)) hpr
    have hbc : AnalyticOnNhdMatrixCondition ℂ (fun _ : inrIdentitySubmodule g d (nonUnitalSubalgebra g × nonUnitalSubalgebra g) => b) {p} := fun i j q _ => analyticAt_const
    obtain ⟨hMatrixIdentity_45, hIntermediateFieldEqBy_4, -⟩ := hdetImpl _ matrixInProof_7 hE
    obtain ⟨hMulEqMatrix_4, hSmulMul, -⟩ := hdetImpl _ _ hG
    have h4 := (hmul _ _ _ _ _ (hmul _ _ _ _ _ (hmul _ _ _ _ _ (hmul _ _ _ _ _ hE hSmulMul).1 hbc).1
      hG).1 hIntermediateFieldEqBy_4).1
    have hM : ∀ i j, AnalyticAt ℂ (fun q => PrimrecConstCondition q i j) p := fun i j => by
      simp only [PrimrecConstCondition, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      exact (h4 i j p rfl).sub (((hMatrixIdentity_45 p rfl).mul (hMulEqMatrix_4 p rfl)).mul analyticAt_const)
    have hF : F = fun q => ∑ i, ∑ j, PrimrecConstCondition q i j * ℓ (Matrix.single i j 1) :=
      funext fun q => matrixIdentity_566 ℓ (PrimrecConstCondition q)
    rw [hF]
    exact Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
      (hM i j).mul analyticAt_const
  let σ : (d → ℂ) → ZModTailDistSigData g (nonUnitalSubalgebra g × nonUnitalSubalgebra g) := fun w => (s w, fun e => idealIdentity w e.1 e.2)
  have hσ : ContinuousAt σ finsuppStrictBound :=
    hs.prodMk (continuousAt_pi.2 fun e => (hgm e.1 e.2 finsuppStrictBound rfl).continuousAt)
  have hMatrixEqIdealIdentity : ∀ w, matrixInProof_7 (w, σ w) = idealIdentity w := fun w => by ext i j; rfl
  have hsecImpl : ∀ᶠ w in 𝓝 finsuppStrictBound, (w, σ w) ∈ S ∧ F (w, σ w) = 0 := by
    filter_upwards [logHeightLeFinrank] with w ⟨hwS, hWBound, hc⟩
    refine ⟨hwS, ?_⟩
    obtain ⟨hμ, hY⟩ := C.ne (s w) hWBound
    have hDetDistinct_4 := hc.1
    have hX : (idealIdentity w).det ≠ 0 := by
      rw [Matrix.det_mul] at hDetDistinct_4
      exact left_ne_zero_of_mul hDetDistinct_4
    have hYLePow : IsUnit (C.subgroupInProof_15 (s w)).det := isUnit_iff_ne_zero.mpr hY
    have hXLeExp : IsUnit (idealIdentity w).det := isUnit_iff_ne_zero.mpr hX
    have hGinv : (C.G (s w))⁻¹ = C.μ (s w) • (C.subgroupInProof_15 (s w))⁻¹ := Matrix.inv_eq_right_inv (by
      rw [submonoidMatrix.G, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hμ, one_smul,
        Matrix.mul_nonsing_inv _ hYLePow])
    have hconj : idealIdentity w * (C.G (s w))⁻¹ * b * (idealIdentity w * (C.G (s w))⁻¹)⁻¹ =
        idealIdentity w * (C.subgroupInProof_15 (s w))⁻¹ * b * (C.subgroupInProof_15 (s w) * (idealIdentity w)⁻¹) := by
      rw [hGinv, Matrix.mul_smul]
      refine mulIdentity_736 _ hμ _ _ b ?_
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hYLePow, Matrix.mul_nonsing_inv _ hXLeExp]
    have hmem := hc.2 V b hV hb
    dsimp only at hmem
    rw [hconj] at hmem
    simp only [F, PrimrecConstCondition, hMatrixEqIdealIdentity]
    rw [adjugateEqDet_3 _ _ _ hX hY, map_smul, hℓ _ hmem, smul_zero]
  have hzeroImpl := frameInProof_28 g d (nonUnitalSubalgebra g × nonUnitalSubalgebra g) h S Γ hcov hpre F hAnalyticOnNhdIdentity ⟨finsuppStrictBound, σ, hσ, hsecImpl⟩
  obtain ⟨hp0, hPolynomialGtAlgebraMap, hc0⟩ := logHeightLeFinrank.self_of_nhds
  have hIsLtIdentity : γ⁻¹ ∈ Γ := Γ.inv_mem hγ
  have hq := hcov.intermediateFieldAlgebraicNumbers γ⁻¹ hIsLtIdentity (finsuppStrictBound, σ finsuppStrictBound) hp0
  have hIdealIdentity_2 := hzeroImpl _ hq
  obtain ⟨κ, hκ, evalRingHomInProof_6⟩ := C.zMod_5 γ⁻¹ (hΓ hIsLtIdentity) (s finsuppStrictBound) (mvPowerSeriesPderiv _ hp0)
  obtain ⟨hμ0, hA⟩ := C.ne (s finsuppStrictBound) hPolynomialGtAlgebraMap
  set A := C.subgroupInProof_15 (s finsuppStrictBound) with hAEqAdd
  have hYMembership : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hPi : castMatrix ℂ γ⁻¹ * castMatrix ℂ γ = 1 := by
    simpa using castMatrixEqOne_6 γ⁻¹
  have hX : (idealIdentity finsuppStrictBound).det ≠ 0 := by
    have := hc0.1
    rw [Matrix.det_mul] at this
    exact left_ne_zero_of_mul this
  have hCastMatrixDistinct : (castMatrix ℂ γ⁻¹).det ≠ 0 := by
    intro h0Impl
    have := congrArg Matrix.det hPi
    rw [Matrix.det_mul, h0Impl, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have hY : (κ • (castMatrix ℂ γ⁻¹ * A)).det ≠ 0 := by
    rw [Matrix.det_smul, Matrix.det_mul]
    exact mul_ne_zero (pow_ne_zero _ hκ) (mul_ne_zero hCastMatrixDistinct hA)
  have hXe : idealIdentity finsuppStrictBound = (C.μ (s finsuppStrictBound))⁻¹ • A := h0
  have hAlgebraMapIdentity_42 : (idealIdentity finsuppStrictBound)⁻¹ = C.μ (s finsuppStrictBound) • A⁻¹ := Matrix.inv_eq_right_inv (by
    rw [hXe, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hμ0, one_smul,
      Matrix.mul_nonsing_inv _ hYMembership])
  have hCastMatrixIdentity : (κ • (castMatrix ℂ γ⁻¹ * A))⁻¹ = κ⁻¹ • (A⁻¹ * castMatrix ℂ γ) := Matrix.inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hκ, one_smul,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hYMembership, hPi])
  have hXY : idealIdentity finsuppStrictBound * (κ • (castMatrix ℂ γ⁻¹ * A))⁻¹ = ((C.μ (s finsuppStrictBound))⁻¹ * κ⁻¹) • castMatrix ℂ γ := by
    rw [hCastMatrixIdentity, hXe, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_nonsing_inv_cancel_left _ _ hYMembership]
  have hYX : κ • (castMatrix ℂ γ⁻¹ * A) * (idealIdentity finsuppStrictBound)⁻¹ = (κ * C.μ (s finsuppStrictBound)) • castMatrix ℂ γ⁻¹ := by
    rw [hAlgebraMapIdentity_42, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_nonsing_inv_cancel_right _ _ hYMembership]
  simp only [F, PrimrecConstCondition, inrIdentity] at hIdealIdentity_2
  rw [show matrixInProof_7 (finsuppStrictBound, submoduleInProof_13 γ⁻¹ (σ finsuppStrictBound).1, (σ finsuppStrictBound).2) = idealIdentity finsuppStrictBound from by ext i j; rfl,
    show (σ finsuppStrictBound).1 = s finsuppStrictBound from rfl, evalRingHomInProof_6, adjugateEqDet_3 _ _ _ hX hY, hXY, hYX, map_smul,
    smul_eq_mul] at hIdealIdentity_2
  have hconj : ((C.μ (s finsuppStrictBound))⁻¹ * κ⁻¹) • castMatrix ℂ γ * b * ((κ * C.μ (s finsuppStrictBound)) • castMatrix ℂ γ⁻¹) =
      castMatrixMatrix ℂ γ b := by
    simp only [castMatrixMatrix, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [show κ * C.μ (s finsuppStrictBound) * ((C.μ (s finsuppStrictBound))⁻¹ * κ⁻¹) = 1 by field_simp, one_smul]
  rw [hconj] at hIdealIdentity_2
  exact (mul_eq_zero.mp hIdealIdentity_2).resolve_left (mul_ne_zero hX hY)

end SiegelModularVarieties.SequenceOfBlowupsCondition
