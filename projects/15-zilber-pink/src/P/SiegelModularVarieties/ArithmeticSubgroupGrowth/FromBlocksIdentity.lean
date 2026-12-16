import P.SiegelModularVarieties.AnalyticDiscs.Matrix
set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.GaloisOrbitLemmas.G
open Matrix Complex Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof zilberPinkHeightsIdentity SubMatrixLowRelEqCases)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

section gen
variable {n : Type} [Fintype n] [DecidableEq n]
omit [Fintype n] [DecidableEq n] in
theorem hIdentity_3 {H : Matrix n n ℝ} (h : H.PosSemidef) : Hᵀ = H := by
  have := h.1
  rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
theorem tracePos {P Q : Matrix n n ℝ} (hP : P.PosDef) (hQ : Q.PosDef) {y : Matrix n n ℝ} (h0 : y ≠ 0) :
    0 < (y * P * yᵀ * Q).trace := by
  have hvImpl : vec yᵀ ≠ 0 := by rwa [Ne, vec_eq_zero_iff, transpose_eq_zero]
  have h := (hQ.kronecker hP).dotProduct_mulVec_pos hvImpl
  rw [kronecker_mulVec_vec, star_trivial, vec_dotProduct_vec, hIdentity_3 hQ.posSemidef, transpose_transpose] at h
  simpa only [Matrix.mul_assoc] using h
def fromBlocksIdentity (P Q : Matrix n n ℝ) : LinearMap.BilinForm ℝ (Matrix n n ℝ) :=
  LinearMap.mk₂ ℝ (fun y z => (y * P * zᵀ * Q).trace) (fun _ _ _ => by simp [add_mul])
    (fun _ _ _ => by simp) (fun _ _ _ => by simp [add_mul, mul_add]) (fun _ _ _ => by simp)
theorem traceIdentity_14 (P Q y z : Matrix n n ℝ) : fromBlocksIdentity P Q y z = (y * P * zᵀ * Q).trace := rfl
omit [DecidableEq n] in
theorem traceIdentity_15 {P Q : Matrix n n ℝ} (hP : Pᵀ = P) (hQ : Qᵀ = Q) (y z : Matrix n n ℝ) :
    (y * P * zᵀ * Q).trace = (z * P * yᵀ * Q).trace := by
  rw [← trace_transpose]
  simp only [transpose_mul, hP, hQ, transpose_transpose]
  rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
theorem mulBoundInProof_298 {V : Type} [AddCommGroup V] [Module ℝ V] (Q : LinearMap.BilinForm ℝ V) (φ : V → V) (M : ℝ)
    (hM : 0 < M) (mulBoundInProof : ∀ y z, Q (φ y) z = Q y (φ z)) (nn : ∀ y, 0 ≤ Q y y) (isUnitComap : ∀ y, φ (φ (φ y)) = M • φ y) (y : V) :
    Q (φ y) (φ y) ≤ M * Q y y := by
  have h := nn (M • y - φ (φ y))
  have e1 := mulBoundInProof y (φ y)
  have e2 := mulBoundInProof (φ y) y
  have e3Impl := mulBoundInProof (φ y) (φ (φ y))
  rw [isUnitComap] at e3Impl
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h e3Impl
  rw [e3Impl, e2, ← e1] at h
  by_contra hc
  nlinarith [mul_pos hM (sub_pos.2 (not_le.1 hc))]
theorem mulLeAdd_58 {P : Matrix n n ℝ} (h : P.PosSemidef) (i j : n) : 2 * |P i j| ≤ P i i + P j j := by
  have s : P j i = P i j := congrFun (congrFun (hIdentity_3 h) i) j
  have a := h.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have b := h.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  simp [mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub] at a b
  cases abs_cases (P i j) <;> linarith
theorem traceCard {H v : Matrix n n ℝ} {N : ℝ} (hH : H.PosDef) (hN : 0 < N) (hs : vᵀ * H = H * v)
    (hvImpl : v * v = N • v) : (∀ y, ((y * v - v * y) * H⁻¹ * (y * v - v * y)ᵀ * H).trace ≤ N ^ 2 * (y * H⁻¹ * yᵀ * H).trace) ∧
    ∀ b, Bd b H → Bd b H⁻¹ → Bd (Fintype.card n * (b * (N * b))) v := by
  have hd : IsUnit H.det := (isUnit_iff_isUnit_det _).1 hH.isUnit
  have i1Impl := mul_nonsing_inv H hd
  have i2Impl := nonsing_inv_mul H hd
  have hs' : v * H⁻¹ = H⁻¹ * vᵀ := by
    linear_combination (norm := noncomm_ring) H⁻¹ * vᵀ * i1Impl - i2Impl * v * H⁻¹ - H⁻¹ * hs * H⁻¹
  have hv' : ∀ z, v * (v * z) = N • (v * z) := fun z => by rw [← mul_assoc, hvImpl, smul_mul_assoc]
  refine ⟨fun y => mulBoundInProof_298 (fromBlocksIdentity H⁻¹ H) (fun y => y * v - v * y) _ (by positivity) (fun y z => ?_) (fun y => ?_)
    (fun y => ?_) y, fun b h1 h2 => ?_⟩
  · simp only [map_sub, LinearMap.sub_apply, traceIdentity_14, transpose_mul]
    congr 1
    · rw [mul_assoc y, hs']; simp only [mul_assoc]
    · simp only [mul_assoc, hs]
      rw [trace_mul_comm]; simp only [mul_assoc]
  · by_cases h0 : y = 0
    · simp [h0]
    · exact (tracePos hH.inv hH h0).le
  · simp only [mul_sub, sub_mul, mul_assoc, hvImpl, hv', mul_smul_comm, smul_mul_assoc, smul_sub]
    module
  · have p1 : (H * v).PosSemidef := by
      have := (hH.posSemidef.conjTranspose_mul_mul_same v).smul (inv_pos.2 hN).le
      rwa [conjTranspose_eq_transpose_of_trivial, hs, mul_assoc, hvImpl, mul_smul_comm, smul_smul,
        inv_mul_cancel₀ hN.ne', one_smul] at this
    have p2 : (N • H - H * v).PosSemidef := by
      have := (hH.posSemidef.conjTranspose_mul_mul_same (N • 1 - v)).smul (inv_pos.2 hN).le
      have e : (N • 1 - v)ᵀ * H * (N • 1 - v) = N • (N • H - H * v) := by
        simp only [transpose_sub, transpose_smul, transpose_one, sub_mul, hs, mul_sub, mul_assoc, hvImpl, smul_mul_assoc,
          mul_smul_comm, one_mul, mul_one]
        module
      rwa [conjTranspose_eq_transpose_of_trivial, e, smul_smul, inv_mul_cancel₀ hN.ne', one_smul] at this
    have d : ∀ i, (H * v) i i ≤ N * b := fun i => by
      have := p2.diag_nonneg (i := i)
      have h3 := (le_abs_self _).trans (h1 i i)
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at this
      nlinarith
    have k : Bd (N * b) (H * v) := fun i j => by
      have := mulLeAdd_58 p1 i j
      rw [Real.norm_eq_abs]; linarith [d i, d j]
    have := cardInProof_3 h2 k
    rwa [← mul_assoc H⁻¹, i2Impl, one_mul] at this
end gen

theorem matrixMulApply_7 {B : ℝ} {x : matrixSymplecticGroup g ℝ} (h : Bd B x) : Bd B (J (Fin g) ℝ * x) := by
  rintro (i | i) j
  · simpa [J, Matrix.mul_apply, one_apply] using h (.inr i) j
  · simpa [J, Matrix.mul_apply, one_apply] using h (.inl i) j
theorem matrixMulApply_6 {B : ℝ} {x : matrixSymplecticGroup g ℝ} (h : Bd B x) : Bd B (x * J (Fin g) ℝ) := by
  rintro i (j | j)
  · simpa [J, Matrix.mul_apply, one_apply] using h i (.inr j)
  · simpa [J, Matrix.mul_apply, one_apply] using h i (.inl j)
theorem mulIdentity_988 (a : matrixSymplecticGroup g ℝ) (h : a * a = -1) (z : DerivationConstLinOrdCases g ℝ) : endInProof_6 a z = (-a) ⊗ₖ aᵀ * z * (-a) ⊗ₖ aᵀ := by
  have k := addEqZero_18 a h
  have e : kroneckerMapCast a * kroneckerMapCast a = (-a) ⊗ₖ aᵀ + (-a) ⊗ₖ aᵀ - 1 - 1 := vEqW_2 fun A => by
    simp only [subIdentity_52, addIdentity_51, mulMemP, mulIdentity_125, mulIdentity_130, yIdentity_34, transpose_transpose]
    linear_combination (norm := noncomm_ring) h * A + A * h
  have zModCastHom_3 : (Dd a a ^ 2 * (Dd a a ^ 2 + 16) : Module.End ℝ (DerivationConstLinOrdCases g ℝ)) z = 24 • ((-a) ⊗ₖ aᵀ * z * (-a) ⊗ₖ aᵀ - z) := by
    simp only [Module.End.mul_apply, pow_two, LinearMap.add_apply, mulIdentity_55, Module.End.ofNat_apply]
    generalize kroneckerMapCast a = E at k e
    generalize (-a) ⊗ₖ aᵀ = T at e
    linear_combination (norm := noncomm_ring) E * k * z - 4 * k * z * E - 4 * E * z * k + z * E * k + 12 * e * z
      + 12 * z * e + 6 * e * z * E * E + 6 * (T + T - 1 - 1) * z * e
  rw [endInProof_6, LinearMap.add_apply, LinearMap.smul_apply, zModCastHom_3, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num

theorem leRflJSquared : CoefficientNormLieCondition_2 := fun l1 _ g => ⟨1, le_rfl, fun τ hτ => by
  obtain ⟨h1, h2, h3, -⟩ := (l1 g).1 τ hτ
  have hJImpl := J_squared (Fin g) ℝ
  have hT := J_transpose (Fin g) ℝ
  unfold matrixInProof_17 at h3
  unfold SubringIsHomogeneousOneData at h2
  generalize ofRealIdentity τ = a at *
  have e1 : (-a)ᵀ * J (Fin g) ℝ = J (Fin g) ℝ * a := by
    rw [transpose_neg]; linear_combination (norm := noncomm_ring) -h2
  have e2 : J (Fin g) ℝ * (-a)ᵀ = a * J (Fin g) ℝ := by
    rw [transpose_neg]
    linear_combination (norm := noncomm_ring) J (Fin g) ℝ * h2 * J (Fin g) ℝ - J (Fin g) ℝ * aᵀ * hJImpl
      - hJImpl * a * J (Fin g) ℝ
  have e3Impl : J (Fin g) ℝ * a * (a * J (Fin g) ℝ) = 1 := by
    linear_combination (norm := noncomm_ring) J (Fin g) ℝ * h1 * J (Fin g) ℝ - hJImpl
  have e4 : a * J (Fin g) ℝ * (J (Fin g) ℝ * a) = 1 := by
    linear_combination (norm := noncomm_ring) a * hJImpl * a - h1
  have e5 : (a * J (Fin g) ℝ)ᵀ = a * J (Fin g) ℝ := by
    rw [transpose_mul, hT, ← e2, transpose_neg]; simp
  have hi : ((J (Fin g) ℝ * a) ⊗ₖ (a * J (Fin g) ℝ))⁻¹ = (a * J (Fin g) ℝ) ⊗ₖ (J (Fin g) ℝ * a) :=
    Matrix.inv_eq_right_inv (by rw [← mul_kronecker_mul, e3Impl, e4, one_kronecker_one])
  refine ⟨(J (Fin g) ℝ * a) ⊗ₖ (a * J (Fin g) ℝ), ?_, fun y z => ?_, fun B hB => ?_, fun A B => ?_⟩
  · have := h3.kronecker h3.inv
    rw [Matrix.inv_eq_right_inv (B := -(a * J (Fin g) ℝ)) (by rw [neg_mul_neg, e3Impl])] at this
    convert this using 1
    ext p q; simp [kroneckerMap_apply]
  · rw [hi, mulIdentity_988 a h1, traceEnd, kroneckerMapTraceEnd]
    conv_rhs => rw [← e2, mul_kronecker_mul, e2, ← e1, mul_kronecker_mul]
    simp only [transpose_mul, ← kroneckerMap_transpose, transpose_transpose, mul_assoc]
  · rw [hi, pow_two]
    exact ⟨normMulLeMulLeMul (matrixMulApply_7 hB) (matrixMulApply_6 hB), normMulLeMulLeMul (matrixMulApply_6 hB) (matrixMulApply_7 hB)⟩
  · have : ∀ A B : matrixSymplecticGroup g ℝ, comapIffValuation_3 A ⬝ᵥ comapIffValuation_3 B = (Aᵀ * B).trace := fun A B => by
      simp only [comapIffValuation_3, dotProduct, trace, diag_apply, Matrix.mul_apply, transpose_apply, Fintype.sum_prod_type]
      exact Finset.sum_comm
    change comapIffValuation_3 A ⬝ᵥ comapIffValuation_3 (eNNRealIdentity _ B) = _
    rw [this, mulIdentity_130, e5]; simp only [mul_assoc]⟩

theorem toRMemSubmodule_2 {𝔩 : Lie g} {A : matrixSymplecticGroup g ℚ} (h : A ∈ 𝔩) : toR A ∈ submoduleInProof_2 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩
theorem submoduleBound {𝔩 𝔪 : Lie g} (h : 𝔩 ≤ 𝔪) : submoduleInProof_2 𝔩 ≤ submoduleInProof_2 𝔪 := Submodule.span_mono (Set.image_mono h)
theorem submoduleInProof_147 (logLeMul : ModelSequenceOfBlowupsCondition) {𝔩 : Lie g} (h : MatrixMatrixCondition 𝔩) {Y : matrixSymplecticGroup g ℝ} (hY : Y ∈ submoduleInProof_2 𝔩) : SubringIsHomogeneousOneData Y := by
  obtain ⟨𝔰, a, b⟩ := (logLeMul g).2.1
  exact (b Y).1 (submoduleBound (fun A hA => (a A).2 (h A hA)) hY)
theorem mulIdentity_12 (x y : matrixSymplecticGroup g ℤ) : derivationInProof (x * y) = derivationInProof x * derivationInProof y := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem toRIdentity_2 (x y : matrixSymplecticGroup g ℚ) : toR (x * y) = toR x * toR y := Matrix.map_mul (f := Rat.castHom ℝ)
theorem toRIdentity_5 (x y : matrixSymplecticGroup g ℚ) : toR (x - y) = toR x - toR y := by ext; simp [toR]
theorem iffDerivationCastMatrix {α : submoduleAddSubmonoid g} {𝔩 lieInProof_138 : Lie g} (h : numberFieldHeight (derivationInProof α.1) 𝔩 lieInProof_138) (A : matrixSymplecticGroup g ℚ) : A ∈ 𝔩 ↔ castMatrixMatrix ℚ α A ∈ lieInProof_138 := by
  rw [h A, show (derivationInProof α.1)⁻¹ = castMatrix ℚ α⁻¹ from castMatrixIdentity_2 α]; rfl
theorem traceIdentity_51 {R : Type} [CommRing R] (α : submoduleAddSubmonoid g) (x : matrixSymplecticGroup g R) : (castMatrixMatrix R α x).trace = x.trace := by
  rw [castMatrixMatrix, trace_mul_comm, ← mul_assoc, castMatrixEqOne_2, one_mul]

theorem addBoundCard_2 : CoefficientNormLieCondition := fun l1 _ logLeMul addBound_3 _ t2 g => by
  obtain ⟨-, -, t2⟩ := t2 g
  refine ⟨Fintype.card (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) + 1, le_add_of_nonneg_left (Nat.cast_nonneg _), fun 𝔩 τ N v hn hp => ?_⟩
  obtain ⟨H, hH, q1Impl, q2Impl, q3Impl⟩ := t2 τ hn.1
  obtain ⟨a1, -, -, -, -, ackBound_3⟩ := addBound_3 g 𝔩 τ hn
  obtain ⟨b1Impl, b2Impl, b3Impl, b4Impl⟩ := ackBound_3 N v hp
  change ∀ Y, eNNRealIdentity (spanInsert v) Y ∈ _ at b1Impl
  change ∀ Y ∈ _, eNNRealIdentity (spanInsert v) Y = _ at b2Impl
  change ∀ Y Z, (eNNRealIdentity (spanInsert v) Y * Z).trace = (Y * eNNRealIdentity (spanInsert v) Z).trace at b3Impl
  change ∀ Y, eNNRealIdentity (spanInsert v) _ = _ * eNNRealIdentity (spanInsert v) Y - eNNRealIdentity (spanInsert v) Y * _ at b4Impl
  change ∀ A B, comapIffValuation_3 A ⬝ᵥ H *ᵥ comapIffValuation_3 B = _ at q3Impl
  have hN : (0 : ℝ) < N := by exact_mod_cast hp.1
  have hvImpl : spanInsert v * spanInsert v = (N : ℝ) • spanInsert v := vEqW_2 fun Y => by rw [mulMemP, powIdentity_11, b2Impl _ (b1Impl Y)]
  have hJImpl := J_squared (Fin g) ℝ
  have k : ∀ Y ∈ submoduleInProof_2 𝔩, ∀ B, comapIffValuation_3 Y ⬝ᵥ H *ᵥ comapIffValuation_3 B = (ofRealIdentity τ * Y * ofRealIdentity τ * B).trace := fun Y hY B => by
    have s : Yᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * Y) := eq_neg_of_add_eq_zero_left (submoduleInProof_147 logLeMul hn.2.1 hY)
    have e : J (Fin g) ℝ * (-(J (Fin g) ℝ * Y) * ofRealIdentity τ * B * ofRealIdentity τ) = Y * ofRealIdentity τ * B * ofRealIdentity τ := by
      linear_combination (norm := noncomm_ring) -(hJImpl * Y * ofRealIdentity τ * B * ofRealIdentity τ)
    rw [q3Impl, s, trace_mul_comm, e, trace_mul_comm]
    simp only [mul_assoc]
  have s1 : (spanInsert v)ᵀ * H * spanInsert v = (N : ℝ) • ((spanInsert v)ᵀ * H) := by
    refine Matrix.ext_iff_mulVec.2 fun y => dotProduct_eq _ _ fun x => ?_
    have e1 := k _ (b1Impl (detNeAlgebraMap x)) (detNeAlgebraMap y)
    have e2 := k _ (b1Impl (detNeAlgebraMap x)) (eNNRealIdentity (spanInsert v) (detNeAlgebraMap y))
    rw [← b3Impl, b2Impl _ (a1 _ (b1Impl (detNeAlgebraMap x))), smul_mul_assoc, trace_smul, ← e1] at e2
    change (spanInsert v *ᵥ x) ⬝ᵥ H *ᵥ (spanInsert v *ᵥ y) = _ • ((spanInsert v *ᵥ x) ⬝ᵥ H *ᵥ y) at e2
    rw [smul_mulVec, smul_dotProduct]
    simp only [← mulVec_mulVec, mulVec_transpose, ← dotProduct_mulVec]
    rw [dotProduct_comm, e2, dotProduct_comm]
  have hs : (spanInsert v)ᵀ * H = H * spanInsert v := by
    have := congrArg transpose s1
    simp only [transpose_mul, transpose_smul, transpose_transpose, hIdentity_3 hH.posSemidef, ← mul_assoc] at this
    exact smul_right_injective _ hN.ne' (s1.symm.trans this)
  obtain ⟨f1, f2⟩ := traceCard hH hN hs hvImpl
  refine ⟨vEqW_2 fun Y => ?_, fun y => ?_, fun B hB h => ?_, fun x hx => ((logLeMul g).2.2.1 𝔩 x).2 fun A hA => ?_,
    fun α lieInProof_138 hc => ⟨hp.1, fun A => ?_⟩⟩
  · simp only [mulIdentity_55, subIdentity_52, mulMemP, mulIdentity_125, valueEqZero_271, b4Impl, sub_self]
  · rw [q1Impl, q1Impl]
    have : 0 ≤ (y * H⁻¹ * yᵀ * H).trace := by
      by_cases h0 : y = 0
      · simp [h0]
      · exact (tracePos hH.inv hH h0).le
    nlinarith [f1 y, mul_nonneg (sq_nonneg (N : ℝ)) this]
  · refine xLePow (iffCast.1 (f2 _ (q2Impl B h).1 (q2Impl B h).2)) ?_
    have : 0 ≤ N * B ^ 4 := by positivity
    nlinarith
  · have e := congrArg (fun z => eNNRealIdentity z (toR A)) hx
    simp only [mulIdentity_55, subIdentity_52, mulMemP, mulIdentity_125, valueEqZero_271, b2Impl _ (toRMemSubmodule_2 hA), mul_smul_comm, smul_mul_assoc,
      ← smul_sub, sub_eq_zero] at e
    exact ((submoduleInProof_2 𝔩).smul_mem_iff hN.ne').1 (e ▸ b1Impl _)
  · obtain ⟨c1, c2⟩ := hp.2 (eNNRealIdentity (kroneckerMapCast_2 α⁻¹) A)
    have e : ∀ (β : submoduleAddSubmonoid g) X, derivationInProof (eNNRealIdentity (kroneckerMapCast_2 β) X) = castMatrixMatrix ℚ β (derivationInProof X) := fun β X => by
      rw [mulIdentity_252, mulIdentity_12, mulIdentity_12]; rfl
    rw [mulMemP, mulMemP, e]
    refine ⟨(iffDerivationCastMatrix hc _).1 c1, fun Y hY => ?_⟩
    have := c2 (castMatrixMatrix ℚ α⁻¹ Y) ((iffDerivationCastMatrix hc _).2 (by rwa [xIdentity_20]))
    rw [← traceIdentity_51 α, mulIdentity_98, subIdentity_25, xIdentity_20, e] at this
    rw [← this]
    congr 3
    conv_lhs => rw [← xIdentity_20 α (derivationInProof A)]
    simp only [castMatrixMatrix, mul_smul_comm, smul_mul_assoc]

end SiegelModularVarieties.GaloisOrbitLemmas.G
